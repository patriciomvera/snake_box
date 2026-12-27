import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227913) (lf 6789149499130388987926) (lf 155653)) (node (lf 99517413499013) (lf 783720904101576748) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074909) (lf 8264925057125391384604) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956932425629850) (lf 1130511268139532302) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1155085) (lf 3178821) (lf 130857453863016) (lf 1155085)) (node (lf 90673421238059478307602444) (lf 10939777096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 1080950780444147742) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 16510050422) (lf 7852597349) (lf 7852597349))) (node (node (lf 29139004497941) (lf 3309941) (lf 7969930296323065118788) (lf 29139004497941)) (node (lf 132503030849709) (lf 94566456066064) (lf 132503030849709) (lf 132503030849709)) (node (lf 999913480043151502) (lf 819754096684089396) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994218402152620) (lf 1130512370469748792) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48929945346069) (lf 819744752580083736) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 6420241640352802766872) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 112158642372680) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 6789077436038792790028) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1597579) (lf 3162391) (lf 114360215797796) (lf 1597579)) (node (lf 127005875364007) (lf 1008901984982138926) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523358271) (lf 85770363273244) (lf 8523358271) (lf 8523358271)) (node (lf 14832803997) (lf 891797948303196180) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049483) (lf 3457357) (lf 9002839860469435924516) (lf 95118293049483)) (node (lf 26941189349415) (lf 116559172321364) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047159881) (lf 864785694911365164) (lf 7047159881) (lf 7047159881)) (node (lf 15369543845) (lf 1071946881670430756) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3359103) (lf 8707908156658962727000) (lf 99516071190661)) (node (lf 16308936883) (lf 105557948629008) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078722576) (lf 8265105214304626065460) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040943791) (lf 1130522266879852612) (lf 16040943791) (lf 16040943791))) (node (node (lf 118759605084310) (lf 89620399243288) (lf 118759605084310) (lf 118759605084310)) (node (lf 31339772813337) (lf 8855220865286147522584) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 1008918475173527628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 6789149493632830849036) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 114361021104176) (lf 13221601413)) (node (lf 860199) (lf 98964502765620) (lf 860199) (lf 860199)) (node (lf 106115691389105) (lf 8855211861385427648542) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288977) (lf 891797948437413910) (lf 6510288977) (lf 6510288977))) (node (node (lf 25839664226311) (lf 3211609) (lf 8560118003799113007142) (lf 25839664226311)) (node (lf 105015240155303) (lf 702645106632753168) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 8855446056262632734764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447000599) (lf 98966985670672) (lf 47832447000599) (lf 47832447000599)) (node (lf 93091568025196665124454420) (lf 1008922871206674448) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 8265060179407863906358) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129722499121) (lf 1071965573368102982) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914386137229) (lf 107212853280796) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 8265006119719660945432) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 738675560435449868) (lf 14564384981) (lf 14564384981)) (node (lf 1108019664322756792) (lf 6789077437138304417806) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13355901063) (lf 3522869) (lf 129755526299716) (lf 13355901063)) (node (lf 11745452171) (lf 963875879145463872) (lf 11745452171) (lf 11745452171)) (node (lf 1613893) (lf 954849988058873886) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 16845832248) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398543) (lf 3342691) (lf 8560172052492199690288) (lf 44533509398543)) (node (lf 26941189365777) (lf 85766739034128) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 1080959575597318190) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1130517867491098672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615985488019) (lf 123151745310736) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424645268) (lf 7822122132363240767512) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 105561572573248) (lf 119311307415701) (lf 119311307415701)) (node (lf 8892402629997261095088) (lf 1130534363923857512) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999886538786652302) (lf 810734798842003486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564843) (lf 8265105198911463276568) (lf 1564843) (lf 1564843)) (node (lf 614427) (lf 1130533258238197772) (lf 614427) (lf 614427)) (node (lf 794689) (lf 118757188632596) (lf 794689) (lf 794689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 8781478923887937257494) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 107213927022636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 499741) (lf 8855247889082935050268) (lf 499741) (lf 499741)) (node (lf 794717) (lf 1130533258372415502) (lf 794717) (lf 794717))) (node (node (lf 42333143932939) (lf 3293509) (lf 135256305746036) (lf 42333143932939)) (node (lf 97318390243469) (lf 954875276826345539) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259987013) (lf 783720901618548780) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 792723697592205339) (lf 7852564549) (lf 7852564549))) (node (node (lf 83418980840616371656237074) (lf 3252619) (lf 8707836088069808390212) (lf 83418980840616371656237074)) (node (lf 131953275027628) (lf 95665967710224) (lf 131953275027628) (lf 131953275027628)) (node (lf 1071978770662473870) (lf 864790092957876276) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1080994217999302828) (lf 1130531062167699512) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3825410069) (lf 89620398800920) (lf 3825410069) (lf 3825410069)) (node (lf 100617327796375) (lf 7822194189957278826520) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 116556688949320) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443547829) (lf 91268860657676) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1089541) (lf 3391773) (lf 134151425392676) (lf 1089541)) (node (lf 1035923583015338118) (lf 95665967882286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228243487) (lf 918820094346887196) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 1130531059751780372) (lf 8523620447) (lf 8523620447))) (node (node (lf 112710479093893) (lf 3211601) (lf 8707745998485074772004) (lf 112710479093893)) (node (lf 61026184060943) (lf 117658683949142) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772262603) (lf 1080958476085690412) (lf 15772262603) (lf 15772262603)) (node (lf 7986815079) (lf 1130500274633703462) (lf 7986815079) (lf 7986815079))) (node (node (lf 117108525670533) (lf 3473791) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 105561572507664) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 1008905281033994292) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 1130533261996294212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 253979) (lf 711654507528044572) (lf 253979) (lf 253979)) (node (lf 4362543157) (lf 7896017195049270280216) (lf 4362543157) (lf 4362543157)) (node (lf 48934106603593) (lf 1008922873220038740) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896681) (lf 9076545758776975998988) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 882795696851353733) (lf 3522861) (lf 130853695766576) (lf 882795696851353733)) (node (lf 7046897701) (lf 954863182198366262) (lf 7046897701) (lf 7046897701)) (node (lf 106115624304824) (lf 783713205037154334) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 1044920335768289302) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480971) (lf 3440987) (lf 7969876236634862157862) (lf 10671480971)) (node (lf 131403519221903) (lf 810731499300257808) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 8855247898978539700270) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 107215269134352) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 1080981565829988368) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 8855392018564662329398) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192107241) (lf 1062963871671484496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990878240020267148) (lf 954848888547205148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499739) (lf 963853888912949272) (lf 499739) (lf 499739)) (node (lf 14564384921) (lf 1130500272888872972) (lf 14564384921) (lf 14564384921)) (node (lf 2056427) (lf 96766553096206) (lf 2056427) (lf 2056427)))) (node (node (node (lf 204817) (lf 3473719) (lf 127556637229126) (lf 204817)) (node (lf 26941055131661) (lf 1080969471201927232) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115941660810297348) (lf 86869874901022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 13288824902) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 8560262124484747264048) (lf 10035389090457605750796)) (node (lf 7583703087) (lf 1080949679992307728) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 918829989951537198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1130531061630828592) (lf 7584194605) (lf 7584194605))) (node (node (lf 118208171532423) (lf 131954482479120) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 702645113209454616) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 8265096213702441074752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 1130534364192292972) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 86866250981406) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 1008889887871205400) (lf 1466523) (lf 1466523)) (node (lf 1810635) (lf 1107970729880502284) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 135249863294996) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 7674737329858134196246) (lf 1335429)) (node (lf 8412526040113556504708) (lf 954857689941966892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 819740902544556060) (lf 12685058221) (lf 12685058221)) (node (lf 6241820701) (lf 698140415546802196) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143965709) (lf 3227975) (lf 8560036937906308562980) (lf 42333143965709)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 810742499382820908) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 828752501791981604) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516071190675) (lf 3219847) (lf 8707908145663846449220) (lf 99516071190675)) (node (lf 3691421747) (lf 1008905279020367888) (lf 3691421747) (lf 3691421747)) (node (lf 44535388905489) (lf 1008905279020531764) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291503) (lf 1130537659237564472) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573028832560988180) (lf 918841536568459288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 774702707247513624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 123153758814280) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 127552744914956) (lf 2023543) (lf 2023543)))) (node (node (node (lf 565253) (lf 3522845) (lf 107763280150566) (lf 565253)) (node (lf 3825524773) (lf 864790088998453300) (lf 3825524773) (lf 3825524773)) (node (lf 12953575599) (lf 8855401011470265925660) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 16845553686) (lf 8523603999) (lf 8523603999))) (node (node (lf 918820095354028164) (lf 3424597) (lf 8707836070477622345764) (lf 918820095354028164)) (node (lf 61026049777679) (lf 1080987063388209219) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 8855355984270085161004) (lf 1679437) (lf 1679437)) (node (lf 7449927751) (lf 1130511269750145062) (lf 7449927751) (lf 7449927751))) (node (node (lf 7822122132367603810436) (lf 89620666875920) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987412501) (lf 131948912115728) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 8855301946572114755638) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 1130537660042870852) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269899) (lf 783715955829489692) (lf 1269899) (lf 1269899)) (node (lf 106115288719541) (lf 819738699897421848) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 1080981566769725526) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577667257) (lf 8560172032700990390284) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 581639) (lf 3457327) (lf 127555697705016) (lf 581639)) (node (lf 860217) (lf 100064014393398) (lf 860217) (lf 860217)) (node (lf 565315) (lf 819741998432305182) (lf 565315) (lf 565315)) (node (lf 123709958062288) (lf 11006148635) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 11745222791) (lf 3318163) (lf 8560262118987189125158) (lf 11745222791)) (node (lf 8781505959783715651750) (lf 918817891967762448) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 8264961095818015064110) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282160193960349040712) (lf 1130538757541249062) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615582834835) (lf 112163272884240) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702591025317) (lf 131949851967504) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 8855446061760190873654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 1071975468972752984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302559) (lf 1080949679992627228) (lf 1302559) (lf 1302559)) (node (lf 417819) (lf 7822338305145354944536) (lf 417819) (lf 417819)) (node (lf 15101272217) (lf 1130511268005314572) (lf 15101272217) (lf 15101272217)) (node (lf 8523800671) (lf 6494001589552452780046) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 9740205143287027253252) (lf 3391803) (lf 129756331606096) (lf 9740205143287027253252)) (node (lf 59926672416805) (lf 112155286896675) (lf 59926672416805) (lf 59926672416805)) (node (lf 954875284410613892) (lf 7896161313535881281566) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1990891) (lf 16846094424) (lf 1990891) (lf 1990891))) (node (node (lf 14161191059) (lf 3309933) (lf 7969885253729721565240) (lf 14161191059)) (node (lf 3288702993) (lf 1008893184392282128) (lf 3288702993) (lf 3288702993)) (node (lf 16040730823) (lf 8855401021365870575662) (lf 16040730823) (lf 16040730823)) (node (lf 7315497005) (lf 1130534360165761072) (lf 7315497005) (lf 7315497005))) (node (node (lf 7895918115861830975622) (lf 734172511369134104) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 6715326495137909162008) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 8855401031261475225664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 6493893502061884063756) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 963857187447791646) (lf 1351843) (lf 1351843)) (node (lf 2056347) (lf 8264852999531353325596) (lf 2056347) (lf 2056347)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 3326211) (lf 8707908119275567382548) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 8707908120375079010326) (lf 1335431)) (node (lf 6912598055) (lf 1080958479508570156) (lf 6912598055) (lf 6912598055)) (node (lf 1564735) (lf 918820090991411228) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 792718756500865044) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217805837) (lf 3457353) (lf 9002803831672416895012) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 963886874261880899) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286981) (lf 819749698637578284) (lf 5973286981) (lf 5973286981)) (node (lf 15906676933) (lf 972867689868099620) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3441021) (lf 8560262136579375169606) (lf 117110136283283)) (node (lf 7717969971) (lf 963870381587218448) (lf 7717969971) (lf 7717969971)) (node (lf 53331750363153) (lf 8265060178308352278580) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 1130512371275055172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101165338640532) (lf 1008889885857439768) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653868811560468630) (lf 7527055291976643887128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 8265105227498765598796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13798732086116386390102) (lf 6493992581253686394892) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 129753513033766) (lf 4630683653)) (node (lf 401447) (lf 954862087988478004) (lf 401447) (lf 401447)) (node (lf 12819226783) (lf 1080949680932519964) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 828747553654112278) (lf 1827031) (lf 1827031))) (node (node (lf 918828892453707908) (lf 3408215) (lf 6789194543922755797030) (lf 918828892453707908)) (node (lf 91277957943850287122169870) (lf 123158389571680) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 954857687458938924) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577798375) (lf 1130517866820010022) (lf 16577798375) (lf 16577798375))) (node (node (lf 7822230220957885309060) (lf 107212987154448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987297813) (lf 1008918473160097808) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 963870381587365942) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 1130522267014070342) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478164980977407000588) (lf 864780749122306076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526455) (lf 8855256894083166552088) (lf 12953526455) (lf 12953526455)) (node (lf 53332287234073) (lf 698139315498287116) (lf 53332287234073) (lf 53332287234073)) (node (lf 15638143161) (lf 8707836057283482812428) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 135252279214136) (lf 10134610055)) (node (lf 7181033515) (lf 107215269199936) (lf 7181033515) (lf 7181033515)) (node (lf 1614019) (lf 864777994706092062) (lf 1614019) (lf 1614019)) (node (lf 827427) (lf 16845684774) (lf 827427) (lf 827427))) (node (node (lf 26939175854093) (lf 3514795) (lf 9002839867066505691184) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 1080947480969019408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 1130511270421233712) (lf 1925227) (lf 1925227))) (node (node (lf 118208171548823) (lf 117653516083216) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 6641530511643681980440) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530437) (lf 954868679756546112) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057660081) (lf 1130538760896692312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 107212853723164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 918817895323631640) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1130522263121756172) (lf 761931) (lf 761931)) (node (lf 1040449) (lf 82473304375316) (lf 1040449) (lf 1040449)))) (node (node (node (lf 9597722763) (lf 3350935) (lf 130856380121176) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 116553870278723) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1630279) (lf 8855401012569777553438) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 16846258284) (lf 1990819) (lf 1990819))) (node (node (lf 1220629) (lf 3482023) (lf 9003074058645175894072) (lf 1220629)) (node (lf 4362477585) (lf 918828887084204048) (lf 4362477585) (lf 4362477585)) (node (lf 13624729743) (lf 1080959576537169966) (lf 13624729743) (lf 13624729743)) (node (lf 132507057823949) (lf 1130538758212337712) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7896026205551422750854) (lf 774708756306296856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407757334) (lf 7895918115857467949080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106488855) (lf 1080969472141819968) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 6124985642184786214924) (lf 2007157) (lf 2007157))) (node (node (lf 1351717) (lf 1080971123556745246) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 7895981168451274506268) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1130500273023090702) (lf 2056403) (lf 2056403)) (node (lf 3514795) (lf 127553416003606) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155659) (lf 3260681) (lf 7969786155846221561878) (lf 155659)) (node (lf 125906229502117) (lf 878297596391964716) (lf 125906229502117) (lf 125906229502117)) (node (lf 499765) (lf 783712105525526556) (lf 499765) (lf 499765)) (node (lf 1810525) (lf 972862741193359374) (lf 1810525) (lf 1810525))) (node (node (lf 15944059559947) (lf 3195205) (lf 135255500439656) (lf 15944059559947)) (node (lf 97318390292645) (lf 8456306755) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 7527055302971760164908) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 16846340214) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3342709) (lf 8560226106682844512324) (lf 46731190542357)) (node (lf 132504104607919) (lf 963865983540641808) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071971074081079438) (lf 864790089333997620) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8855504637150434525356) (lf 972878684984377400) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3825410071) (lf 819738699561877528) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 6641602569237720039448) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 963886874261880904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662549) (lf 7969669056758351577100) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335443) (lf 3408153) (lf 118758262374436) (lf 1335443)) (node (lf 127005338427527) (lf 1008901980485607470) (lf 127005338427527) (lf 127005338427527)) (node (lf 4228309039) (lf 7896125283639350624284) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 972862741596012564) (lf 14832738461) (lf 14832738461))) (node (node (lf 112710479093899) (lf 3490125) (lf 9076626836764408348708) (lf 112710479093899)) (node (lf 61026184060971) (lf 116556688949315) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877828) (lf 918828887084433452) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 1107975678689460260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3383707) (lf 9003074076237361938520) (lf 117108257235077)) (node (lf 12282388627) (lf 963875879145439248) (lf 12282388627) (lf 12282388627)) (node (lf 15101206733) (lf 8855401024664405458996) (lf 15101206733) (lf 15101206733)) (node (lf 16040911023) (lf 1044942876092203076) (lf 16040911023) (lf 16040911023))) (node (node (lf 118759605084308) (lf 83571339976728) (lf 118759605084308) (lf 118759605084308)) (node (lf 4362543159) (lf 783709906502271000) (lf 4362543159) (lf 4362543159)) (node (lf 9076798001593970114710) (lf 1080976069211586636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 7231871351402665394188) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 3440941) (lf 118759067680816) (lf 11074183301)) (node (lf 401445) (lf 864791194952532022) (lf 401445) (lf 401445)) (node (lf 106115557171377) (lf 774706005782396958) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 1130512368188047382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25840603766799) (lf 3277145) (lf 8707691956389057855526) (lf 25840603766799)) (node (lf 97318524477583) (lf 711652306021711888) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 1008900882987483180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 1062940781927301158) (lf 16577781959) (lf 16577781959))) (node (node (lf 30238650327059) (lf 100066497314832) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593222676) (lf 1080980466318344208) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 8855355989767643299894) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161841) (lf 1130537660177088582) (lf 7584161841) (lf 7584161841))) (node (node (lf 121506572181645) (lf 918823944650850332) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526425) (lf 8855301930079440338968) (lf 12953526425) (lf 12953526425)) (node (lf 119311441764505) (lf 747682759690207244) (lf 119311441764505) (lf 119311441764505)) (node (lf 135255501242552) (lf 8559964868217642598414) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 134153572876356) (lf 13356032135)) (node (lf 15772016811) (lf 1008911880586788928) (lf 15772016811) (lf 15772016811)) (node (lf 46734412161093) (lf 963857187447832606) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 13153894427) (lf 1990885) (lf 1990885))) (node (node (lf 3288473613) (lf 3178857) (lf 7674737344151785357360) (lf 3288473613)) (node (lf 62125695688749) (lf 954848888546885648) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 95665967923246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 972874286937866288) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 123158389325840) (lf 118208171532435) (lf 118208171532435)) (node (lf 1499191) (lf 7895909108658213191704) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 8265060184905422045248) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919390896) (lf 1130537662458789992) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 999903581552459926) (lf 819744752982736926) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564827) (lf 8855401009271242670104) (lf 1564827) (lf 1564827)) (node (lf 12765570287955020955674) (lf 1071941932861472780) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 7674728322658879438870) (lf 1106053)) (node (lf 1026919682631049378) (lf 918828887084204067) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953559221) (lf 810733703289798684) (lf 12953559221) (lf 12953559221)) (node (lf 6510321693) (lf 1071941932995690510) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559941) (lf 3342661) (lf 6789149506826970382372) (lf 15944059559941)) (node (lf 130304007577765) (lf 963882476215304259) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 7527082324569524437036) (lf 4899528773) (lf 4899528773)) (node (lf 7852564517) (lf 792723704772952100) (lf 7852564517) (lf 7852564517))) (node (node (lf 83418980840614172431630340) (lf 3277175) (lf 8781623064364780814404) (lf 83418980840614172431630340)) (node (lf 131954281685166) (lf 98960878764048) (lf 131954281685166) (lf 131954281685166)) (node (lf 1712209) (lf 918833285130944564) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130533261190987832) (lf 1957999) (lf 1957999))) (node (node (lf 5972893717) (lf 83567716098072) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 7895981166252251250712) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415303) (lf 1008923970718318664) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443416757) (lf 96766418878476) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 106501) (lf 3440925) (lf 135250937036836) (lf 106501)) (node (lf 1035927981061849222) (lf 107214061682734) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341871) (lf 8265096193911231774748) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 1071941933398343700) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552835717) (lf 3244369) (lf 9002893903664964468772) (lf 112711552835717)) (node (lf 25841409253391) (lf 117656200593475) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 94566456295468) (lf 13758980235) (lf 13758980235)) (node (lf 7047274567) (lf 828753601303609382) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136348821) (lf 3506559) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339638579237) (lf 112155286896656) (lf 31339638579237) (lf 31339638579237)) (node (lf 131956429430988) (lf 1080962875072053300) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211053) (lf 1071964473856475204) (lf 7584211053) (lf 7584211053))) (node (node (lf 1286299) (lf 774708756574732316) (lf 1286299) (lf 1286299)) (node (lf 35737953542169) (lf 8264952076524132401176) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 1080980467258097748) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577896633) (lf 7674638245168773726220) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 122887) (lf 3359023) (lf 134152230699056) (lf 122887)) (node (lf 860197) (lf 1008906378532118582) (lf 860197) (lf 860197)) (node (lf 106115624304816) (lf 810734799177547806) (lf 106115624304816) (lf 106115624304816)) (node (lf 1013431976714764496) (lf 1130531059885998102) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745222795) (lf 3473755) (lf 8707745999584586399782) (lf 11745222795)) (node (lf 96218744414351) (lf 819738698689216528) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 810743598894448686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047274569) (lf 1098969578946330662) (lf 7047274569) (lf 7047274569))) (node (node (lf 84022336846697872777953286) (lf 10939334672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 117656200593424) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 8265105215404137693238) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1044953871208480856) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 990895282651873428) (lf 963856087935901724) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516147) (lf 1008889885857742872) (lf 516147) (lf 516147)) (node (lf 15101272277) (lf 828747552983023628) (lf 15101272277) (lf 15101272277)) (node (lf 958573) (lf 101164599672846) (lf 958573) (lf 958573)))) (node (node (node (lf 4899151889) (lf 3506487) (lf 129755660517446) (lf 4899151889)) (node (lf 59926403964965) (lf 105564056043584) (lf 59926403964965) (lf 59926403964965)) (node (lf 125908377247941) (lf 8265060166213724373022) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 16845946950) (lf 1990887) (lf 1990887))) (node (node (lf 1543675923) (lf 3178861) (lf 7305793459875714990136) (lf 1543675923)) (node (lf 35737416622097) (lf 85770362912784) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027415751) (lf 8265096203806836424750) (lf 14027415751) (lf 14027415751)) (node (lf 62129722466349) (lf 1062946279485440048) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782210711) (lf 10939777040) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 6346391613663047041048) (lf 65424767508503) (lf 65424767508503)) (node (lf 8117540287063797563540) (lf 8855392024062220468288) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986913395) (lf 1130537662727225452) (lf 7986913395) (lf 7986913395))) (node (node (lf 319523) (lf 918821190502998046) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 1080947481909264408) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 698139315632504846) (lf 2056413) (lf 2056413)) (node (lf 3285391) (lf 7231871355800711905300) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 7969885235038023893014) (lf 1597573)) (node (lf 1368103) (lf 963864884028997667) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 864776895194464284) (lf 12685058205) (lf 12685058205)) (node (lf 761933) (lf 738675560972320788) (lf 761933) (lf 761933))) (node (node (lf 42334217707533) (lf 3260743) (lf 8707610890496253411364) (lf 42334217707533)) (node (lf 6936768500368374268044) (lf 112161125810252) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 819749695013699628) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 882795697320525860) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108257235091) (lf 3375485) (lf 7969930297422576746566) (lf 117108257235091)) (node (lf 3557187603) (lf 1080962874132037648) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192781) (lf 1080962874132201524) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834670) (lf 1107986673805738040) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101715094462613) (lf 954852741401444376) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 6641611576436974796824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 131949851967560) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975260727) (lf 129751768203276) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 114360350015526) (lf 1409392645)) (node (lf 319525) (lf 98966985834548) (lf 319525) (lf 319525)) (node (lf 12953575583) (lf 963856090620674076) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 738675561106538518) (lf 15101321431) (lf 15101321431))) (node (node (lf 918828891447050372) (lf 3490133) (lf 9002983975657512042532) (lf 918828891447050372)) (node (lf 91276186993368266130636814) (lf 1080987068958376032) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921925) (lf 918828890439909420) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798663) (lf 891803996086911014) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957885309074) (lf 85766403489808) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339638464533) (lf 8456306704) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 864791192469504054) (lf 16309199059) (lf 16309199059)) (node (lf 7584211025) (lf 1107993270875504708) (lf 7584211025) (lf 7584211025))) (node (node (lf 1286173) (lf 810737553593761820) (lf 1286173) (lf 1286173)) (node (lf 101717107974297) (lf 7527091320773662916632) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287332425) (lf 1080987064327864416) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443580633) (lf 7674737324360576057356) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4764852231) (lf 3506479) (lf 129754720993336) (lf 4764852231)) (node (lf 1400875) (lf 107214598553654) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 8264961087021922041886) (lf 581699) (lf 581699)) (node (lf 123709823844560) (lf 11007123492) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11745353871) (lf 3375457) (lf 8707836071577133973542) (lf 11745353871)) (node (lf 8781442908838841073806) (lf 954846689523597328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 8855256906177794457646) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145191) (lf 828759098861748272) (lf 16175145191) (lf 16175145191))) (node (node (lf 118207768879251) (lf 116559171977232) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996881045) (lf 5829873772398985314328) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 1008906380545622070) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 1130534362850115672) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636696838159) (lf 1080971123422527516) (lf 34636696838159) (lf 34636696838159)) (node (lf 11584834534455200006170) (lf 7896125281440327368728) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008925627905638552) (lf 891797947766325260) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 14093884494345342271550) (lf 6789149494732342476814) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1006739467) (lf 3440955) (lf 135253889826896) (lf 1006739467)) (node (lf 59926672416781) (lf 112155286896707) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026932878448541828) (lf 8265096195010743402526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 15570526312) (lf 1925315) (lf 1925315))) (node (node (lf 12013723795) (lf 3162479) (lf 8707800052675719594040) (lf 12013723795)) (node (lf 7583703085) (lf 1080950779503951888) (lf 7583703085) (lf 7583703085)) (node (lf 14027382927) (lf 963865986225324078) (lf 14027382927) (lf 14027382927)) (node (lf 110016382146554406048989228) (lf 1098975076504469552) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7896026205551489900690) (lf 702645109250031640) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93696104730989123407855654) (lf 711652308840333336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 963875881829974080) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880275) (lf 7674485122781442850828) (lf 16577880275) (lf 16577880275))) (node (node (lf 1368227) (lf 1008895937332641822) (lf 1368227) (lf 1368227)) (node (lf 9224227824150015983770) (lf 711654511487467548) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 101165136543766) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 91270471270436) (lf 1597575)) (node (lf 30239724199943) (lf 1080971124496269356) (lf 30239724199943) (lf 30239724199943)) (node (lf 4362592311) (lf 954848888547246108) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 828747553519894548) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000833945388945089052676) (lf 3375437) (lf 8560118002699601379364) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 963886881576763476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 864785691287486508) (lf 7047028805) (lf 7047028805)) (node (lf 15906676901) (lf 1130522264732368932) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321931657349) (lf 3473789) (lf 8560262142076933308496) (lf 86321931657349)) (node (lf 92487031301390908245950482) (lf 1008906378532012048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 8855355988668131672116) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 936856485035114564) (lf 16175194343) (lf 16175194343))) (node (node (lf 118757524684948) (lf 1008889885857701912) (lf 118757524684948) (lf 118757524684948)) (node (lf 1515577) (lf 7822203197156533583896) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 8855401037858544992332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798700558169410289718) (lf 6789140486433576091660) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 130853024677926) (lf 4630814725)) (node (lf 7046832167) (lf 963869282075697204) (lf 7046832167) (lf 7046832167)) (node (lf 864796144030826654) (lf 774706002158518302) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3424599) (lf 7674638259462424887334) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 131952335110256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 8265105209906579554348) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257863) (lf 972868789379727398) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 94568939094032) (lf 1237015) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 1080976068271767568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 1008906378532159542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 1044943975603830854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10478164998020038606868) (lf 864776894858919964) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12416639129) (lf 819738703521300504) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 698140415009931276) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 135256306680024) (lf 8707908114877520871436) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 108864805060676) (lf 11208351879)) (node (lf 11745468587) (lf 918839882200670272) (lf 11745468587) (lf 11745468587)) (node (lf 1630403) (lf 8265006123018195828766) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 11812429872) (lf 843811) (lf 843811))) (node (node (lf 44531361898509) (lf 3162467) (lf 7305793455477668479024) (lf 44531361898509)) (node (lf 1450033) (lf 83571339624464) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 8265006131814288850990) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 891809493645049904) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834823) (lf 117660831105040) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424759956) (lf 6715317487938654404632) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 963875879145504832) (lf 134704470319301) (lf 134704470319301)) (node (lf 132506789224625) (lf 1062977065811017832) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399822) (lf 774708756708950046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 7896161310237346398232) (lf 1548443) (lf 1548443)) (node (lf 778315) (lf 1044920335097200652) (lf 778315) (lf 778315)) (node (lf 8523751521) (lf 90169885884436) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13624254603) (lf 3375425) (lf 134154915053656) (lf 13624254603)) (node (lf 90673421184014633310388236) (lf 117653516124227) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027664485213765386246) (lf 963857190132301854) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 15973179502) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465171) (lf 3178869) (lf 7674737355146901635140) (lf 29139004465171)) (node (lf 7583703057) (lf 963864884028997648) (lf 7583703057) (lf 7583703057)) (node (lf 14966907023) (lf 819754093060210740) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823917) (lf 882806692436803640) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 783715955561054232) (lf 1253401) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 8264852997332330070040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254295) (lf 954875276826345544) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679221) (lf 6789068428839538032652) (lf 7852679221) (lf 7852679221))) (node (node (lf 3557138469) (lf 89620801896478) (lf 3557138469) (lf 3557138469)) (node (lf 4362575901) (lf 8264916049926136627228) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 828747553117241358) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 129752439291926) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548875) (lf 3326217) (lf 7305739397988488773654) (lf 548875)) (node (lf 125905692565637) (lf 810742501865848876) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094009373) (lf 810733699665920028) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1044920335231418382) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740152582155) (lf 3227973) (lf 135255768875116) (lf 24740152582155)) (node (lf 97318390292621) (lf 13087260744) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 747687708499165220) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801155093) (lf 3211639) (lf 8707800059272789360708) (lf 46732801155093)) (node (lf 132504104607917) (lf 1008901980485435408) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978771065159822) (lf 8265006135112823734324) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1080994218401956012) (lf 1130522266074546232) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5972893719) (lf 864780748853870616) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 774702703623634968) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038389123694614) (lf 1008922871206674504) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662517) (lf 8707538819708075819020) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597587) (lf 3424537) (lf 127554355527716) (lf 1597587)) (node (lf 819750800901554310) (lf 1008913530592428078) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228309023) (lf 8265060165114212745244) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1130522263658627092) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835723) (lf 3539277) (lf 7305793448880598712356) (lf 112711552835723)) (node (lf 26941189316623) (lf 116561319805012) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663051) (lf 954857684640268332) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 792724797103849499) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (node (lf 16308953267) (lf 1008911876090232848) (lf 16308953267) (lf 16308953267)) (node (lf 16174948557) (lf 963869284760207412) (lf 16174948557) (lf 16174948557)) (node (lf 1080995317913796782) (lf 1130531062973005892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1269787) (lf 107212585287704) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 810731500642664472) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 8265105231896812109908) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7674593209172499939340) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 127555160834096) (lf 13221666949)) (node (lf 7046832165) (lf 864791188510081078) (lf 7046832165) (lf 7046832165)) (node (lf 869299194305118384) (lf 783713201413275678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025179345) (lf 972862741730230294) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9961448974183116652550) (lf 3359067) (lf 7305793449980110340134) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 774702701744422928) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827885064449117683724) (lf 1080958477025542188) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 47830836371475) (lf 105564055535632) (lf 47830836371475) (lf 47830836371475)) (node (lf 101716973740197) (lf 116556688949264) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972254741) (lf 918834387998048310) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 1044949473161969744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121508719730837) (lf 918820090991370268) (lf 121508719730837) (lf 121508719730837)) (node (lf 864792845495992472) (lf 864774699795087384) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272279) (lf 1130494775330652172) (lf 15101272279) (lf 15101272279)) (node (lf 134155989614776) (lf 90169483231246) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 891803995751956615) (lf 3408183) (lf 135253084520516) (lf 891803995751956615)) (node (lf 8633859947400709554314) (lf 1008911876090257472) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 1008893184392626206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 5435957261) (lf 3211625) (lf 7969885249331675054128) (lf 5435957261)) (node (lf 4362477615) (lf 963856087935844368) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898132620) (lf 8265060175009817395246) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742797) (lf 1130522265537675312) (lf 7315742797) (lf 7315742797))) (node (node (lf 118209782145171) (lf 131952334995472) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796967) (lf 8264843990133075312664) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 8855355995265201438784) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367650955440) (lf 1108013062084804712) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 999903581552459918) (lf 819741998096760862) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056383) (lf 963853891597418520) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1130534357749841932) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 129752305074196) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 7969876227838769135638) (lf 1138821)) (node (lf 1026915284114751620) (lf 918828892922937388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559213) (lf 819740898920677404) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1130534357884059662) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740152582149) (lf 3162439) (lf 7231871364596804927524) (lf 24740152582149)) (node (lf 103915728511117) (lf 1008918473160097859) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416071) (lf 8264952087519248678956) (lf 5436416071) (lf 5436416071)) (node (lf 6778560549) (lf 1130500274499485732) (lf 6778560549) (lf 6778560549))) (node (node (lf 83418980840616371656237060) (lf 3449251) (lf 9002983993249698086980) (lf 83418980840616371656237060)) (node (lf 131954281685164) (lf 954862082686615568) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750395977) (lf 954862082686779444) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574767) (lf 1071957876786708536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48932092846101) (lf 107212584845336) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 8264916047727113371672) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1080981565829988424) (lf 119311441649815) (lf 119311441649815)) (node (lf 134705544077493) (lf 101164465455116) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 172037) (lf 3473693) (lf 96768163708966) (lf 172037)) (node (lf 8486322024707295297670) (lf 819754099167117364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341855) (lf 954848891365916700) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1098963531162615828) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552966797) (lf 3375445) (lf 7969885242734605287460) (lf 112711552966797)) (node (lf 61026049810471) (lf 117660831432790) (lf 61026049810471) (lf 61026049810471)) (node (lf 1925323) (lf 7822338316140471222316) (lf 1925323) (lf 1925323)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 89620398407696) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339638579221) (lf 116553870278672) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 864791188845625398) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 1130534361507938372) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1302683) (lf 774704902311346204) (lf 1302683) (lf 1302683)) (node (lf 3825639449) (lf 8855247886883911794712) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348809) (lf 8855446079352376918102) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577798361) (lf 8707691942095406694412) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 188423) (lf 3408175) (lf 135251742343216) (lf 188423)) (node (lf 466993) (lf 1080963977066709046) (lf 466993) (lf 466993)) (node (lf 106115624272048) (lf 8264952079822667284510) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709958095064) (lf 1098963531296833558) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96217938911367) (lf 3490139) (lf 7969885243834116915238) (lf 96217938911367)) (node (lf 131403384938639) (lf 864774695634010128) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 7084369475098456277038) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258185) (lf 1130537658029604902) (lf 7047258185) (lf 7047258185))) (node (node (lf 84023517546404981246148614) (lf 13086818320) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 1080987063388209168) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 8855401025763917086774) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107185) (lf 1130531064315183192) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990895282651873420) (lf 963856087936163868) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516139) (lf 1080947480969412632) (lf 516139) (lf 516139)) (node (lf 123709622493337) (lf 1130504670935449612) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711431637323710524) (lf 134149948997646) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 598033) (lf 3522871) (lf 135253218738246) (lf 598033)) (node (lf 59926403964941) (lf 105561572532288) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111747289221) (lf 8855355976573503766558) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 16846028880) (lf 1892547) (lf 1892547))) (node (node (lf 10134659219) (lf 3244397) (lf 8707746009480191049784) (lf 10134659219)) (node (lf 62125695688721) (lf 86866250678288) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040730827) (lf 954858786970566702) (lf 16040730827) (lf 16040730827)) (node (lf 7315693645) (lf 1130533260654116912) (lf 7315693645) (lf 7315693645))) (node (node (lf 118209782145159) (lf 8456265744) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 6420178589958019465240) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 954868682575216704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896691) (lf 1130537662861443182) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 954849988058832926) (lf 352291) (lf 352291)) (node (lf 1400987) (lf 6346391615862070296604) (lf 1400987) (lf 1400987)) (node (lf 1810587) (lf 10403037198) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 8707691946493453205524) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 7969930271034297679894) (lf 1138823)) (node (lf 3691372583) (lf 963877534184423468) (lf 3691372583) (lf 3691372583)) (node (lf 12684992669) (lf 8265006121918684200988) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 747682760227078164) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888517) (lf 3293511) (lf 7969786163542802956324) (lf 24740957888517)) (node (lf 8707709976289488486564) (lf 112158642372675) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436416069) (lf 8264961094718503436332) (lf 5436416069) (lf 5436416069)) (node (lf 15638241445) (lf 891802896575283236) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626131) (lf 3391869) (lf 8560226107782356140102) (lf 99516339626131)) (node (lf 7717953587) (lf 98964502642704) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 98964502806580) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995246) (lf 1130538758749208632) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119309428007063) (lf 954846689523949592) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076626847213796245654) (lf 6715398552731947221016) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 8265096220299510841420) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975162423) (lf 134149814779916) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 4630618117) (lf 3408159) (lf 118758396592166) (lf 4630618117)) (node (lf 7046750245) (lf 98960878886964) (lf 7046750245) (lf 7046750245)) (node (lf 12819292335) (lf 8855446047466539712540) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 747682760361295894) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707914) (lf 3539285) (lf 8707908128071660404772) (lf 918828892453707914)) (node (lf 91277957943850287122169894) (lf 123156242088032) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 8265096202707324796972) (lf 44535388921869) (lf 44535388921869)) (node (lf 6912794663) (lf 1130512369261789222) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 107212852920336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 64325255864357) (lf 954875276826345488) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 918834384642572342) (lf 14295916691) (lf 14295916691)) (node (lf 7584210993) (lf 1130538759554515012) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537050976269) (lf 819744752848519196) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416639157) (lf 7896026202248525037592) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332377) (lf 698136016963354636) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443580601) (lf 8560226075896518934540) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764917767) (lf 3244337) (lf 130854232637496) (lf 4764917767)) (node (lf 3154485291) (lf 105564055601216) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 8855256897381701435422) (lf 614467) (lf 614467)) (node (lf 843877) (lf 16845668388) (lf 843877) (lf 843877))) (node (node (lf 783713206178758790) (lf 3408225) (lf 8707908129171172032550) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 963853888912556048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 819750798149206062) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145189) (lf 1130504673351368752) (lf 16175145189) (lf 16175145189))) (node (node (lf 87421443301511) (lf 116553870237712) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702322458773) (lf 6346382606463792283672) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1080963974583681078) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 1098997066737025112) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551816850382935736334) (lf 89620667678748) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 8265060162915189489688) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 936833944040112140) (lf 778333) (lf 778333)) (node (lf 1040497) (lf 7674638246268285353998) (lf 1040497) (lf 1040497)))) (node (node (node (lf 2885787659) (lf 3473723) (lf 127557845188696) (lf 2885787659)) (node (lf 59926403915789) (lf 112163272884296) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276495052932) (lf 954849990877544478) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925283) (lf 16846225512) (lf 1925283) (lf 1925283))) (node (node (lf 14161207443) (lf 3244399) (lf 8707836081472738623544) (lf 14161207443)) (node (lf 35737416605713) (lf 86869874556944) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040845521) (lf 8855446057362144362542) (lf 16040845521) (lf 16040845521)) (node (lf 132507057873101) (lf 1130537658700693552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7896026202252887867526) (lf 734173610880778264) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 7526983234382605828120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 5534689831825006821388) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 1008893184392585246) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 774704902646890524) (lf 1548349) (lf 1548349)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 3449251) (lf 108861718052886) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 96768029491236) (lf 1204363)) (node (lf 56628540203047) (lf 94566456254508) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592303) (lf 1008892084880998428) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 1130504671472320532) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 8707691955289546227748) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 1008922871206674499) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973352521) (lf 8265006130714777223212) (lf 5973352521) (lf 5973352521)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516339658901) (lf 3506557) (lf 8707836094666878156880) (lf 99516339658901)) (node (lf 12282405043) (lf 1080963973643681808) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 8265096207105371308084) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192058031) (lf 1130517868833275972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 972878684850667668) (lf 1080953530968047640) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953558581) (lf 7895990173451506008088) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 963882478899740748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880279) (lf 7231862344203410636812) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 134151559610406) (lf 10000375941)) (node (lf 466983) (lf 1008905279020490804) (lf 466983) (lf 466983)) (node (lf 1581121) (lf 7527046288075924013086) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 882790749182656534) (lf 1826975) (lf 1826975))) (node (node (lf 17043571204107) (lf 3473751) (lf 7969786164642314584102) (lf 17043571204107)) (node (lf 97318524510375) (lf 131949851967555) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 8855401020266358947884) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257831) (lf 1130522264866586662) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 107213926793232) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 112158642372624) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 1080963973643829302) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 1130531063107223622) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164998020038606860) (lf 878307490923020316) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288703129) (lf 864774696171208728) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792317210304249880) (lf 10403020812) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 135256306679992) (lf 9076842996352382992396) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 118760409858116) (lf 13355835527)) (node (lf 11611234443) (lf 918841539252813888) (lf 11611234443) (lf 11611234443)) (node (lf 1663171) (lf 864777998329970718) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 16845766704) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3288473615) (lf 3195235) (lf 7674728336952530599984) (lf 3288473615)) (node (lf 3288719405) (lf 774704900767711248) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 864786794422992942) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 1130512369932877872) (lf 16040960235) (lf 16040960235))) (node (node (lf 118207768879239) (lf 123151745048592) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002839869819446395028) (lf 702645109585575960) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1008911876090298432) (lf 117112149942421) (lf 117112149942421)) (node (lf 1085498367919587536) (lf 1130533264412213352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 783715955963707422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 8265096191712208519192) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 925793) (lf 101165002326036) (lf 925793) (lf 925793)))) (node (node (node (lf 11476787339) (lf 3408193) (lf 135254426697816) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 123158389325896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736542807803314182) (lf 8855446048566051340318) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 16846274670) (lf 1876069) (lf 1876069))) (node (node (lf 46731190509587) (lf 3228021) (lf 7969885260326791331908) (lf 46731190509587)) (node (lf 91882494649641645491191824) (lf 1008900880973791248) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040648847) (lf 8264961099116549947444) (lf 16040648847) (lf 16040648847)) (node (lf 132507057627309) (lf 1130511270958104632) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677910037) (lf 810737553325326360) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957927) (lf 8855148807692109463576) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1008918473160097864) (lf 65426780905495) (lf 65426780905495)) (node (lf 7852564533) (lf 7969660049559096819724) (lf 7852564533) (lf 7852564533))) (node (node (lf 3020201989) (lf 86869874860062) (lf 3020201989) (lf 3020201989)) (node (lf 532541) (lf 8855211860285916020764) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 1130504671069667342) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 130851950936086) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 548883) (lf 3178765) (lf 8707691947592964833302) (lf 548883)) (node (lf 125906229436549) (lf 819749701120606252) (lf 125906229436549) (lf 125906229436549)) (node (lf 499757) (lf 8264952078723155656732) (lf 499757) (lf 499757)) (node (lf 6510321741) (lf 1130531059349127182) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888523) (lf 3260741) (lf 135255903092846) (lf 24740957888523)) (node (lf 103915728511141) (lf 954875282128011340) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 8855220876281263800364) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 1130494776941264932) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3228023) (lf 8560262135479863541828) (lf 46732801187861)) (node (lf 105564995961004) (lf 1080959575597105168) (lf 105564995961004) (lf 105564995961004)) (node (lf 1071978771065127054) (lf 8855301945472603127860) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1067481769849749676) (lf 1044936279022436408) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846103) (lf 864774695835664408) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669463) (lf 7527046284777389129752) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748167) (lf 1080980466318344264) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547861) (lf 90169349013516) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 3375389) (lf 129753378816036) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 95668451393582) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341879) (lf 8855355975473992138780) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1044920335634071572) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3178833) (lf 7969876235535350530084) (lf 95118293049477)) (node (lf 61026184060967) (lf 1008923970718318659) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679563) (lf 1008900880974020652) (lf 1679563) (lf 1679563)) (node (lf 7449944167) (lf 792724804284579878) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516339626117) (lf 3441023) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 1080969471201902608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16175079633) (lf 8855446060660679245876) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 1062957274601717828) (lf 1974385) (lf 1974385))) (node (node (lf 237595) (lf 734173611149213724) (lf 237595) (lf 237595)) (node (lf 3825655833) (lf 7527082313574408159256) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 8855446078252865290324) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 8707610877302113878028) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13221798021) (lf 3506477) (lf 129754184122416) (lf 13221798021)) (node (lf 466981) (lf 100060390514742) (lf 466981) (lf 466981)) (node (lf 869299194305118384) (lf 8264925058224903012382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709890961617) (lf 1130522263792844822) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911371) (lf 3391835) (lf 7674728331454972461094) (lf 96217938911371)) (node (lf 105015240155279) (lf 783709901133381648) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939109294114947084) (lf 8264952088618760306734) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 1071947981182058534) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371463) (lf 105557613084688) (lf 47830836371463) (lf 47830836371463)) (node (lf 101716973740181) (lf 1008923970718318608) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 8265096208204882935862) (lf 64327403610133) (lf 64327403610133)) (node (lf 7583965233) (lf 1130531063778312272) (lf 7583965233) (lf 7583965233))) (node (node (lf 846763051944411276) (lf 954852741669879836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499755) (lf 954846689523990552) (lf 499755) (lf 499755)) (node (lf 123709622509721) (lf 792718755963994124) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056435) (lf 91268994875406) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4899086343) (lf 3424567) (lf 118760544075846) (lf 4899086343)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 1080950779504295966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131))) (node (node (lf 5436219409) (lf 3228009) (lf 8560181059691454447664) (lf 5436219409)) (node (lf 3288719377) (lf 1008892084880637968) (lf 3288719377) (lf 3288719377)) (node (lf 8707854107422429315212) (lf 8855355985369596788782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 1044931880975925296) (lf 7584194637) (lf 7584194637))) (node (node (lf 100615985488007) (lf 131948912074768) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772796951) (lf 8855139800492854706200) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 918839885556187200) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 1130538761970434152) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8191210140077751713934) (lf 864777994370547742) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1466539) (lf 8855446045267516456984) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 1098963530625744908) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 134150351650836) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 8707745990788493377558) (lf 1204357)) (node (lf 1026919682161262724) (lf 918841537910636588) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953559197) (lf 8264961085922410414108) (lf 12953559197) (lf 12953559197)) (node (lf 761941) (lf 1098963530759962638) (lf 761941) (lf 761941))) (node (node (lf 24740957921293) (lf 3211591) (lf 7969741127546529169444) (lf 24740957921293)) (node (lf 130304007577741) (lf 1080976068271767619) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973286983) (lf 8855247897879028072492) (lf 5973286983) (lf 5973286983)) (node (lf 15906709733) (lf 828752495148040219) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321931657363) (lf 3187075) (lf 9076770969544670511172) (lf 86321931657363)) (node (lf 1466419) (lf 963869282075574288) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 963869282075738164) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324271) (lf 1130534360702631992) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5973155865) (lf 918817891968114712) (lf 5973155865) (lf 5973155865)) (node (lf 7010591510958326464662) (lf 8855211858086892765208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 117656200593480) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 114358605185036) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 303109) (lf 3490077) (lf 101166210285606) (lf 303109)) (node (lf 3288653861) (lf 864790095440904244) (lf 3288653861) (lf 3288653861)) (node (lf 12953575607) (lf 8265105201110486532124) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1107970730417373204) (lf 6376054815) (lf 6376054815))) (node (node (lf 774704907278172292) (lf 3391829) (lf 8560262117887677497380) (lf 774704907278172292)) (node (lf 61026049810447) (lf 1080987066810892384) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663115) (lf 7896125292435443646508) (lf 1663115) (lf 1663115)) (node (lf 7986864231) (lf 882796796832153638) (lf 7986864231) (lf 7986864231))) (node (node (lf 6641530511650192507012) (lf 107212584452112) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 64324987412517) (lf 123151745351696) (lf 64324987412517) (lf 64324987412517)) (node (lf 5704933395) (lf 8265006136212335362102) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 1098986071620747332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 878296495806578716) (lf 1269907) (lf 1269907)) (node (lf 4362543129) (lf 810731504266543128) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348761) (lf 1008923972731666518) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577798329) (lf 7674728317161321299980) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 319495) (lf 3440943) (lf 118759604551736) (lf 319495)) (node (lf 860209) (lf 100066497904694) (lf 860209) (lf 860209)) (node (lf 106115490054320) (lf 810734802801426462) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095056) (lf 1107970730551590934) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 10671480967) (lf 3539291) (lf 8560226090190170095654) (lf 10671480967)) (node (lf 7010555477762724118670) (lf 83567715745808) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 819750794525327406) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161865) (lf 1107976778201088038) (lf 7584161865) (lf 7584161865))) (node (node (lf 87421443301523) (lf 112161125400592) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973625493) (lf 123153758814224) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 963870384271835190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 1130533263338471512) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8117414155484147122316) (lf 1008892084880957468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 83571340017688) (lf 417835) (lf 417835)) (node (lf 14564368537) (lf 882790748511567884) (lf 14564368537) (lf 14564368537)) (node (lf 8523800687) (lf 135249460641806) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 598041) (lf 3359035) (lf 127557308317776) (lf 598041)) (node (lf 26941055082509) (lf 107215269642304) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026937276964839618) (lf 918821193858514974) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1892515) (lf 14496235547) (lf 1892515) (lf 1892515))) (node (node (lf 12013707411) (lf 3260781) (lf 9002893914660080746552) (lf 12013707411)) (node (lf 4362477613) (lf 963857187447488528) (lf 4362477613) (lf 4362477613)) (node (lf 14027415695) (lf 8265105211006091182126) (lf 14027415695) (lf 14027415695)) (node (lf 7315693613) (lf 1071953478740197424) (lf 7315693613) (lf 7315693613))) (node (node (lf 6715326495144419672198) (lf 13087260688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 65424633159703) (lf 65424633159703)) (node (lf 9002984002601856041108) (lf 8265105220901695832128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662547) (lf 78074720927756) (lf 16443662547) (lf 16443662547))) (node (node (lf 417827) (lf 963857187447529502) (lf 417827) (lf 417827)) (node (lf 2056363) (lf 7526983236581629083676) (lf 2056363) (lf 2056363)) (node (lf 1827027) (lf 16845488142) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 7674728321559367811092) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 8560226081394077073430) (lf 1204359)) (node (lf 3154436103) (lf 1008900880973979692) (lf 3154436103) (lf 3154436103)) (node (lf 864795044384964764) (lf 864776898818342940) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 761885) (lf 1130494775867523092) (lf 761885) (lf 761885))) (node (node (lf 42333143932933) (lf 3342663) (lf 8707655926492527198244) (lf 42333143932933)) (node (lf 8707655931444491223180) (lf 112163273293900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 8855256905078282829868) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 1130512369127571492) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670547) (lf 3416479) (lf 8707800060372300988486) (lf 117108525670547)) (node (lf 3691405331) (lf 100060390408208) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418129) (lf 7822338320538517733428) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194347) (lf 891820488761327684) (lf 16175194347) (lf 16175194347))) (node (node (lf 119309428007061) (lf 963853888912908312) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651826838) (lf 783709902878392344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 8855392030659290234956) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975031351) (lf 135249326424076) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 127554489745446) (lf 2483200005)) (node (lf 3825606695) (lf 918833290969448500) (lf 3825606695) (lf 3825606695)) (node (lf 12819292319) (lf 1008892086894460956) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 792718756635082774) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980775231620) (lf 3359063) (lf 9003074047650059616292) (lf 7527046286980775231620)) (node (lf 91277957880799342247591950) (lf 123153758814275) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710789) (lf 8855392013067104190508) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040927463) (lf 936839992360697894) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 89620801110032) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 64325255864341) (lf 963882476215304208) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 954863182198407222) (lf 16309215443) (lf 16309215443)) (node (lf 62129856716849) (lf 972886381565771846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478020865789331144716) (lf 819740898585133084) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288719513) (lf 8264961083723387158552) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972287513) (lf 1130481581190922252) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443449529) (lf 8707800028486463782924) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4765048839) (lf 3162419) (lf 134152767569976) (lf 4765048839)) (node (lf 3154468875) (lf 105557948653632) (lf 3154468875) (lf 3154468875)) (node (lf 680003) (lf 819742002056183838) (lf 680003) (lf 680003)) (node (lf 942181) (lf 11141341222) (lf 942181) (lf 942181))) (node (node (lf 1140973581) (lf 3440993) (lf 8707691961886615994416) (lf 1140973581)) (node (lf 8781505959783715618958) (lf 1008889885857349648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 864786790799114286) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957033582820) (lf 882802294390292528) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 100615985504407) (lf 117658683621392) (lf 100615985504407) (lf 100615985504407)) (node (lf 6936804533563976614036) (lf 6420169582758764707864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 918839882200711232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856689) (lf 1130537661385048152) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960965571011592206) (lf 85770363232284) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 8855355973274968883224) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 972862741059141644) (lf 761939) (lf 761939)) (node (lf 1040481) (lf 7969876223440722624526) (lf 1040481) (lf 1040481)))) (node (node (node (lf 5033271307) (lf 3506491) (lf 129756868477016) (lf 5033271307)) (node (lf 90671650296583557193433100) (lf 116559171977288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8412670172895966150788) (lf 8265105202209998159902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 15838961772) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 9002983986652628320312) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 94562832187408) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040730767) (lf 1008901982499110958) (lf 16040730767) (lf 16040730767)) (node (lf 132507057873069) (lf 1107982275759226928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026205551489900678) (lf 711652308504789016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104703966975552176150) (lf 7822131139562495524888) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254343) (lf 1008911878103760960) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 81373255860236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1466531) (lf 1080950779504255006) (lf 1466531) (lf 1466531)) (node (lf 4362575925) (lf 7527046286976412385308) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 792718756098211854) (lf 1728715) (lf 1728715)) (node (lf 3482023) (lf 118757322850326) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335435) (lf 3326229) (lf 101166076067876) (lf 1335435)) (node (lf 100617059360903) (lf 107213927465004) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592287) (lf 1080949679992668188) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 882790749048438804) (lf 14832804045) (lf 14832804045))) (node (node (lf 81000834017453136398098436) (lf 3440973) (lf 8781478931584518651940) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 1080980466318344259) (lf 1433647) (lf 1433647)) (node (lf 7047094345) (lf 8855301941074556616748) (lf 7047094345) (lf 7047094345)) (node (lf 16443547813) (lf 1062939682415673380) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108525703317) (lf 3539325) (lf 8707908152260916215888) (lf 117108525703317)) (node (lf 12148170899) (lf 100064014286864) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755344) (lf 8855392017465150701620) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175194287) (lf 972885282054144068) (lf 16175194287) (lf 16175194287))) (node (node (lf 972878684850667668) (lf 83571339714584) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825655861) (lf 8264925054926368129048) (lf 3825655861) (lf 3825655861)) (node (lf 9076770979996205891734) (lf 8855446073854818779212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880247) (lf 8707601870102859120652) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 135251071254566) (lf 11074117765)) (node (lf 7046897703) (lf 98966986276916) (lf 7046897703) (lf 7046897703)) (node (lf 11806208975238779568176) (lf 8264916051025648255006) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297))) (node (node (lf 25839664226315) (lf 3490135) (lf 7674674288259443916838) (lf 25839664226315)) (node (lf 97318524510351) (lf 131954482593904) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 963864886713696300) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 1044926383417786406) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 95668450738192) (lf 47830836387863) (lf 47830836387863)) (node (lf 93091568025198314593337364) (lf 963886874261880848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 100064014434358) (lf 48933972369477) (lf 48933972369477)) (node (lf 7584194609) (lf 1130533262130511942) (lf 7584194609) (lf 7584194609))) (node (node (lf 85837127663780156267462668) (lf 85766739353628) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526453) (lf 7896071238244798824472) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 16845471756) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306548920) (lf 82472901722126) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 11208417415) (lf 3506485) (lf 127556503011396) (lf 11208417415)) (node (lf 15772000427) (lf 954868679756505152) (lf 15772000427) (lf 15772000427)) (node (lf 1728707) (lf 918821190503039006) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 12349300792) (lf 1892581) (lf 1892581))) (node (node (lf 5435957263) (lf 3309923) (lf 7969876242132420296752) (lf 5435957263)) (node (lf 35737416622125) (lf 810733698323546128) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 1008901980485648430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 936845489918836784) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 123156241842192) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 7526974227183351070744) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1080969471201968192) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587504) (lf 1071984265065775208) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 855771350710796430) (lf 810737553727979550) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 954846692342661144) (lf 1564851) (lf 1564851)) (node (lf 679963) (lf 1062934733606715404) (lf 679963) (lf 679963)) (node (lf 925761) (lf 107762072190996) (lf 925761) (lf 925761)))) (node (node (node (lf 7453250302387237781643) (lf 3547567) (lf 129757942218856) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 131954482479176) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821732469624815622) (lf 1008893186406088734) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 16375513115) (lf 7315726437) (lf 7315726437))) (node (node (lf 46732801122323) (lf 3277173) (lf 8560181070686570725444) (lf 46732801122323)) (node (lf 106114751783085) (lf 1080958476085461008) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978771065159878) (lf 8855256909476329340980) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1080994218402152652) (lf 891813891691561016) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 31337759301653) (lf 810731500307120152) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957911) (lf 711652312464211992) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 1080976068271767624) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852433461) (lf 8707529812508821061644) (lf 7852433461) (lf 7852433461))) (node (node (lf 6778363941) (lf 107212987940894) (lf 6778363941) (lf 6778363941)) (node (lf 4094074925) (lf 774704906270769180) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 882790748645785614) (lf 1663131) (lf 1663131)) (node (lf 3211529) (lf 135249997512726) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p30501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x494e22d80610b2e1212283c61f0ad9000e00180c488eb011423a84730aca141a928c7a52485493e3a886d68a0f129c30045038a0617c4283524d8d12152c3c0480d921e203247ac90911e9492e1398687097e48e21c3c195070d492634992218ac24882437c92310de0f4a0c0c0eb0302151401c810aa48f062c2a385ba88f711ec03847038d1e1b743a48702a48b195423e447b900a21e444b845308f5490e0f9916c8ae71e941ca456f8ade179c2b952418fde1e0291fc7a50b3d48f60628811112148be31081c89107220c4888057245d208648788208b1f17dc2cc44db88b2136a1c3c58f070e05ca1a6c29f0e290d1e1a6834707e548ee2538504a4731b6c37952078d76116c90352378586465a26dc04109b611ca2c8c5910c0148d6358847ca467014490d48dd9222237432e488983e608aa3f7c7ef111148c68df8070a45f223c8e4521da43a01c2916c01d016d48ae1c2822aa44311649105229903220d2913c26307e546fe8df8882a44b070409b522380621682910c04508e9487e35e8562a43b201443c88972391486e22986b30aee11fa90cc2c5232d485e005801b0d3a157c23a5213912a484c36852158be2137a909c8d111d148468dc88e2851b0a340e091f28b431144344854308d1167e2cf85ef0b41483e2e1920d8a621672905c76d0d3a19ea904c54508d1236e22c88da872f1acc2be847e872b0e541ef83969023242440852078b1a1212902c00f001605ba1b0c00b02e10d761b083d706b945b6031916ca407056431d859ca403047c310856ca3ff149c482c6350c9d1e6632e879911ba2444482417782ee3f740c5904e82ef06240c78fe082e705dc00b8172a3fb47f4812824720a147f61258251203d47ee0f8803f041147e6253850082ff47e47f0904f02fe3fda8fcd1f91fba061c7ec51f9831a06047f9470981da04ba382c01d01464502330c7090cc21c128fbc91b108b23e4422484990fe21228fac2550571084635082108abb157430051f380f202ba8f8c0c9004d47be38584fea3db024c7db51eb886a0e3a8f4c0ed02e1479e32f86610e4947962f98500a3c701e406a51e18c7218028efc079016503d60d680f50c0108b6362822c899710c426551dd8bca17a427f465388b2186430d84768ca3194c2f28650a3b70dd44938867921a219a8ecc6212251079621c81e4839b06ac0e651d78c6e192a8eac0790161474e0d881ab016147462998776a39f07d412e8026a39b10c422251cb803219ea8e4c6b508fb114c23e51c788a6015c23f48ff91ee23fa8e2c31d07e5470e0228130a38307cc360867aa37f24443ff485592122152446c88d121e1ff28dec9191163243445851bb8cf61f1c3b9860088cf114423351b9921e22328dbd1b5236e40dc1179024a36f091411d901aa36b40748228235205946ce2f685ff09c146c656a8acb02922b0a8d7c0630a011dbe3e3876e89271144341849308cd46b625384e0a35718d4325476f8ede180203ec25b00fa035205cc0ed026102d605a800d017146a628a80e8a27f10dc89f51a78352109409e81d883c706b40f144cb84b60bfc16a44c5898a176426545838b061fd441b51a598fe1f5463e51a397ce1f545f451a18272113e6bb87d51ae904e63ef87d91b6504ce099800f0271113622783d508991f9e02284708fcb00243f387e4899f01ec26780b2a2b30bfc8ac4825921a20928cfc69308dd467634a86d690074614401519b83e608a22b1c1f30ac546660f986c70451158e1c1822a8ab7156c2b18600a32f07cc35e8228a32b0c941f951938c3e13928c8c78b0f81463e18e83909187011409a47eb8fd6230c2dd422583e608928c6c45908e9462e22c81f1008e009a706c5310c01240630f860091e7243c47947ef8fde2402705ce0d1c1618028c4c6a1008e11ca8c3c8d111110c2e3ad830a903f15145e340ef81de0fca3f9c7f3103d01fe0d8807e857b0b0415e83f2a30b23dc46151838c36129c29184e0a2f313cc27882d4906745e441951818d8a08aa8bfc1f3045945f6076816ea2f710540e551799246234a8bbc129022e009a8bac1130246009a76fcedf09e63b6a0e5c6210395079631e81ad01a607928b5c1ab22d545ce0f986c7045945c6442880b9212202a8b4c1ab22d123b6443881d91ee2072430c90911d91fee3fd8860a2df2444441516d8d8e08aa45bc923116d22ee40c88d49083245c42047f58fea22ea45fc8bf11b221aa8b5c62322d3103c0e65167881a454a460c88312222302897c623225d459642e890d1055458e441891111c9458642e890d1231457e12d82d0a2bb07ec80f515ba25a24728acc40d0889455e05481cca2ab07d40fb83f2a2a7096c14c515187b20b423fbc7f7102e03a2414c87d1033245c41447f98ff2206207ac0f503c5216e48b885aa29f117422f8600a29b14b42c1514b8dd209f28a4c31d228f096c20883f2a28b069c30b81baa287104c08e9128a28307340e48413026944fe0d6815703c5236e34e84748fc71f8c46d865c90a323e4428484b9246212a89ec0ed004d44ee0d681e4a27314c42b64915922e245289bc87b226b248c4195133925620ee46c883a9243248c490513188161112897c1ab015a10540e6512d8ff220ba895c0e91052245c40a41cb8356047c0e551298356072a893c6e107da1802892c4ad09fd) (ReplayFast.packedGroup 6 0x10c416a532f8c3a49c2996c31110dd09fe197827ea63f18cc98f532ba5c21302994d31b09854c9e1ff860d01324c9608381bea647172c30c864ca6434c6c0df531f8b7e193298ec21305a14c6e450882ca63315b42b48045121d44c621783b122614c5e0218208a62b1a5410553138c3a45a2988c20b0412197c005919aa61f18740e6530d885e0edc22451a98126030c17081db2352205c41c4137807a04dc0d581c30c014c2e3498474a27b016489e52fb8a2e4bea69cc54b1a714c2635084d491f3016c47c530790de20fc13e53058e9e1b5a234c02d093211a2981c03f04194c0634f820aa5ff1adc36b52fd8d261b5a97dc88308cd4be63508588a5bf010c96f52f78c7644ea3b8c771064d489601e9224a5eb1a8402392b6a5e7010c34f8355041d4bc645c857ea5df010423844778d42011c23b52ed85860c22975c0ed069e04d2974c351041d1626023918c8b0f16242c38600a5cf15843f352e58d261352971c0472571455e022915689ab010426a52e19142231227dc4f909f54b7e34a92dd869e083a96dc91f0f9912a6254853aa5b31aec36b52d7863a0e4a93bd2770ff94b5602f92b8a5a74b44114865f041e08341a28283057a0fcc1c08224a5a30a1c1a58208a59f0a0c1f9430b858e110418552cd8056035c8e852cb8d62014401580e5259611f28e8c04b23a24b2e4468070a59322c446352c78d3e083a962c31d086a0e4a961c5e50b394b060a980f6a57f1a5410652bd8a62478295dc61f230111a62a28468a5731af434a92b79112466c107914904194ad6350820ea5670f8414c52b18eb61b5a957c6a10419224e144820c8fd71fac449400980721144075800903014ab631c923aa55718e42cc52a98c7a078a953c11d254b104c951c623225113a6432837489c7138c2f484e8a54346b4253929f8bca13fa47cc2cd11f1232e21b83928acb01542b245a18ed616843cd88cb110d11161db8444a53b00d425d9296a537211442b529990e6235294bc51d1152229c8b791b9224d48f602991d1055248f294ac31d06ad4a4e362919aa523098c33d528f8bde17dc282528d8f161e2423b528ba42611f2944c56708ed4a1e23c85028a43190429052858cd21bfa941d1630da14a06219844aa2e31a1c039803504e602748b88466a15f08ec85744938972124a905d20b0a3949fe3209020a4fb19fc39d86d0a4f721dc41352798862112293bd1b900ad046608c80f6922f00d448b4d398d1211a2631d27518c604f469c5275828204fc62852738d2611ca938c40f225149be21981dea49710dc0ef5245963a05245a45235864603da919c65508cd482e4558884a41320f42f151578ace236a8a5c6b70a0512ae255807e9d2f3a5474b8600a28318f40f05127a48a119a491c7b30ae1245e25d849292231f143b687c2921f1a64239490d8c6e44ea485c5ef0ad9242616288f98d82466a004c81d001123de31e913a91eb23d438a48e18d8e121246fc6bb090911d622c847491b306ac8a048d18f92449a467c4072295135622c84d4919b1cbc92548b388b2482a1cbc453072d06ee0d381ba83ab06a40ea41db8352076a43fc62322ad06f60d381bc837f069c0df41b7834e06da0dcc1a703711196228846483bb06a40ee41d9835207620ebc1a903ad11fe229847e892f125c904486d90fe21b241ec87f107920c643f883090eb236443a48a391b222ca43cc8d911451fc643c87f0900b21e440247ed91a21fb244ac8d11129228647c88a0913323e444c481791f2205a42ec90d10b921ce48b88728fd3245c3f4489d922e227243bc92310ed218e4918862919723dc48548ab921222aa404c91110110c6e487831a8cbb238432e48c991be19722f1c8cf0bc5231e46485e2918b232c2f14877918a178a43ac8cd0bc521ce46385e287a721dc1e9487190e60f4a42bc87507a51fa643883d28637215c18d40098fd200223f6c7ed00111fc63f88008a45f06ac91751d180a648d28e4c48f246508460f88210a33f1f1c8e8405780ae47223f3c4590fcd45662189158a33b11648cf456380be158a3bbc6bd233903de0d780f68dc31f1c3bb426583ea0992113c1f3044d071e0d581c6839306ac0e441cf8356073a107c1f1041d082e0f8820a841b07c4106447188b211c223bc45908ed14ee3e486e0890b116c242432783ee0c9a22fc45f0a7508260f8820883c306b40f041e7835a079a0efc1ad03bd11ce22c847288df1164237438d80be0e32929c6c324a5487e02f921ea46f016c91b517380c645ca8c4c4592311135626a8472a4db14c42cc526b829e009a14ec4af0c010a5e14b83d9053949a62f48504a4cf1c7c3b048c181f206722dec5a1118216f2932c7290da1497e2f183d324be2332904c0392411498e00e80aea4c317942f4850089b71a6426d5149886a4522417c82f07a6497e46c8876a4bb179c2cc437d86fa0fca8c0c4a709c90e360f9838d2301496e2fb85a2a4b30a7c062522b83e60e1436282268457129c27f422983e608ac114837d05791c1631187048b2b07cc2ca48af922e22ba904c4510d064822414c829087d1596229922a8abb15942ae446988a211a2116c05f03e60e3411652578d5611f28b6c1f322d949560658026a45715e423f516d870645b203dc07b0c011656362922a8b2316542c8520780c2481a27dc4fb0c01)) (q (ReplayFast.packedGroup 6 0xfa42fd88d1054e0b44121824f049a23ac3b48ea11ebe233478648eb87d217ec6e08ddb1b96233634a86bd0b2a37ca3b4c5ed0bfe0a942fa85fb11a20fb41f182a705a2090c127824d1906139c16a80290022004c1ed829901c61da446684bf143123361398af88ed31da47918687119a12fc24588f1230e119a3b4c6b108a609cc36d86bd1bbe3a4477d86950d0e233425f867b11d6282c3b487e29bbf1af41f485fb243e16546ef86951be719ec6f1d3fd0dc1377e2fa84790bf6168c7498e331d4612fc2be8cae9907004400983e90bf6011c74e8e910d7a1a4c2ca867b0f6a1b8250dc3832409286678b84f31e350ba60d781ad02f606240be8e911c660e0c0b742a7854e090c17449af808a384a174cf5b049e466c35e8e9c854f17b42ff81b1035e462c27383db07da0a6415382391b86466c35e824f1bb50a9e13982a7097e320c1738af8854f08e4757919b0d7a093c79142a587b60fb414c940505d20f6c1f68299035e0f8c0d88a1b14320a9c90d82a505a207cc01389af1bbe378ca038ddb143e1f3c3e58de90f52379a6efc459097e39924d7c2a7035626bc6ef809112790a9615394031b6a17fc0d785f503620a940f9802708b61422153c2a72802377a50cca1b05d20f6c1f682990bfe06bc1f185ed0362139c22c802703e60b446da82a528060a9c50c8dde854f09bc1398e9e854b0a9c15482a51d8d0a9e2ff85f50bda17ec6f982a71c1536d60d881ad01a9286e17483db07da0a642ff81af07c617b40d881ad1dd6371c7778e8b1b6a09d42738459004e07cc1688ea728060ac406a8df685d30f6c1f682990bfe06bc2f681b105d23bac6e38a1b1d1636d427284e708b2009c0f98ea70cde199c11a93051dcd36d67458275035e06c490d84bf1dae1164013866708e5286e1ed83ed0532501250ccdc31b6a3704152827128050ba61ed83ed05323b0ca0783e31e4e0b3c79385ff035e17b40d8940d04e6500c17494051e92286c0138a190e9e1394a054a1b8bfe17d422d8a1b0e9e1402a02c1af03625012a07cec307b60fb414c8f270bfe17b427b84e5281650366e1822f0476370495f8ddaa81706bc0d8827324363c6c25e918b1d6e50261179020a80b08340f88665004d486e0d781b1141a283c0134f1b9e3612f425c8dce9e37375425f8f1a9eb7090c11c8e849e933d24122823b1d093d2674e822f1d7d3b0e1ed83ed05323c9c0d781b11d863d6c01381f11e913d6e1ed83ed05323c9c761921b1e9308bc74f4f278bfe06bc2f681b103e6009c22c866509ce50146ef8f27041a3a7a793c4591e4e1994360826f141e12ec7a48245260a3d6aa02c5ed0bfe1164273940504e2283ca059409048a376aa04c5ed0bfe11642738271141e502c6e784b928123752a05c27108b212fc25e8f1b048a3c8ca04c74f0dce286aa02c66508b250141398a0f097e08347495407849e371aa02c20d1b81500e0d781b114062804013540184e2370290dc6650419075e09f81d68fd715dc3f5921aa7ff1b1c03192f4a7fb0d4410553fb813206f29fcc6f50df219ea9fbc63b0f4a05ac2ce53f58c164cfa9f9c16302d2009a9f8c26105a94fbe22c845d09bd4fb621b863b02d6078a9f5c6270c5235ca9f4c43702ae077a9f3c63b02b207829f2c63b02b2078a9f1c43702ce077a9f0c60b27b94f7e25384df078f1a748ab918d0152073a140c5f70be2167213dc281078e09ea9e7c5c3279d496e31c925b0a1148ee292923aa7bb101404781bca7b7129c27353d9a206122c88a51bd8c1e1dfc3e691bd27af14b42d58550a7a304741ae42df87f20b7c9e850b5a16a090484944b38d2e1c04338878e85af1774259854e85a70b5c1f082d2a7ab18e40a985c90b3948be08f922ea75f104c9d753d385ba4f4612a827ca79f047c2b553cd8c3a450a9e5c86310b14f261ab878926054f1e3628226a78b1dfc19f53c38a7203da9e0c43106114efe21893bd87864e329ddc2db26a944ce318842d0f2e44ca9dcc40b077a11229dbc05b04494ed642e833ca76712bc03f53b1810209da9d7c11d038d4eb634d820ca64f1014993877f1062247c9c353ab84aa4c1a9d4c40b089144ce0a487d3226607729d3c86f107e09e29d2c43127470efc22453a180be08929cfc69b0415214e41d8852a73b0854159539b881e4d029ccc40b26194e5e29493958ba219429c9c7d718d14e469c3915b037d4c7e30c931ea3b3103c8ec538f879e0cf29c6c40f08914e2e423912d037d4e2621883030895177e19f885910be21bc45185df0aa14e1e37886130f994e1625384dea707217442153818fda23229bfc6fb0dee19ea9bec5d126f7149c3284445885e11129bcc31d06b54dde34c918ca6eb22fc1ba5373824a15b29b8c867106d4dbe3608226a6db1874894536b80b60b529b4c6350c97149c32553678a6a03da9b2c83111694d8e14c935f05254d861e18448a6bf1a6c107535d823a0d6a999c40d05fe4cca9adc5310b354d6610a8372a6af0c149aac3c308994d4e31985c70c9946ae2e391aaa6a304941ad534f8c3a4d362e8934b8c6a19329a4c61d23fd4d1e1df844ca68b18dc89f48578622085442b934390a20ad29a0c42f0772112299fc101037545868b0833ea67b176c263533b825644a299cc8b10a994cde23185a9221d4cd631985c50c994cce218844aa663) (ReplayFast.packedGroup 6 0xa9c732420188b613fa0dac3bb02be503a0a5c1052379027e5958ae101322bda03bc3ed07c606c40d680d509fa0b4203acdb500ea2cd472d85ff0bea13fc280823911f23ada03ac2a51cb63b2c6da8b3500ee1a3c2ff83ed035e0f6c2fa81b100ea12c46ea814b09fe14043a487030526462c77588f9013e12ec11c8eae813f374c6e186b5013d052e0d781b11e92462ca00409f80a211f411c8243049a225c6e18dc11b96201496f921f00e236e40be8dba80eb0a9472d8ecb1b6a2cd403b868f07da06bc1ed81b100ea123424a8f1723160a4c04f82011e81027e2ff85f523dd01d672d8db51baa3b2c59a8077035e06c403a8dd300a208e41218dc31b82462c3bb94011b9e1c9c94b40759cb6090c04f802b1cb636d46ea8ecb166a01dc2ff83ed035e0f6c2fa85ed0bf606c403a82931d2e01441268f5b230e06d40f9921f0b2a225c71985a31d4620142be8071142a32bc1748027135e46ca03ac09f1cb636d46ea8ecb166a01dc0a581b1035e462c78b802b034a08e41268eb31dfe1af48cd8889243e4b7c3bb829f06c63904710872700e9052e6da8e5b1baa052c44888ab0e8e14720a5cdb5013e396c6ea8ecb166a01dc152824d00a206c40d7918b0056052c179831b00ae11f49198eae86374b7c02881b1035e462c90f87770e4e1d2494e8f2b1c3e38f40be92ca85e74b7c02881b1035e462c445880500e208e418d921f0b2a0bcc71e83971e650c6e0bd81af035a38540be818b1c6a3aec1c381711d9e15d4359847e85e701443a39296829701440d881af231600ac77d82391d56052c3ff88a900e20bcc442880b0ed237ec47c82fd1e190bce0bd81b1035e462c77d81ad08ce119432a853d08fe3a4c2ba8e1b02e205f471c414ba2de449a04fce5b1b6a0a947658b3500ee09bc04f87fd23720bcc0a581b485fb1cdc28e41b58bfe17d42f685fb1d2e3a4402881b5243e165471983971d450bce1268e5a84031b743a48700836b015c742414b84ce17fc0d785f50bda06c48c584e10e0613fa04fce5b1b6a3b2c59a8077013e0144027804d1d66390490f824d1dfd027e72d826f005636d46ea8ecb166a01dc0388239049a027c7598e951dfe487c96f8e4102fa388204fce5b05e6093411c826f1b6a37547658b3500ee0a940d781b10a3a229c8dc847d0d4a1ac404f845923163a1475094111d21027e72d826f04ce3b2c6da8b3500ee0a942ff85ed09c21c0c04f8ea11e1a4b7c715409f831603e40d58c191afe040c3a489231ea101de2ff81af035617b40d881ad1bb63d1479d802b1baa1234229805100ee027c1378e9d03e2462c2708f23183229c453a8087004e010c71380fd0ffe01c411c824d02f605f475f8a1b1e0d03f68b787e501fa119204fcddb1e8a3cec6ea807700a2123401585ff035e06ac2f681b104863a740f8918b09c23c8c60c8ca314ea009c02182011c4e342c080810700e246fc2324077835e06c425d8f232316377a03ac04d01d605f403887ff0ffa20048b78809104221542338465013a027c0a6814b05fa195c32c85490a82041c03b8075036a18bc20f831b24bd2cd67658b351ce550460f9940c966b2cd42fa85fb282245b43dc85950b3a237aa08ce5b049a397aa07c7a50725503634783e90bf61b7433d87b50f5e1b8259ad4071b6a396c2ff81af0bda17ec0d88dd5047209347ad8dc31d6e3aac8c592df0f721384757856b1c2a3aec25d85451669502e3a486fea80f3b2c72d82391d7d3c6e1268f069437286c7244db59d9639cc6da8f1b0bfe17d4a0386bb0a11501e15294058eaa45c634786d69b6b0f6c1f6917105260a943aa8f1b07c61ddc1688db4a8071a3c94286d6a80300ac0188dcea5ff39942458e68a47b17fc2fa8508a43734e49118e22a30f090c1268e90a2e30a9434787550e0219a436b4f27876a0d6a78dc2a50dba1d2c78d8f270d1e1c0279bcf37091e122c78f4f379e2e126479b4f49805e00ac6e04f279d9639ca78dcecb1ce61adc152874b07b60fb4149869b0dad3bae775848b25fe3cea775d2ff1e453b2e1278e5a9bab039c0718dd49d8701cc06c923c9d3f0114384447f80a211fa749c1af0356010c0984e138dba4702705c38302f245b42cc4df780a2013c0268edb1d4e45b471b4df384a2092c76992dd1d15378e34c84d308e52a6e771845b1db6116476b85f50bda17ec3da87af1de615a477b85990a8615dc54d49238bda17ec4918d7a995b1af436b4c838eaa1b5a152c2a51cb523c657b8bf50122328a152c2a51ced1da603980d901390a9e73484891ce50a966de82a7054a1da46418cad11e2093c27b8e0491e3093c4788f23008e377e1218e9c91e3038c24588f0995b13c41278f3a990717fc2f684e50ed2038c13983db07da0a6457c84bd049e3d123b4c2430ed1286664f8a0b8fb23312475c6e7191d1da63b48f5b04e60a941ed83ed053217fc0d785ed0bf606c48c580430d2a139c12688eb27fa15c411c8eaf1c2a3b2c25f854b195923ae11c8eaa8ed3093415386b704e60a941ed83ed0532466c47587690e321dda478c4bf22e123ae35b888907b60fb414c85f50bf63a4490f85951c663a8c3dc8e990b3a15ec0c283bb17151da600983db07d2010c34a931523821da4466c78506b51da61f485fb0b2a378a153c2a50022004c1ed83ed053217fc2fa83e30bda))) (q (q (ReplayFast.packedGroup 6 0xa3e00d91ca83df062c40f41ed83da2b240818ade83db041c0828ac083a707c401f802682871a0c23340c589a64622001ce770006050ca0381d3034a01d4031814303a6069403a940700b603120e9c1d31dce092c74541d3849e377a062c5ff0bea142436e814307d217eca0386c103a6158c0f6824f04863cec7028e491d3a114c02880dd0d36069403a8ddb0036002c01580732382083c106834f06a2099c71386e101d648ac14f80c5101e204440487e511221da432d89230962462479141ed8286074c2a48e371db63b9c6fb824b0d563a2c23e869b034a225c03a82a71b8e2014005802b00e237cc0be8e1883a7074c128824f1da5074e78d8ee68287074c35c81430e9245c20a1c143034a01d40f781ed00b6018c91e41ef8f5e074e0f78143034a01d4005868f041e074c77b824d04723c4c76782e90d7a0ed414741ef8286069403a805f03da0ba403a80610bfe17d402c850883a7074c1f483e30d7a0e640a1868f034a01d4005820f0d7a07b41a892df0d6e195c1f683e305a21aec2f685fb0f720efc2b693771e6e1f3c17241d38286069403a800b257e1a3c107801b03e20fa42fd81ef06a2074a147c3ed07c6016c16a822683df1a3c0a181a500ea002c107801b03e20fb41f183e90bf60e4c0f6805b044e0b5436e867b0f0a1b820f6c1ed05e63a9a0f6c239047a3b4a0e9c6e10cf61bdc8b841a5807e37020a1c1430d7a17d42fd81a51d16461c90f8e330f721ebc2ce8e991d4615ec8b88e990bea17b43aa90210c9212743208d8a834b091c1218ed303da06941f683e324564dac2ca41a58bea07b4777921f1c6e07a435e81f30d1e0fa42fd8ef7034a1ed435787cf1db6168c77986e108a615f43b5868b03a507b635e81f3281a1ee454d41d38f322ab436c867a834b0f8c2fa87b51dee487c71b86bd07da17b42fd847908b6018c23f87b9122e504403a82d51dc616748bc8041007a3b7c59a857b0c8219242b48da482873d6c75382331d15000e73b80031b76050c0a6ce530466395a0a1c68f05161d5c5388db48053011c50d400985164c52001c7031cee000c34d828b04160ca424b93fd08ca286c02380430052002c01f81f905b617d42fd8dcb029a16542ce81a5001238147018deb1c1e37fc2a08143244506967248e3d1c2239147278e4d0d0611a42a2876b2481060647f87808013012c0048f4b1e3e375c7118f550a82035c0be923124350026004857b1eca3ccc717868308d2050e4768180801306940d581ad001207b40f78a13139627bc20281d3274d00260a18e2f001237a20a1c04b0ade06b41478e271c5a387c6dc85410d52488c2a185a108a201cc4458c7102861fc2147c0091bb6379c6e7854124461dac3f74009830a012c06b807300123c8c7978541248e200c038414d80b6374a001ce2b114e000c005805b1be2053406b8dc31bb5053623284971c56372c72d88a71e96000c0318f3b0af2123c74e802f030a013423d400388ca125c7158dcb1cb6229c74e802f1e96061402685f50bf616547b2859d051e000c3fe8071091e238479d40038af6061402691b9101a20848e48f3b08fe490c14f82c306c637c4001814c851f38ac45381ab1ba637c406b80df1bb63d1414784d70169372e0d785f50bf606b402f838d1c15229e1258e52892f125c6ea8e34892f38542328a1b0516010c01f800b0052011c48488a70eb24bb470a8dfb1cd2012c24b8f4b1e0e376c7918499031e01cc06b807123a21ff479d880d24b211fa24bc04b0a82094470d8dcb1df63c0c0c5849701ae48c2453ce150016242472f446587b60fa47108e651c721a6c50d828b0086082c1ad87b31c2a11942ff8e211c72286c00585f5114d39a678682511ebd37ee70282511bf539967108e650f7239a2732c5ff0bda286c145803f008e13847324e698bfe17d47158465114e17d42ff91af1c55370e0d581b11b85399618d86609cbf17d42ff84650a091fbe3f7924c9be338141258df09cb739241258e329c431d6471c869b14360a2c021820b061a0efc1ed83e906b61ecc72f82511ce5385670a8e209c7338e43dc8dbb1c833904123823d1d09390675582331d2138e6729824b1ce538d6783824b1d2137561288dd49c5738ac75f82331d3938ae120824b1d09388678382411d553856128823d1d7d37561238e9c9b771d5c6dd4dd3836206b416180d49b870a3c0574dc18d360a441064dbb8d7a45c26dac75722e12cd670c85451dad29c6334870094370a2c9d64a158d3e4ba2500c7b906b526c634a92b0935f26c40478a009247122c23e4917835e06c40f98063004d229e48485048e9702ec28044658586016c48484648cab18c40ed44658bfe17d4453431b8bfe17d4232831b0caa1d643a582c3114f11fc27f48558da2458c48b474b8caa1d5c381ce730482395a32ac31b08ca195232bceef04723b1a32ac07500ba17fc2fa84ff00ea016c3aa94068a933b9c2488eda8637119418d87590eaa152403a800b1ce6126c1278de31dad15261f683e305aa396c6f68dbd1cf639cc11d8ec31cae11fc73445418936128478f447f80c6466218dc31b08cb11943a4874b0e9a01d42ff85f5235e501a232c74d0e9201d402d940685cb338c6b082e51d4e0e1e10a8d3e863717fc2fa850485e7093475542e98032006c35b940c854f396c0718dbc854b) (ReplayFast.packedGroup 6 0x16489d52238822049c05381c69fab3a5c0ef4f719ee203947ea521b8bca17a42844ed59daa094477451f1894e14228f7ced5047a3aa28e5c30f0fd146fe31c84fea17308541d390b8a2e345c475d83bf07824362767c6c51d9d3f0e7e18e85237b0dac7e748c18276108c2e487d51cae30d463e8655081220d440c88c1228946ce21187d51cae31f432a8839106e214443382bb0f9e0332727c4231cae393c6d98dad18fa20e441b87970292214443380cca35f33d43ea8cf6a35335443ea8d52a333091c11e901aa31708f41289036a30f0d241f9518190c6209a8b8d137082211228b1c5c91e653f0e7e082511f85453675d8d76a26f3aec86bc06d1ab9196e0ab90d70cb53bde31e81e31dee44ea893cebb21b301a45e050d787261b148cd805b03bd3d9602d805f1f7d3d7e2e481a0904722bc4114f5b801e05d236cc225276e017c0ef468d8d1a00ec36c4f558b5645327a8c13d06e93d2e09d81e29be718846f94f2fa6de3cba7a4c631234d1c3e12c870f05693d16915936f22e608949db8f4180be496a79dc0ad0c464602799d3c722e6089402f859e9e5f45cc9db85029e070c7476191490f8e3c0a795c1410f2e0dda793c31f06b13c8e5f4806b1b213c7e05d821305a53c6e42288389e2f30fc7028c849e2717243e24f0d987e1fbc6394f0787be0c7c74b913a9e070c748a484350f92375277fc78b024a0d7277dc7910e161f4a77bc14f1d2d3bce131853a8b2b145c30685949ddf07e41ac4eeba0a6407c13a8f8c9dcf33ac10a8d469dc70f8414d4edf87f61342086c05903350426288846309890006086800102113b6e0fc877927a13b4e31e871f1da53b5e0fc835c9da7034c91d41e782b2079a767c05b23353b2e3ec8cf6872b17241ca847f247d3b1e3e4825f07e53b0e20882030f120d62719c1a9226a212c719886e9d7f18e491d4e058c62381275dc7d900da364275bc15524d53ace374825504f13abe6608dd71869395e72b8cf49d572fc40618c009c5b020471647f78fee20e23fcc0e90ff2211a753c5a922993a8e18387629d4330fc6eb8bf09d3b32146eb8c009cd339a464a4e99829e4d9a74bc0cf23e13a56187886e9d2710a40ed4e2d882604747164e9181a24952745c1af063e451a066c2b3079e0dea063c0cd018d37c606184291be121b6436891e9d0b3f2c9db902e9cf7085481742df811e375c16f8e73908a20b2734cdd7181d399634f869b060e435c3e590d89cbf045409380269cb74fcc0f14e57818631f2727ccf518fa35446d680c31ba5393604086569c93017c8cd4e4587ce0f641f68e209c7b2f840a48b7a818f031c0134e39976e352c09f8c529c6f0c843704ab386b20d6c021820c955f2abc559867a8a7712b429d4e358f121ef2719c2b306da0752717c60f122a1f32716c623039d389e40c8dd69c470b4470c82d49c2b44a470a81cc9c43455494883f29c3f0bac17a8c849c3700fc95f441b883a106a70cc05b1111385601e80b29c230734894803d23bd383e10a8fc68837106c6684e0b81ca3e2a702c0c303b5374e0a481d486bf374c1af420188ba0802003c0070215380e89b843e9bff10441a292ce9bf700740ba4df7868a0fca6f9c12b039d208631088209b971bc46e54df18c5e076a6f5c41f03b537a640c84d09bcf105405682989bbf030c09e81d4912700fc449439788260e5a6edc1490c5e07626ecc1250add375e30b93dc9bab19ec6e782210721374e1f3829a9b9f1e7c3d1867a9b97024c13e4dc784f21fa40fc830f06b1370e38b871b0cf5232e18e88ca9b83104c8944dbb8c72141238cc7190e3a19ea48bc2f9087d1c4e21491a88db3146c97d4487890e4a722ecc6350e250ce621886d8806f00dc19c4465894211920f7c49903dd0b5e2ec82d68e0b003438248118f162042357c6270d5d0e66353839885e7245c179492380a2248a0a5c403029536e629c93d49b6b14c49e741d78c5e075a69cc41326b931c6200933e966b1a4c95848ff880a23fa3b4c6350ed1195e20486568b47186c2d14adf8d764bf254dc49924451cbe01c8d388e2b101c9c343978c424cea146c03d0519015602a83968d6310cc48642a98e5e1ac415486db0e2921fe0d5887e94e3103c0e541e78c7a079a1f4c69d07d1245e22d89169427011c95748e180c62382108c047042127be21993e493974e3c13b48ff8c2a4fea476c61510524fea453c6370b9a193244bd18909b60a4a410d129039a01e48bb481f8252073a408c31d02563c9a407c60f020610240dd480d8f3e1e8c9fc48038c3614a432443f987f20bd421f43c78c460f1a3f7c61127b9134630a84d083cf10e406981e68f3337646eb860082d705ac92547698c36148c32445838b060762389c5270e0714142f486488def18bc09f81d88db30c0c8a884468d5f169c8a6468b8f164dca32dc157086e0e3a32bc6170379168e253852309c9168660980911aad16560748813102a44d444e933d03b51526291864e87970f2c28244d98a4a4602268c09103790f2e8f1805d09fd0d961b282b286f3134426c860086ef0de41e583768a831b6c38943398a8e0ce40854497807a0704916922488cb1a0c941922287d3011494443998cfe4992179c69308e6018c8c688df05d3187c25392bc83a706bc0d881d285cb01640bc42a78dfa02c203bc05d00ed)) (q (ReplayFast.packedGroup 6 0x38143c588351c5e2f7274ec0bd1182383c8c54ddf9c0a377c6a94e9591824d72512c8c1017a383c47b8779144a188c0348e94944b01a43bc88c1144a3a565c68bd505c239a612a80c09c1f104c08e93af27720f7c9e44a258f16104c29293de91ef01b466f459584fa4c1c42385e110f2131a1b2c2eb05c2327216fc0c30b290876739827c817b087405e9376851b084c1c8421d817a08742058c0111823c342198364843b102c94880bd144a300205ec21d1d9610744608e1f07f6069c05e8e69011e09546eb82df1d2a21bc41687d90f960c3c422904b1f2a383c13b83d503f20d741468fcd018623dc63f4e69843a23047344bfb8dc61b6629292ba843b2fec36c90d88437087410d93809d2b1014413883f036e3b5c13b4e0f880a0d641ad81f901f2383a36ccbfb1e26102c05e88c127521b6418e835906b607e407c8e9d0812451441688451d42023c467c25504ed1b665fd8f132752102c05e86d904aa023c20288c11d3a069c6eb8827105a211413b88cf03f235441ac84231d291b664608bfb1e264ea436c8ecea173170489c46d9886632545c68e9d06121b6485c53a99e26102c05e8a250866111c16d93d1063a0d641ad81f901f24ea4202808f04aa383e70781b6a7a3102c7898a250866111c16d80bd034e10249d4808f04aa375c413882d108a09dc0fc8359061e449443753a99182462e0348b8c9daf03e476b4a25881602f4460844926820f7c1ac8ab303f2197c36a8a25044e462a789c069173d2fee0d380bd11822fec66d8c9d080e375c04782e104aa209c416884504ee07e41ae81211e260d641ea8dd7104e298c53393a91dee316a9d4d135085238146bb4f13861e0c7443784231a5d2fee20580bd11824c3422483df06b22acc331865f0d2a38d478987a6817b2fec05e9377982a1f6461b52dba3c6002c8f94bfb817a2fea8decc5b234b1f6463f4f179d96336a755cc9d1cd31f646614bfb91823aec66d8c9d080e375c1708255011e20b442288cf04fa35d43718779193a336c17082550182358c5318a670f121e146e185251d4507fe74b81fe97e310cc89d47118c3e137a1b2c309088d07fe31e923b0f121e146e140c1880e1c548fb8dca817f18f491d40bd817a10cc9d440bd81822304767840b089210bc05f878b017902fe46080c1085e39a41ef80bf03fa07fc12a82e108162d9461b8bf11d56101c0d4813d06ca3fcc7e58789240a01648be820d06ad02f606080bf03fa07fc20281a7118239a412a82e1042a02f4742806916f60d945f440bd817602f20ffc8c1171a2fec6618f17106a2064407878b19690306205877911821c44224842f03fe02ec0605125884610ac6a94f658c7a44fa786c8c11d9f3a840fe8e9d234a3b3c61b87d518693b3e12a808f1bae209c4169135108a38144678db29d43330c3ea8cc09d3b0bb41708cc086cb0d947024e0f9ce609da1b2c83510721fa44288364944b030c75082e1187d1c466008c8519ea3a7430b84090dd21c3e41892da817f230405f8309089902fe2059291017d0c5e18e923d1d9e0e4a0ffccf7188e10b40ff41fd885210ac63f40bf881602fc2178448817f102c05f844883d31d6489240c199a233dc213878b017902fe9bb88c1017e02ec9db83171cd208548cc8e84817f4ddc20583df06ae049420c88c1017a0c5c7348e0f044a4f1c7e591bd1ec902f6460935d1d56069c05e8ea11cd2030c06080bf03d102f63bc88c1144228946428c471d3a02f4418891f0e2a339425381fc86331494282871b0cf64fe434e84de862f334467b842703ff33dc6238e9d245219520fec8c126ba3aac0d3852527a23a8473480c3018207a60f48215187e27d463f8f0d081209540fe81ff104e21bc425831706321c3c15a87f10e2219729e8c8c119a233dc6238e9d0c62209c89a81d9029233bc3c487851b8636ea9e7c82706ce21ba9bbc8c108161a7c1068355001e002c9bb8448a317462c82882411d094eb62fc85eb0ad54e3e416884504f539a67348d5318a64e1e413842b226a3812750ceab01863a8461f8409105a023c12a884504ed4dde217843326d54dce8c5902f048241429b5c1a3033217240bc535d85ce0bc4642533f83ca31f299dc6c50f79160e296862f0b054ba630892e8a3ab478c00591d4a5fb490c284415582aa450297dc1e518b5239e43088e6a5db18441fd92e9820606ea967c235205d4b2e14483568e471c8c44482cea55f0be41738cdaa53b040c9eb529780260094098529188661122944c6c10e4949ae1ef8448a4cb0854742525f812206e292dc5f122e3028403f48c19d7645c4460843121ad496620484d0a4ab1e2c8c648c1918244da8d9c409228946be36987c291830efc4604fc38a4a1d8a71bc5370f3a1e1471b4e4fa6fe14ec33d48c1889a45c4219842f060a46a44608213044e4f1c9db82250d7a017c7e191a5018646ba460d171085e10cc18291a91c9e46cc8d482db09ee230467b8db3042a40cc28d8d909c9f0c148b884331c9e46ce8d291af2077030c7074e4f860a45c4219842f05b602ec4608cf71b660854742903b0e5640e41459198918302ec8d787d5042a393c74291b3074e04ec5f388c1023a0662926c52d0b05492e2f58dc0a48f158c70c81dea48317242cf523d863a0e3a919c517098d48c631e922c854f0a9c149522d83c6) (ReplayFast.packedGroup 6 0x1652a1fc7a50b821efa146c83510721fa4428830f051a0acaa1ec76f0f1d50ee1ce8e02a8731cc482254378d361bfa913c401244e4d72a1ac01f00320352a19c40d268150c61d08374a65b108c9965165a2ca31c2417c423062220ba967c40102024b3c638542f8e160adaa16c03d025d4e3e200935d22ca4e3a19ec311067950ae38f875ea4d317949345429803a003c058542787420cea74ac62d1d29509637187790f99508e3b384f70ebd508640c935ca83f1724a0ec7a50f85506e8cb87c2a8330ee42235227820e489aa0bc65f0e49505609f8190a8274ed443851f1858a23848f85411820e3dda0dbd165036d503e35d867aa5370f5c1c9416b817605aa931c333065a4a6c13b5225807a498c912432b87fe0caaa06c42510c644d41b881d5042602ec167436586ca20aaa03c39d1aa550062e787c4a63b1c2c98e432b904e20b44378845079e0cac13b433986e61f4c109870b06714ff610f82cea7f70e2416753f184b6454c9efc29527ab00fc9e8c695041d4f26192919f8f06467a750cea11bae20ac42e882d108a209c89a808f081202f415d81fb25fa09dc37487cb079a0f3c6d983410c6203e408381d91b4e04ec9e2c5cf033d0aee69387d51a510ade15d83cd056d0e563d2815f07294ec637184e2a753057c31c920ea71f041c9e253818d221e3a7e1c71f1f854dde3e5833ca6e31e1c3e2535d8802184408381ba9bb710946ed533b9a0a1f6469453038d721e9a97ec08f271e375a95ac04725694b3e415885d06754aee0a4862f06ea4dc40ec527986064732926c6570102138a91dd23b19fa0ea4697523b873e0e8c6825227a2ca0cfa8fbc7870cf51c3e30b84090e1e195a8dec299052a462e01f92c6a29b007c00880b0a0a34b3c8285145807e00f41ab513797ce3d246d94f5ba0963d6c0595127801604c286cc35b00860d62825c015001602ca7e6c021002602ba460c631085a076232ac42d0ca902f605e81e511813eae30f84e70bee15c2777c4131829230646091369d57238428148c1817a230421a840b0762112260ac11d05724eba460ceef1f5630547778fcd118246f41cd842521b20fe443d91351b2a3d2479148c191823aaa7e6c3c118293bbe1df8c159dde30548934fab9aa61f646974eef817a102c93c4edb874e3fca75dd2fd05b1305660a8fab1d7635dc62d86311a5e10949538ebb1ac6230464e811d1dde066409d81d9106a210448a88f71db61c527d5c0bd1f2b10c49dc4c1591823eac75d8c9d1a5e316c6bb8c15084a3e527d5d3b9017a230420c84311d7632746978c5b1aee30547cac6311bae209c89a81d9027605247af8d6e9ee31c7c91d4f1384c2028c2554f0d80d2468a707ce0f1b3d3c1e23084c89ddf0be41788c9c9dcf050409e8c769c1f188c07c81ce840f1ba47074127824e081c1ae4ab58da64cea531ca630fb22ad276bc1f503e60b42717ce911c5d3b3e25692bc9d474dc41b84e9d8d361c0274ac7970fa5399618e87890f0a37520b3c7c9244d05860b38161004d38be16993f1043e009a706c2f105f63302391c72305a9299e30f8e0c817b299c89383bf0179387e7b880d701be3eaa533c3c101791db641b8365904a064218bc78b0c421db215cc11526060d5a0ffc7791ddd04561ab869f06b502f618b914d057207fc3ec831714c6299c05e8cdb11820d942098ddf06b204547328ab29bbf18f47834cdb8826049c1ae803f038d045631e8a6314ce104c69c835906b62f0402181151d2e44ec21b83a71a5d07fe66d82b911820c5c1b280bd08261de475582552342387c55a8ab903fe377a70fccdb017a230418b836505723aac3bc825501821f642098a6714c6358c0ffc62310fe07fc8944319894e14942828717063107fe08a81fe9c1f101c13e8dc7a3ee1f3215cc317237a4684460831719b607f405e8eab0186104c70782b90102024c0e686231b8d383e702914c857309541b288351072210440b885101d20ae4285870b1d461b8c203827c9be70f4c7024cdb862e3c5a1b2ce1f06ca336a6efc0c11b41371e6b187d91b4136565e087d917d1075e89a81d698d70d641f981f904a609e2512c62f0b5649323b6c12b2171175630986e70f990c5e22688c1062e0c221e9c83b07a50c5e18b85d5017a104c94883c700d22dea2eac0bd08264a4418b83c70baa1db43718e9500d206a405e8413173e2fa4203825503fa381441a88411b8d1db605e841325220c5c1e385d511824d74034876c91ef024c378827a8edb02f42098b9f17d22dec203825503fa38140d4883510821fa46e5830f17aa0d6431181f9276213622eac8c1017a0c5c8c583c79a720f7c9dc4317944a1b8c05e88f70ef2104c9488e9d05c2095418b8407018231ac31185d51236211413e80810a4a37cc1e391ac8bab1de43e6860f0f1631ca18bc0bd08264a443bc88f7144a1b8c74e88c11c1e38bc2ea80811be6024c061825505c207f434b8ddf063a10bc223874d0eb20c5c41c883710a21fd41598213072248f43c8876d02761e943d18d950c461bd40e7828f23d136566d08d951b3218c47aa4317818638146f881d51b4236bc09d84a7062e36ea6efc0c304aa0b840fe8ddf106a20e4203891510a21f34159860f1dcd1756061825505c207f4203827d107e211489a891b03b617543e64e2f83fa1de45f48b7b080e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f2c85954a98f9643daa53c68f0d2a1ebc3d694a5a162091c87a5127802e449a9f1c40b27c61122886d10d0f964422a51d3e32771527e30c949ea94322ec32152158c364854324549f8ad217bc326432b88660caaa4ec61d039d526e30c85bf227152668d99497a4520762a4acc7124521bda9a8c31d07664d42a49c4010375524602d9196a7eb10b40ee4dbb9b76140a870d0e10936124486d48898412082c005865f1111497e30a925e878f0ef41e3470583561c126e9c4251ba5492e20792909d33044c74c481188262042453c619114d3bce20093f48e431c8477943db87da000c37183db053103f622880fc90af108c42b4df783560d3c9258df6999b109c666548f8b1a51d22c7c6390b1d523633286730e0d522e20281bc9dff0f0477f52c182224b0285dc233217518a6314862b0c4e31ea871d0dd0916438aa44c5610e21521e56d91a7163d52162af835aa90718a43158af4a903107c37b51e980be47a2a3fc0f903313a4e0618e92a8fb49645ff547b81ba387aa3cc5f30bfa1412a3bc6390b354f062f793c0a8eb01842425473802a002c0574f6f8d8e19ea757ceaf01ba038c7b75471972216e4655546f808211ca6ddcdbb0909439e1c68598a19f092c11990cea1c3438424590e6a4230e64727d2111245080e3c4820286bf0d7c238420384061a8a12fc67b04be393aa36c65f090951ae2fb85e90ad951a63788fb6a8bf0b8465053e387be0f541ac519ba6de4f8c8cd401d803a003c059545d83e2517a8dad1b51bee3ba41208ea89dab517476a54678be617f427f51cd8816473208cc5350231519682282412059518e24d9100a8c32544286894ca8bb09341278f08a2335174883848b2231517e0fa8294a8bb124424d90fca8b71a6c3835459967a143459954578dc6000a960c5392581513697c9440a88f462423787e70d3a0d72820c6910d2a0d62476cc171ace0244594435f808e0d7a177c40505de23b2705d0411c15510631184dea81b08b42cc4bed81222fb218fc473002219ea0ebc1d711a5046618f8118a5830c7c9604355a3120d52860c34f28194146828901e86ab15ac1aa8568a137003400580d48b1f163c27f46998d3211ba848c83303b12fbe049808f17dd37de1a58df6a117424484d824b2115426e1289090a11709048455091a122091c11990c0a123426c11e9090a83304840888e9686bf1044020804506bd410607380e31f1d382e7059040a47b016402d923ca81b46241a8856e9e771bf42928f3aa6b3108c9ac53c18bee14226fdc0151bf54ed69ae9383a452376a8fbc78323ed427e84f87cf21454dde210841f18fd4cfe21486f6856b0b7415a5325908209e297ec13916990ad612a82b4a577284c9cf91fb09c549961dc844ca4c71f545a751eb827246a65a787d5169944de188944a9f9347ec98b81c69ea34e0c19d4e3d823e073a71cce3d1c713d2e2128f509b6b18846da4ee78c420732147d435051e19ea172c77505c938f67738e3c9e1b199437f4eb3814e046c0e34eaf9f16035c7e44775803a005c06a428f851e008406a43278eea0c9a72dc425257538ce20086112649383e34b878e8393188c08d81c89b6718f47a54c378f164d422eac15d03410cae31d8e5a85730ef408e93af27720f7c15c42df834e0cac93181be827304e48d041fd827a503209cc1fd186e103c09c8eaf18fe36cc17d80bd1a52100c7868a71225e4ccc9868da91b4233dc6a9944d0efe1b9c16f8311073e17540408919038e2174a2341fd986e383c09c80bd1a5236cc66181fb07fe30dc2078eaf18fe0bec67b830904aa07f475980c317ce20fc7198d529e4704ec8f54c37827230dc7578c7f1b6602f46948ea119863c341e1840d017a34a4999930d19ee354c061839f24c93a8617d81fb1d413abe8d0813908663abc206844907863c8a757d1a11d5e3eae94081e506113abe05e81391a52330c0fd8db305f630dc750c6e925f904e605e81390575207e3108415014e207a74ac43326c1272e21992a8827304e43ea89ca9d0b1c2c72bc4271d2938162158e049397272c6ba4e0f88624ef47864e0d873e39ea67ac63b2419272e4e58e0f0899272e4e5840d05fe33d49a091a9073e08547068e0f87863c32706c4491d0a10cc72b4da7a6024e7c8fd8211262e3eaa4e5c139139531f69e08448939702f415d87d5139530d63d2817097cf10bca0c49cb939635d49cd8d5106222f9c9cd8d51073e0c4466083ff03f6103c7068c7d106a210442d8c3511ee0cec0408e0e98fb10c49c683c3226e4cfa61ac3ff1082216c9bb827a97cf0c24940944093971f5470680bd186a349c6ba8cc1080207ec4e58eaf23524bf44158311073e1f2c9da49cb877202f46938cc103f630d404784011c1a3abc97e882d10561f2c422885d04ee272c1e783ad06822f9c07c81071b4e173c0ce81571d4231f20e4c0a9039101962418064a2c34584a2454558f3a14dc2cc54538f3a1e849bf51bb8c424af20aace9702aa009a361c6c32375514608293d6a89f149426f4f51906e219c7a8544d884a10b46a9544b84aa0ffc3f45281881e4a026f3c6fd1bcd3d4618883a11ea1512620187cc87a70c441e9544781f20cfaa22c3a1067d510e006801d0269510605e8cc119ea395c6938c7d07fe09540fe865503520f4a197c8410fd20cbc13c45958622) (ReplayFast.packedGroup 6 0x1b4c34a80050f921f1c1ee83e503e219ec3cd894d150a4f54034898d0782111c3ec8a588fc71a543678e7c8f371a543e483ef0f8e0f740f8867b1906004c14c820c8303338c3ea8ce0805712342458f1c800b00ac3cd92b525f200140c092491cd6123c738479b800a1e06735848b1ccd1b3e35b93048d9b1b2c2fe85eb1d3a386c27346cb8bfa17ac27081a509bd06061ee85eb07d617e43c58a010ad900ae73a8005092239aa003c02b23110016a5f94bd03e2060479286a1256a46247b78ec10d8600a40158f5d000a1a140038f628d8752f40f886a109ab3dbc1a7cec104723ba2015c5fd0bd600a487584e4800b0604a5e94bf1e4a07c43508f6f1d824be48c492b5000a001c0158f62800f0d44003402b8bf21de4283834f000f08f47844005830252f4a5f8f250d4213546ee802b29621afc7b080c51eba1b6c50981f11ede3b040f585f308b617ac3e485fd07e21b0c7b392f90a7a462425886a5256a0ca413392210abe38a47b1876b0f0223ec48180050fc61fcc0358006800b23ec47e87e31016001404e4181a97e127c25086cd0d9e093c36582510482060478e8f211db23bf47588e9d0f621edc23f924311c23ca479a8f31053e0b141b185750ed63cb43cd86db11ea241a0c0c45b0f9217f41f885f30bd607c40238a130d424ad4a58918925f2099c7b786c306521afc258853d296a3ab47688ec9142a48e476688ef0ed60602379c6db0e521bcaa60cf291d3a3b62a5fc49b1cea52f60f88695281d124e01884929edf1f243e3845b1edd52ee01a8142a90b4be42b09484a5d7010c9755309808e0fbc1ee93091bc60a62a07c7c90f8e116ca0754b9807e0a248ef4e9d8eb23a72a5bc4bf08cd52d675c8eb1018a3b1274ec7c905163a7278cc49109363c6279cd4b51e72122c79054b58932123c78c52218d424882a59c7a10b3152c63e487c703e21164350867aa95f3cf42458f248d031a0c3408f30a95b191c2c354ab877e49e2a54c6e90de22ceaa53c40f038d52961a791faa93f092c120901aa7f70f9c9fd53e382060d9497452fd8c3647fa8e3c40d060a112a295c52b23171ae436b51238c6e10cc0f1510d827a469c1d0876c9203129c48050f7807e0a24106865f1c9143d61a8918aa1d70a245095007830a15e42dd4e1b8512386a35ac6b5238d1a3e29586930d1e1a543d787a90f5a43ac8038499294943ae3d487af0d1e1a4c3d690f50a5612648754d6ba03e08cc817452b9ad614ac859c7df214f1f546b04d6b8a561b546b590a6a0af1f646d84d6b8f521ebc34a86930d1e43dc6b59007a0ae091c8544dab8c364cd26b5c52b0f5a1b546b58dab08c635946bc87d7221936ae29e87e10fb246843b490069aeb1f646aa4d6b8d2a1b542958d751ad642cc77f8daaa1671a5436a852b1aea43dc6b583af216535ae6b58eff00de2f0a87bc7ad0f521ebc347869321ea43ac24c86d50a56429a6d5c7d91b5542ce3ec8bea9aeb1b546ba852b1a0e1f646954d758daa14ac6ba90a79abe1f646c94d758f5a1ea436a86930a56429c8598d790fae527c6ba50b38f5a1ea43d78693075242cc87b50ef8fb2368a859c3a90f5a1ea43d7868f0d2643d43e5849921d9429e85387ad0f521ebc34a86d50d1e14ac8778d6b0efe4bf41cf8d310f4a35c42d490b322454bf687a85b3221b1da46ba50efa14e1eb436a852b0fc21da48d050eba21a43ba853c7ad0f521ebc36a868f0d2614ac8538d6b075243dc875910d8f9643b287ad4a921e943ae36a90eaa1ef43dc24c90eea14f429c2318d6521d71f6480350a78efe443487785a907520e7c6b887a51a61401e6d184631b55344e24590a68a571eb43d487af0d2a1b5434990070a56344c87550aba7b64bf2689d0b31a264f8c9ed90aaa7c716cc855c76925f9344e85990570932344a82bc7cb2156091c8774d139afe1bc4654840d27c64d046898d3d0efe0e7c82b50eb8a56401c34986d50d2a1ebc3d487ad21d549fe3788da2a1d742cc93f949f25fa43ac9edc7d71b2543ae86181a124a6126424790eb048e4292861d0c300de01a4598527f9b0e01b45a14ee7881e3b9a8f8c5f70bd215a284ed291089a1034184452b8f5e1a54347844d0a560bfc206909326824f1a295c52b0f521ebc34a93e29fdb1f5c6d5452b8f5a1ebc34a86d50d1e1a4c803844d24fe14ac226830908624e3484e81331fda0eb4861cad900da2f327f6d0ed1fda07bc87a452b8d261ea43d6949f0f5a1a4c3d4856f0daa0c2434786950cce19943d792fd0a56187c9ed8569007a17bc29a85311d2247c4849452b8a56529c0fd90c2a94f32a40368afea9471f5c695527f8daa401c931cb1300da344a861d27f216142760d0838d21274274123823d2125427684e82332185401e80387ad0ed2528c3ee9262a9471eb480387690daa43e63ee8138a16f187c2b450078d261a3c36a86950f5e1ea43d69007216e43e437387d51b0143e6373806f00da2b4285bc6e90dce42dc3ee8139167142dea4f94a326aa4d2c2f385e50bd217ac85b82ff0faa32ca85bd355061210340d181a126c203b41f081370535401ea5386930d1e1a543d787a9200e42a484e90b70fba1264018818f0b79401e1238233005e43b487c90c309321f741c685bd030a401a2dec5430b79529685994a4a94f1ea434a87af0f5a529c859d4a9048e)) (q (ReplayFast.packedGroup 6 0x152c1a6847e8a97036c8b781950cfe00141208eb11d9a00d43978dc51c2e0a24a5240db8f8e1a7c97980da8a83065433f854a89ab1f2c7a1423f80a639aa0cac053032a3cfc11f8f3d1d3a121e1278edc847f3a7476e875504721ddc75a419583e252f40ca8f5d0d363a7426a41ef84723b020cac8ef07de0f942b2917908fd036e3db86b280ab1f24a2d405383de065402a86cb08f200143e485fd0f8e17cc0f887e300a61a5435b867b01b6121c392850111f20b242a0823f1dd9150625c873d1521121e24384b914e9121e3a88eed0f6223e411fc2391d89036e3e4940a80a7065402984b90976036c7ae81a51bb9036e11f87e3032a014c25c84bb01b61c9c02a86cb000a1e647ae8de1112652e434f8e090a821a0206dc0550d9611e42fe85f3097a3d746f080db0fe5014e3f1819500aa1b2c0028053097a1cb47ae84871dd21d046bf4487897a3d74343800514023b043d894b9090e3772396c05300aa1b2c0028d7f0fc6014c11f8a0100aa1b2c25e873b0d9b0904762423f80aa1d2c3f140538fc601543658053047e06943cc8ddd0e5a1b346db47f380aa1d2e23c85fd0be61404366c8f90acb09041278ea8847f014c3f180550d9611e42fe85f30ece1594366872d047e52e41208dc4847f0fbc1f28df51b6e08fc1448dfd23f637dc05a472d88f217f42f9874a8d9b11e42fe85f31bba036e01f828923be1402029c7270fc6065402a8479000a17f42f980530aca036c7ae8ec10d0e121e441803481b7065400280da80a7065439380530fc6015436580050f32036c77482391c0e23e476040db8d561a0c42a405380a6036c24344bd8f9250da0cac0550d9611e43e486cd1e4a1a5425e81951e5112f63668f2500aa3c7423c87c90bfa17cc25e87270e5a1d047968ed90d6e1c941648500897b12f43f1c47900aa519a25ec7e30dc61b34792869500aa3c7436587c907de1f1c1ee81f10d6e19ec009820d0fe6374414c84bd0ea22a423f9c6cd1e4a1a5447c8eb1112608e476c47e380aa1ec623c85fd23c91b3602a8f1d0d96001435586cd1c021a0444a88e9049e3b643cc927d1e511e663e4869b05161c1a366c05508f2090475888f928cd1a0602992568acb23e428044658d6e519a1ccd1c128cd07be02a8e6c806b00d4a5b41958dfe1d24a3341818a5a4b249eb405580aa16940c080050f8e0654792805107321a7c97993ad1c521e3c0f7818b0a8a0d440cf87eb1e123d9c11e838d1d810e660c081951e4a01540028f630a862a6c4408887237246148e490071ece392c1c68ec104723ba474e8906832b1aac02a800508ca09041278eb11db2065474e8f2d1e520e6447191b92392159479a838d1c7d119612886ab030201542d287c70d02119434f92f30d670d449d6878e88cb01542d286ab000a17ac2fc85690d663a741278ef50a8611943ea8d888d671acc366824f1de91b363e5824f1dd91ace02a86ab0d661e647b546b38d661f2c3f946b380aa065435580050d6648447b646b38d561ce423246819daa3a7412088fb1d5a1a0478884650e4e1ca45008f0e8d03169400285fd0bd61a7c9798893275a38742738dcd0a8a12fc6bd405591ea01542b8c2511cc106563a98a0080ab015474187b10329150634086ab2425065602a81811e9a3d6435587ab1eae3c847a68683000a0654712872f22de239436887390e863d3c74e8ee4832b240c34d87cb1e9d01562a087e30d9a399c35980550d0615c447191b9032915c6393854b800a1b420cac6b3124501560c0872700aa06543db80050bd617e47b1854b11fa15c4481869b120f1f2c7ae48fd978e01a4596454b8a7a152c9758e2880ab39d400286b30d061b4447191b900aa38c2366c7e30e4e1acc0c080051e9a3c8434186cd1c8e484c02a46cd9e421f8c0c08f4d0a8200c43418005049e1b3477284671d3a1d4c8b78f4f1ea623941cc46cd8bfa17cc2f585f90482093c75e8ee50ac63a7432f8f4f11261b322a0c8f511fa1f8c39386b303020014341890704a21b4447288e322de46e447980551c763b5401882411d3a1d4c0a18ead1e163c3c25f85411b9a0a7c87b490784a21f3c78787531da923f60c08f2504a23bf23f1c8f511fa1acc00287c9120e3cb43418a151ed2069434d8e9d0dfe379477884b1006a1d0c3f14a158d061acc00287391c9e1b42483c6b3000a13dc641888f112a45bc4748a15120e1d0c368867f1655241e27b86b30482241a50ac0050f92069434d8e9d0dfe285425887431b9252ec76c4c83800a014492b4b2b9c123ca402986832515285600287c9034a1a6c37f91832155241e00287c9120e285476c8df900a6495c447889522de23a436887391dda069434d86ff1b9212c4a5d4a15800a3a745008df51d8a014c39c928a94031f241629288920f1a0c33f94c09207010c96e48fd91ea00143e787311b2523ee1288f0a91eb060473a48ef9d3a39e23f9c2411d991f8e94184668f332a6c44091b912451b3625f8798830300143f181811d3a1d6c366852b0fe62cc459586e71cf11fce1f283dd00d20e1c9b087f31017364c3ef8d608fe71fcc3ec8d5e8fe71cac3cdc7cf21090e1e86187d5179d0bee5998069179d060634a86cf000a0fbc1f2879b0a561ddc16881810fe6364c59982fb00d247bc7548bcf07760e1a3f9c70d16620b9c3e78ef88f37) (ReplayFast.packedGroup 6 0x1b8c497894d12b605c409f8003229e00ac72144f5854a147427a857b0f32144428d8a9089eb25344b489510a1e1e62270c00505290a963f184f509ca148c323866d0cca116c22c857b054a453c36b84e0854b19b4332845b08b219dc95882a48fe7116c22c92fe89c33c64a5740ad88ba116431180ad09c11fae22d845d0c7a034c28047e3848a13923dbc70128811ec6339866508b23f3438084e28e8b182c3a2479988b611643cc849127b11e6622d845921f6126c88a477788ba11643a7874928811dae94c86428ec308cc810475585e20b9c501474b820a44323a2c64311763bca3a0c8330c851cf621494948e770e9c0fd8311259d1cde3c585cf1bb11cce9ae8551a6ca1542396c4631fbd1ca63bf8fe68de721f41fc46df88c63fba029c0531fc11b3641688450d9707ec13b40db888e0f7c06d46c388161b0a363ca7d00da258a361c31d07620d6a359c31d07621aa6217838e8d4b10cc9d1468194fa19fe3eb8a848cfb46646b544d58a165102122d37b069a1da453a86350a960d344e0894d14fe004c01084b1012202c426a82448af715ec53f46778036004c8e980748b130bfc8b3457b8faa2a122bcc78f0f8909163738f92845f091411790d08aef10cc97b4571877a47322b2c6370a97187432645478bca44a21a6c66d0cca116c22c834d0a821b5c3ad854b0a8e090c2b24547869a116422d85410cca19b436b875b0a96151c79b8f390036004c95b8571091608e4866457188b208e486445658a8e116c22c8d132159152e2a3845b08b2437c24590e48a8f116422d85410cda199436b8499091e116422d85411e6e0d3479c801b00261d6c86d82390486431495c90a48a83446424784a1093243fa249c7d70fc229ba1a6c34d09251396339866d0cca19dc2728aaf0faa2ae228ec6650cda1b5a272c7dd0fae2afa26ac6731e1912f682e848b20cd124e22d84590926123424a90fc8927116c22c91010916444a243c61b27dd080631a820088fb18d4300434d89320d32232c39924b10fae20594aa87330244994438581f246ca1c0c82b1162153a1bec40b08950d3e6df914e869b116c22c849d091e43ea17ec38106f90bee36e86df05a908fe8118243208508ee207938883df18dc3264195881e208201ac687006903160628ff50af641b2062c5790aee3ffa029c0531fbe150c7f340538a8e151483140298b9e15ba003c6dd282e1bfa002c0071cda014c95a80050d42011c92a400580a600a400286a1120617ac2fc856d0b11001602992f900521f1402980c50a7a00a4a5886a5000a52f435b86b90d7a06547808f0b1e0a3c3c78a8ead08a61b6c8e481eb111e3c44342876b11b9065635e86b90a9608f40288ebd1da2063c3f5402980a64ad41ee83eb290a00a40038e6c8053014c01487c908b21f1c35091c1256a0d440238de3032a3da43e58f6c832b014c8c484b1008e378c0ca94b100521b143528a1304ce00140f790850e7219fc37988e70da107be002805325f21f3c2e782fa832b014ca5880290d7a39d2014c00700a652c45098029261206541a78f46832b001c0298a1300524c2475c823b1dc100a602987b91cea00a43668053256a0d440ca87b9048239d206dc78b06b5001e06d805303de001c11f94bd0d8600a47ae423f80a652c479f8f3d00521af476e82391d69001e02981ef01b6001c79f8029090d001e2858053000e014c95a81f10d423dbc364834c83df124c23c850b0f92014c22c87c70d420e6417e83850e8a1cdc11f805303de52c21c2c2fd00a652c495a8385069a3ba21c2c6b70e663bc217ec053000a119417e8ea900ae224445584bd0a390bf602994b1070a0bf40f7c6b703dd0bf6232805100a652c4352800504723b2423e889111560bf425ec4b12311119606d80e701ca3bb40d28dc8870b1b24029834d25690d3ea5e8464847f3bc411c8ec881b7036c371850b00a652c41c284930d8608fc1a7449380a6142c003423f8d6e08fa1c2c0db0dc6142c364834f80a61a842fe85eb0bf2462497c800709ca3b5487a89030a0d0d361f783f107ca3b5412791b4847f142ca3340db8dc6142c02994b1256a1a8400283ef0bfa0fc41ee83e507d607c48c492f9000e52242af835b01b652f47b786bf0ec208fc8da40db8a16036ca33423f81ce1d0459840db80a652c436086b700ab12f473a405380a6142c11f80db08fe018c1a681f1047e036c7b7867d00aa52f40298005069e3c9477480310972119c073874124150d3e0f8823f01b63dbc33e924300aa52f402980050e76399c249916f11ca093c76a83851df21aa436840db847e52f406d834f097b090472c40db80aa08fca5e8053000a036c79280310d0e12e42338885115612f439e851c897b08fca5e80530a161b2c06f80e51c0e52e46ee40db80aa09041288ead01b6065202ac23f297a014c28586cb0bfa01543cc8f5d04823b1423f86c700c624241618dba80ab015411f94bd03e23ba477682410d363dbc7544055847e52f422d80530a161b2c3e381f1049e08e47ae8ec1097a0154363937e869b24241619478832b1f2c7664053869a39b40ca80530a823cf42b280db09a915960298f010a9626c41268edc8a973c0435e823d1d691506a5e8e75069b0d3473680531cd613c473e434d9cda093c2b8823f0d4e065439486db0a82239447188f31cba))) (q (q (ReplayFast.packedGroup 6 0x8749f041d384b60b3c8a981d3052523f612d80a101964eca47dc56d1d3e15a247ac64d0b4a184c07c8a4d0fb234c49919333266a35246698d4d08c614b42a788ad226a381462a84330c6e243400981e291df107c3b6c76d03b11546319854a837715440dd47338c22041c39948eb827e289204ec273013923a603c803d0025239e89d83d50399238e33483b5063a19ac32f871891bb41cc06f8fce912b14b43138580912318cc936488fa646172c48548858c56424432148838d820b1417e82268027004c89e419580260652195c01306550c7e009831e84bf004c12f485580265062419c0131cbd208600991f682c3004c0b0415580260552406c0131d6d1fce00994528fd7004c71747e38026399218cc01306311ede0098dc28f63004c7ea479980263bda3c0c0131bbd1dde0098e908eab004c74b40c78026031a3a9c0131c411d3e0098e448e93004c781474780262082396c01310191c96009937e8e33004c6ea46c780261c62346c0131b9d1a0600993f28cff004c8ba467b80264fe233bc01322ed19ce00991ce8cdb004c33d40278026009a332c4a7231119161da918e8bf3010c95c457b8932123c82d4501a5260e4c11244e5923a44b48d943359e0a0cd47ab44e189c223ac64544e18de21ba468d44938be617e48b6859d11c1080600283ef07ba0a4c26d820081eb001472a40f181e203d41ea91288373040c0dc43db802610d412d831d22923a2c0d883db228a009c91e93fc8913102404c9390890f0f9c1ec835688bb1ae422cc68f0dad11160fd827a83a7004c34d8e1280eb004c0e9807486c3003c1b0434d997216d45c84245a8ca093c11c9036816f0ecc9624013816e004a107c8b1113d004e363849300260912012c42f08b100861d8918e803710cc8e3401380420c1400d866d081a2f9c012917f016e1b1c3328013089a0efc107867f069a46da012c021081a2f9c012866d0862096c7114021816e1b1c222802100d2121a22dc40525d111661d892d6869f0efc09a434d8f720d32166c42d0ded008601083c3048a4d543ad8665002608348fe429198fa1132056c1a9085a37ca010c021015a0a42010c2cd0522009422d801308b2008405792a0859b0b3405b86c70522117422c840f28820d3c222c7d712dd0d3e05b86c70a320d3422d84590f321d5c3dc90e324f21d52166c0b70d010a962078444852302dc36382cd08b61164148948d222e44142458a751412004c01080b323da2532148c0b70d8e0a44036867e85232544378893c848b02dc272420187de138205bc025048a116c22e80b70c8e4a7a05bc2010a4e02da100c245016e19142bd845b08b21e043f9914e816f0094100402ba042090c85d4025804a1b1c05b861d005505c621b81e2816f009436380b70c3600ae8ff802a816f00943638171052202dc12285d112a201a44c842918056009436382450c8e19143a98677229e0f941ee844a816f00ac0b8866d003602dc1829333238e10bc8bf82a5069e1d9c14891b6869f05c401286c700560d3c12242a58056471c18283e1089a10343328013054902de280802b02e219cc332801b0026116401080b70e0e1d1c3a88909041a122404887250d1a12e439647258026199410686730e0e008405b84590e4a3eda244c0130cca08343398707004202dc22c8489127a1bc43924747805600943638245069e1d9a280c02b004a1b1c0b882450a4e27041a789350a221e621a7c7510f7211320b8c0250d8e004c010817114ba26f4058894901220d3c2888a5882e300943638501048a11642e592970fb22a5c4ec8aa5150a05c44d2472d9f623e8c11a8f9c8e4b1c943968235215212ec7cf472da22212ec7dd4725a19612ec7d3468d80261994106902108b21a3413a8a0f097e431c11a91028d1b3e9411a8fb48a03009436385d104890b5e296810305ae21da1a7c2451f1e191c3228dbd069d122649a8021002602c44a886730cca24f4383809928d100963eb8024859b518428a851914e90a9614983bf041d009601582a5152e0b34009802112de1454346874d0e92124c01281b3012202c43924025887a116c012801b08b22764280840f25022f9c9aa8a5302de269409e90112016122480b472580560a94166868d0e922a5c4b7851508b611647d98faf1f6a12262448a848d1b124c01582a5059a2a5c4b78515002600843468305143e02cc04994688d1b25bc9aa89a500d619fa28ec3bd0899140653789d9250227fa27ac2f103f63e62166c02b0cfe1d4c3a7845b08b21c7c87087d712de0b9c51542a580561494015867f069a169416682a508b21f5c30489d909ea172455686270c861e6446a87491032493227ac67f00de121a166c02b09260a9422e84590eee51043a693550599121e3eb89a4859b1e644c6806912990a963eb896f0a322a120b8c1030e5900ae01584f5054a02b6339866508ba11643db87b0805719b43398725054a1fac01589f9157e13d422c80ad13a605c405d865509ca20d48c182c9903239320b8c45b08ba140431a84e4805713d433686730e4a0a9422d845d0056139431a861b090e140437182cd0592000c8a781710e8e001422d84591dba3a3476c868d1d5105c60028eb928123b82015c7e30ce619b439282a509ea25bc01587db0d8d00ae3f5893908b6009400d84590c6a186c24385d10b8a) (ReplayFast.packedGroup 6 0x171c9bd89c28a93023c0488a0c89ef14b439944cf8102168a139c7d904e6133c1d789a0899f09cc1cd89d507f607cc0fb85d10fb22aa44b584cf268a277c4fd862f0ed22a4c2688827226a37c40ec8f23144d133e1d18a4e84e709c40f8843d0d523bfc1e085d1209e1f645548aa10b522a02138c7d9134201a44b5426f84de3e4c1398f8704e23e2a1b7c13b0b010cce3eb8a20854f18ac7494275a15e423a09ac1f3026a090c119902c826b07c40f9901b04724072097d45707e5035630d854880a70a9c3548a150cce00440118679026a103c09780530b961e3c2bd80d500d61ca206ac011003e02bc011812f12fa24b44b889a52822264a029c023142a00443548135081e04bc15386750cce19e406a863712724c8c326861b0ca61c1c029897d12e2264c083875880a7014c51c89c702021d6206ac6a9142a03541dc827481ab0a9c008801f0d5204d420780af00462854097801903e205bc06a844302fe25f449689a51f0e3ddc1998f8c81ab008c00c8a1502de1aa432882a70022007c09a840f015e0f5433781f506de236475780d509ee388a1b7c6a9089a07cc0f88633266a179c49b859c826b1aa450a81f3002207d400c802303ee07c49a08135099e04bc1b785e70bca17ac2f683f3086605bc2fa859d111e110449bc7af236d223e0bf89788beb1aa40fa836f0bda07dc2f583f3086610c4a1a86790cce179449c82a70022007c26780af026a4d0433788d90f4e1efc2208eae86df4d2c09ac36f142a004401185cb126e04d49b6436f8d524d041538a1500220064011937b0b96171409a857b02ea02cc891931311b201ac1b7897c854f133c354840d268219bc0fa867903ee07c415389370ca2223c30d93350c9a1e9c2f985f507e6254ca2e84d70525254e337866708821b5c3e1488f8cea199c0fa81f1229a1bfc14d436fa68207cc0f8897113020dbc188839b271e264c50286190f6a223a49bc023142a1aa49a080190b9617142bd81752246236403589a10faa267246cca15128224b44ab8936854f103400881f503e2007c18282a728b91aa646c86a912891d667f28fe70efe1d643788a108e532504498895302021ca2354c8d90d5125d6378814a91b3283c50a937b0b9615ec03589748af7004401181350cce19e43c78989146629dc0828728897b15ec25e44cf8c6a187499a81ab142a004401186792646193c09a88d908be44a41ee8415099e1802029c9b300a525d64ba8a15942a07cc50fc1f1140928569be866f0cce1b5a507c66f0cce07cc0f886d7140928262e88768940b527c81b82332049280e31a932292cb25943ea896a8d531f644b5427583e6006401181f7085e09d4354497992f22602500c7971cb5255e4ab89310c2e5254216896a8d5307cc0fb86a893f31e5c4c849df883e10844fd49d986224e3a4e1c7d90fbe2aea324c6190b9619224d9c103020a26ca4dec62f027e23ba4d5c9ab0126270a4dcc39f0752290a4bcc979026227e4098897912fa276401189bd03ea00640fb8e6107e610cc0b78a0313bd25e64ec836f12f228044dc84490032008c219816f134e280e09e8ff2940325e44eac7d913a925ee10a900092f30dbc0808023002204c409789d91fb925d64c287d913410dbe4d0836f0fb226121b7c97108020c444ec8023003225e420c8433086205bc4d089750c6225ec0f9892d286a02b474980c310763f4c7e0892b055a0dbc3e94979826226f48aa89a1004600440978e1d12e2007c3ea8447133a0c140578979125a023c6e649d9873e04c41d3897c937b07cc0f88e408263004401181f703e20d641ab878b026102ce008801f015e4a8c0594979940a25e408089aa8e031c044ec89bc8e031c044dec1f303e246644de49c183e607c47c38f8904623e32380c70103e607c44e08f8713a708cc7c449c187720bc44e9830d138207c40f9901b048240943ab87b5204e1f2c81449c18022007c05783b91382104c0fd89f9945e1f6451f49c18022007c05783b9035619bc33381f30cf207dc0f882f113a60c1c21a87531caa08cc72c4275986a0e42137c273204e09bc823427384ea09cc80e4759946e1dfc5434701938227e417889d313f219d433381f303e21d6480f905104ea414c3ab87008eb307cc0f88a01076e0c340728a030eb61d64a4f907f04ea4092501c1f303e21d863b09032940301b4034898893ff110c8aa49f983e607c46b589d9877601a44bc49d383e640b40f88233203927060f881f3233126f60f981f11ad526964b8808f12f126461889430931b387ca3d80e701c63dca4b7c09301222ffa4b4d4a915f21b9c57f472392b61c8a4b1c0bd165d256e00a800b016125461b291b2929b1cdc8c48efe92930494a4d493d863a0ecc1ad4939a6461e3a49ac60f10e506e630a81030372118c416882b114222c426185dd0a9d24be21c890c91eb23d46ba8d30920f142c48248f5963a23d49de8069177123d658e8d550fae354430e88f51a86152631a854891eb35543eb8d510c3a103c497930f007a10c46698907192e028431a88f51a79241e37889069217103c30e930f121644a2497d1290c3a1f5c6a849238c7a1d1e89d922d0e8d247629c81630b39241e203861d05c209545269313081e44a4040827d107e242c4838c549217448c47486b0920f44d47028d54865f0cbca2442cf811e)) (q (ReplayFast.packedGroup 6 0xe491b8e1b1f9e035c7cb4039809a00ec017906500663fa401c86bd00a248dc7e7804b01361ffc8b7820d20b2091c4d8902a813700bc8328071093226c483e902b0f7201ce123905880a300ec017906500663fa401c904d00a23f3c025807311162014038824d0932277a039c07320990146026803b005e41940198fe9007213cc836848b00a201c43ff916f00e7083434a404da0e60274026905901b200cc7f4802f20ca41cc24a809d009a4164123902b007600e491b8e1b1f9e3e5c0258073097601c43ff916f1012119c04d865901f9027683980e711ba48dc826404da43e3ffc026802f20ca125401d80331fd200e403887ff22de1cbc085403b80663fa40c4817d20b2487c7ff4033806641cc01790651d0200c424a809d1ffe013401d902b25be17e4979905900b642240c188dd0d1201c43ff916f08ce12e425d9085034a3e5a01dc03320e6091c01d9058813b1af404e40338d7a00cc83e87b3211250145154033806615d447086bd018a027690f809d1c9100ce019802f20ca487c7ff820d110e46143dc87b520fa422424c81850a8616ea106c02f20ca1ee43da907d15364222085c7b5211100ee0179065092a00ec90f8fff0f721ed483e8641211206142de40338d7a41640858fcf041a41cc46e8033005e419424a804b006211fc724906d1ffe060c23d420da0b21af4123824d205626c4826410ba0b200cca48409da0b200ce7408e83048e0934815904d00864afc9e882c10692451a017c033013a420c017902b25be4164740804502163ffc4d98664821700cc04e9083249241f4017902b25be41640c78e810276068411e903f0bf2016c11b80d9849a4132017c033008a02748418e83005e41b4179855e805f00bc019809d2106492483e848f048608cc123904d207e416491b86bd243e3f3c59a8fff11ba06141858684813b00cc1289059013a092c815409d8d42240a019c0332106027406c40e18d560384836409d813a413401990831fd23a0474182a9207e042c016902b008e1a8496889b912f2224c106906d00b6017c7cb828309223f3c7ff888301ae05f439542a980660904841410b8066092c84140e18d5a1a9c81f908700c6242206cc25120b10276019824f210500ce290904d006641b45128e831d02018c51680d880671484826810b1f9e3fa4070907325ca3e5c019809d23120366121902a813b4b947cb807301b21a4c25884d3210a027440388f30d9e0aa484340e18a4241342468239207e03843dc8695849a4162070c10b0a4241347e780e11fd23a0483e818b04862b3c815819b008e26ca290cfe90216148434a90731f9e00b406f86b520da12348a586930f721b5c82c8751141a1cae8e890868d6b3a0435d87b920b208f4123903f2056018c4be46958f72416459a86bd0ccb08f481f4521a0fa042c7f4802d031619947e786930a421d6c97286cf15be3e5c843906d091e4b32290cfcf009641cc46e849d00e22004455868520da2b7c39385208d0b012c03887fd2372015c8e8903f2432421a332cfe920fa062c016810b1f9e012c3328fff00c2017c836903f091e1a1446e921c8d0b1a4c97286cf1f2e4b3484346659fd241f40c5802d021604ec0cd907d046e40ac185855f846640fa185cfcf00961af40318b3520da031446e848f08f508de005907d1f9e386c7cb80d7046e167c0628ad4846f386c50d86bb24e62cd497c86652325042e7f482370016016402e805b1ffe41b481f817d01d600b4119902b0472413495f93d1021641f44ea848f0616223435a410b80164f4419492bf04ce286c842921725f2462434a90890a7a12c484386850e56042c91c8861103508de508902b008e260483e92f90abe4224517904d1d0226d481f87b9046e4162517ca1b14571f2c84249819d063a04508902b145a41b44da903f008e3fa4016818b091e28ac82692bf27a249dc185ce1b1f2e013c740823d00e241640728981061641ca516c04711be49cc17492f8945728448158e81136a289611c903e94431e2c3df4a11846640fc91b82432099277e4ef9058941b063c0c4907d24923fa2503c49913bf1ee483e49d580b20174062479f8f3e0c941c949d38a6624024e3c68f26e1270e1809152801f003c00581748d2b1adc34a924e852f0a5c95a84e2912b070491247eb886a1faa3f1c3b50fc50cd62d3889485bf0cd416f49b9800a4ffa244c615091117e600285f88d4b102c35248f987be4fea360c8f90d811c4e3158712936b001497149b3800a4b524d5c005257122462df8890923b18ec48e4021885e00824d2c19325d5268631893f48e9f0f843a7499d800a3a1a16fc0051d35086e20282de83d707ac10d40cd8846033238cc4350e3103f601c80fc8fd73b5c3f549939bf63d6a3f1c4350fc50d7e34c835e8d831b048cd425f8f6e097a4c4c4071b9526060028dfe8e930ed43a4497da9624bd24bcc00525a51a2e2e7868a92e30f0461b49578776507a3c0c1f70f011d3e1f7874e92a718e47b8495184b6379a2bdc2e10af51cde77f8a130e6d24de0158641047d236620f943b1bb5223e0f88011003e02bc7c381f313a51fde4da808f140d134620084d08eb326e451783a3145915262a489aa8e53171c8d5815927ce13cc2cf46a988823f2a2fac0810af70a9c06187f6872b0eec1ca427382022542138c27104e6) (q (ReplayFast.packedGroup 6 0x103c01b915480af023c10a8f888047008c531805704e24d245074057942a00ec4c2806b14a9014e2069360809f36fc4ff89c0809b37b46f791548077259401d805312be1f5c4b5403b80760c1449d840b009e07dc0f883590ef20134498835701f212244a7896b0fae257c9cb8130809f00ec182893b060624fc2208443009e07ec1df8940809f07c40278e5322a9013e0f9899d042a0ee44a1404d80760c144b5804d0fae014c4af404d809a24b4037894a809b104c08e80b3275d010e31b85290c9d00ee4a28043269200ea021c27100771f844af40318a6216fc2ce40238fc21f5c5354019807214c42e086390e3e00640118f71006200ec3ad86d50eae141493487210bfe010c41091f1261651aa021c1f10cf207cc18f867d0f6a15a201dc5c10086006401d83010f761e2c9808a04808718e40118f7100320c0402185c10f5600ec502803521820822021c0190076170418087c50f164c04845403b8072170431c803b071a158c3e1403b8a62170490692510b3500c638f863907ca17f41f794790a123aec16c875b0f4a124c3e1402380320c0418182c3057e0b1c0118031006f396411980f480631704333801103ee07c42988a1f029a0ba41f984730cfa1ed42b78569038a0d1c20b402380320b0c01c80230f06208402687210eae2812011c019058e0afc06880cb05860c0418185c1007200dc01186710f921c843ab867b0f761f1405a87a5063600c42b78a13140900c633f804e8047032c0688037006213cc00c82c7057e0b0c18083030b82012c01c85310c72008c3d2920d02ca009c01a803b008a04b42b484170bd617b41f9837f064a1f0436a866c807717042988507016a00ea01aca13008615ba011c5c1009600640f280cb01a200c427982c3060200e431c8023241a1e7433680570d4215bc0218035262d015e2e0920d0d1e0b0c502404f868e0f12011c0370a62170401185070ade02d4509803b809e408c810803b1f0d013e11990351f1240cc01dc64101ca1274597403181a2032c00c82c30b82079401c85310c7251542cc935b0f4a008c01888210cda15bc34786a1140900c638f81e90e41008e33f917c80331c7c01c86390032008c29885c105a600ec921803126b500ee16985c10f4a10d490682d50ac623e41ec83ed07de013a01cc5310b8218e4015c4812965008e06880cb0032008c31c802b0f4a00e401d85c10cfe068a01dc7af048900ae06880cb0032008c33f85c100961c7c2988639241a16649d4803109e601dc01d81a307861d943b187b50ade28b426d802b047e382c320805180662c92027c263233e1d4c41086d50f8100ee1f283ef1c45008e00c85310b8218e401187a5241a1664240804f070600ec3e48821287d00ee02782cb0c72170401187a5241a0e241c185310b3213cc240843501a2032c00c803b089a015c9338051025d015e8cf86d500ae19b41f994570e41015e36a825f1442105a028d2670f82464434b878304be105a027c5c10a62008c3d286390b32120400c84350e3e0b441f3826310421b843a786d50489008e38f86390072008c1f283ef05a1008e31c803900321704298802309e65154a598245280a1b54390866c809718649b440238e3e18e401c804b009e008c21891512711013e06881e50a62170431c918900a24834027859a80a348148be856f0f164b1a027c481003217043ce8597009a15bc021877702324f449af9266809b1e1c3c5825f2601012e31c84a705d201dc27f403b8a62170431c81ab0c4200dc33b92bd09f615ac2568599296622ca011c1e50c7200e42e08023240a48348db87af0cf9008e31c8023007314c42e0924329663862011c0190eee032c2e08023002646dc33e87b524e615ba011c119078a19f200cc1e50e3e14c42e0863903e2008c00c81f5002207cc33386751dae1fac16983d507c60f9420c843105d200e401d816f241a166c27c85910c4245341498e0b12761c1c137403b83e23bfc3ac8667002207d40f884731b6a45341498e0b1276251449882ef129d00e61748667002207d40f885310b8218e427984ef08e61804310914d097a0a4c4a58549111d00de3108677217100d608c877680671f645a74031a486439a017c7650dba1d9a004c38b07120fca000c02f20ca0004841849b001100362a381e2801300bc832800121061a0c7408e830062093c12882410496413482c903f20560024006908500661b44472916f028600d42588f97007e0a24825897880673a0c74080012106093c826825120b2090481f824b2056003439c9084801b1a6c1458a1b04160034005834b068a08a415e866904ca0bf41124009800203848414001805e419401c9059140e0024000904c801300cc5124001806640fc01c905900024b7c119902a800300cc81f803b005e419400090850d0e3fa423488812372013c119902b1c363e5c018818b1116201403880d71f9e039401b9072800300ec2d2803920b200cc81f804f005e41940188233047240ac82692df034a1d5c004828b1fd23e5c19483510a8a062c844856f0e5e221c445881d100a0004038808f17120ef4186403b93be00e60198664806f13cc02b906c806700e48158073007240ac01d80331fd2487c10687b90f6a3ffc443907d211203ac40e8036807300e4740804b209a038c06e8f971f9e00fc02d89aa8097) (ReplayFast.packedGroup 6 0xa2628586510b4a0a24185438982e20c6c4b98983020e00944bf432b8f220bf2185c61b152a14444b642c7849a2aaa144c61d0c360a24285824d058e18b4545851112b10b1e0b8831b049a114422b8455118e22c42a782c70276448c18589cd13524e5409f897286170c6c22b845108aa231c458854d0ef2153c07c81710206041c18582fd0f2e4e544bf86c313050c2e1269395132d0b1e18d824d068a27349ca8103132d0a260d389c50a220caa0b8c31b049a0a2422b845308aa295c53085a902e2261c536862d0712279c31b9345148a1e5c2bf88b90616142c147864f1376180c163430b849a0a245308a6d0c5a05c44c3838913ce4d1452287970636295c2d4845708a615fc3fa89271cae22f444c88b9115e2274228845509461cc453480d523fe296c301830a871306a4126828914c229b40b889870636295c2d4845108ae035452d860d068a0e0409d8149115a29142a783bb28fd05c6144824d14c205c44dd831b14ae16a415e438188ae1154316887682e30c6c126828914c2295c2d4845108ae0e040b888b9115e093e307854e82e309341448a6114da18b418d8a570b52115c229824f0b02279c09d81410c6e05c21c0c61d06360a2407c81051b8228c218dca0306350d5e09f82be8697035454a42fd88ae114c17e431b95460a2418d8a0314bd0c6e18d834b0c6e053499189c886970d5c18d835108ae114c1a589e913da26a41cb840f14e227849a0897713ca16c40a0842713f222fc2c0434b869610b41ab831b06a218d41608995070225ca160c24d027e076441b87f5049e16942a582c08703172c2a5437f8c260afa1abc31b049a273454c861d0b964d2a1a8c24d0c5a18c44e6814d13e10c6e18d834ba72a280c3ea835086370d2c0d3824d14062a6453c8995063618b41ab89ed224604ec30b82be86af18b4132c42d04ca1bda1a5c2890696297a0b8c17114890d2e0d3824d05122984316845508ae0d2c52d86150bc620c492c89468697172c3b443458c5a0afa107c60d0986083c2a7425f88a211540488615098509362e2824d0512097c12682890c660d14534864b0c260a2452b861d1376251c2888356868b1f541a2433388a2115c22a861306650d16144824d14d9097e3b48a5a849b18cc2a5824d04be25b43ea834484bf0d2c258845108aa0dfc4f7825f08ca26fc035897286ff12c41c0865104be0dfc1c4827526f6274213ac45108ae11540d3809104e90e26318852713ed0e06258825f0faa0dfe4eb835788a2115423243518a4e2a7a1a5c6330c9a186c54a86330c9a186c3ea937b151d0d264f789fc868b4dec4b343338dce4caa195c1a712650afe22b8453057d00c63198030863f129c95e8531036206bc18f815d09064d6a18fc057004e11b42b542c1939a16c44df428985120c7c19585a5066617442e5898f15120b049a489c486674bf418f432ba6f60c7e3ef828901aa2a3a18dc31b0b6e16c454c431b932a16a44cb43198fce4bbca4e42898fb20a22186c71f0bb10a26541830d13ae0a244b6430d8c3a1f7c55e93690fb22a0c2e889a300d625b2185c4c10f96153217ec23125e10a26288828885e718c443b42ef88e211bc005946c85b34b242a742cb821e03aa163c1a710e50b0622884570c22040c1c092ec857f08c445c8580857b185c228845702060e0440742a990324962147c6370c3a193a144c45108aa3b7c30a839884eb4b8426142638c5e06a422b84550b5624d4131427188ae114c3cb858484df06a422b84550bc620f40ec4265906e1fd412742639172093a12fc6170c262712128d339118d093e22b8453027e1602126c50b0ca1090e2a985d70aad08fe18e83b5022a01c496b422f845e09d201fc25b07ae0c8c14a89c3007e009a11ec423042a0b9c159423798e246044c8423188aa115c439422b80ba237a114c63701ea078a078c63d094e188c06280f107ca0f740f18013225103c60d580f10c010836049825505c21fe44c441f792c634420fac7d50fba36420f9c415039907c62e881ee83d318d4291822a834b06940f48b5d020e2f1a0f4c101020a306a0e2c39f075a2ec20d2cc05174a040c68641958d721a3c95840118022248a0b7c01111d1058600888e282ab00443a3414d8022242a0a1c01107b5004e0088012826b00440ca413180220caa097c011281d04b6008825e8233004442a410b802220ca07ec011104103d6008816081d700440aa40e580222032071c0110fe5038600887e281bb004418c40d980221eda068c0110f61032e0088798818f00443bb40c580221d52059c011018d02be0088748813b0044396409b80221c9203bc0110e3101ce00886c680e30044346405b80221a0202bc0110cfd013e008867a809b004433640278022009a01dc5e503c500460088134806f42d4125823321a9008e1fb88d8803f18cc2e288028023283c0118305060600ec33a866f0cce07cc0088679003e00dc1478701009a02bc02b804f0fee40ec4d7404f9b7a013c22089c080af1c040f989db13ba269c02b89e2809b00ec5078023006e19e43338675060619bc147840f009a4d2402d80c313f61f5c4f9405b8666289a026c1f303e23f1c7e2804d04621aa201bc03b141e008c1828701086606b418181f3002207c400f8037015e013c3fb89af042a39648aa84430cf900de21981ad03e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa965518171156e182422884570a9a22b489a87e114da103c4b681c3157a0a941818a29054e27f44f7870510fe04c2152c96d26aa090e4d1806b1505070e0b887dd156d04d609a818182e20b1c4e74135826a0afc0c082fd030205c416c418183020ddc0b8845108aa529c04081c312c22a3412184c30992145c3788ab1142e029c0508305156e0d2c152862d13ea292c0d4814906fd090e0b88a71153a114422b889f116215343bc877f078e28f20e1c181294e29c41bb81c306360ddc1c48627294e0204228845708a6115428a84c31136227c45b887711620cd40d4854d02761de43bf824d078e27820e1c6270102114422b845308aa255454485150986226c45b88770b0206a409d8344830303e408d811f023a0cac18581c304860ccc1218627087a06040d4836e848705c41a88242865705c417e82d8861705c4195830b151a0e263eb8a94865705c418d89608617103c08e811f01f20ddc0b8845108ae0cac54e8a3d0a9e1dfc458891902721c54a248a170dc60c2a195c37708ae1154313851506d60cac0d4876a86d7046c1b5437782e21824160434b81ca0932128c171153a094451e42bf826a0d2c31382bf14e20ddc1c487e1128d0e260d4845508ae182443988d514e21f84321851914ad0dde15f8a71069604343f089e6821b047c0e581c902190afe1a582bf06ee27b40e487e106d6297a1bbc34b057e189c95381c90fc20dbe228836f04a21dfc73188db1cfd0dbe51889e106d710cc06542bf869606a431386230c120afc0a492a70fc20dac207930d24e2292407c818086d7297c1288a30821b48bc1eb80a31d32039401383d50b9e04340ef4357887202cc0ef434b82e20d2c1a8c62d156d0d2e0b8862304860b6653282658fb22ada12fc2f500450946228845708aa183c3bf8250848705c4228845708a6103c5389143261a44a454e8a3d149603e4201877f0622090c45688b5116e1fec2c0857f06d60cfa0c0c45108ae115430282d8826b04d40b8899b0fae268a09ac265027e04d44d48141136e10dc6d9413584be09940c0813f028204d43f0813b13ce291421b92a8868b09344f64135827604fc2288453065610cc0ef81e30bca49c4199813500ba416c2b0906686671f5c551431b8fae25b2132c25f03020c6c16382650656492c1cd84330fae114c22b86270b0222e442d8aa30c121f743108397057e2af49388a4107920f448e380f9067607ec50e432b8fae27f218dc25f05fb1f843eb8a6c858f1f5c4eb42658c4e06a430482be84bf06040b889cf153a2adc316817104be09944fa42c18c262a3215ec62d084e1e5c0a0827107420c449ba426384aa08f212fc63d02e20a240aac40f086605520c0c1710302098c12f896085131f64532425f8c1e14f42ba817108a2115c12f80bd070228f445681050a9d09d605e8a3c84c71f5c0c0425f82e2174c737424d886600ec938418184c6275c0b884550c1e2adc4fe86270fba1f8455e8a6d081e10cc35291c7148228747e481fb020a1dfc7288180841f08541bb417184be093413a828902e20c6c4eb861d262649c404080f90696114422b8455041d097e13a831b057a09d4163424d84ea0934555827504be18bc16082fd065604fc4d1432b82e209d412f82c10c5e0bf40a48a51085e04ec18d8611034e0edc98683d706560e4a17ec31b0c22069c15f42c186360af62d48a8284bf09d4541831b04ea16a44fe8275051205c418d8433057a03549dc8a9512da2904048825f263638ca15ec31b057a268a13ac1710636114422b82750c5a0b040d38611070222b419983510b520d1417e854f0a9a04ec3cb80f9020e1de489189e50d8627821a8c62d046222e40b8831b13d2448c09d834504e216ac523934513150cce13a862d06360b0430881a7046220d41c0882702e210b437b83331316376c9ae8a47273228d2199c2c1085a09d4316831b0c22069c11888350dee0e0445681b302e2114422b85a9068a0bf42a7813b02921e4407c838907860662160c0d5058209d4316817106360ccc53989c50b5218740a6838d13d6098c4c74333858209d431681710636114422b833303520d4444d889f116e22c41ab861d029a49c44f480f90b52153a1abc1710636115c22989bf135216a41b7912286a30a240b8845108aa130426186e70de2020498989d1135a006c4d44333858209d4316828902e2114422a83810666226c26084c30dc61bc4040931313a226b4206830b860a4acc8e342c184ea18b40b8831b0c06183431a80d50c9a27140a689eb085a0b042e8898e84eb05c418d824d04ea27341a883570c1a0c2a1abc24d02e205344f881a926260204144845108ae115446288a109860c2e06a8a8a84eb0c2c18d86110512093406a8a8b04ea2562185c24d08120c6c308828902e218c44f886a501aa256451d8a8b0122041c990825e85130a2430189068513142c126828914f62a0c1ab824d14f618b432885a50c3a26fc9ca830a8513142c1448904871b05c418d845108ae114c938840f01f24c341c643578c9e18dc31286510b4a05c418d845108ae114c9ca830b06ae49c420780f926820e362a788ad116e0e042bf81a90f2e27921abc9a912e606a41ab430b82e20c6c0d3830b05fa0afc21783b926821e441c5c13b25350c2e228845708aa069c46382fd11621e5c2a781031305) (ReplayFast.packedGroup 6 0x93e3ea8b490fb22c8c1318ae50c2e093c577842d0c620994581830307d610c49aa8b0f15aa04046389499104e04ec09e913512422c6432a83b917ce02ec1eb83d907263bec16a424f849e18dc02193230d4a2cdc59f9327161d099612a842b04c62b940d384070faa2d243ec8b23049e18c40258527167e4e5456a880f0206209ca4c9135124221bc09d813d0caa0c3c58c80bb077210bc1c783930f221f4c3858eaa84c71f545a48251a692093e5a387d71695090e7a591a68463172c40140438c36010a104c0a301c90786a1088d483a7006c577403584124c0401a41c185fe0efc8e64191860a2f9a025c5cb0095060634e846e81af1e2c3614011830225b40c0832b01ae1f7455e82430022035c30581a708ae11541e1896d032228746eb882710ee189c31583491555064600880d70c16069c22b8455003645644fe82bf145106063eb80d682e303f43de86d5279201320b7c7a10f3a013206bc171156e035c14441358f4a0092094d27b2365035e0b8801112c2185c0b880d7154e115422b8011034e04d443b88270252266c11888b902de06044fa416f82e22adc216816e830305c455b84330c7a078c89f813b04e2292a0b7c45508ae05c455b8011034e04d443b8827017a28f420081bd01024f7450b840d01ae2a9c094899b0bc620f4702826f0caa376c511813b0176292c21882ff0996074c1db879e81af05c422a8457156e00440d3813510ee209c094899b0bc620f443a892b01ae2a7429889ef0b8627d42168e0504de19549ee8a23027602ec50b84cb0c723bec2ce4129802205c405e8128826b05c455b863113ea18b455389ef1336004405e8a3d18e2209c4318171156e18c44fa862d154e27bc4cd80bd147a035c54e85310b824fdc5258311074247ac00c8a230fa24d6206bc1710022114422b861101ae266c0818961017a28f49ae882b116204d206bc0110c2205c406b882726ba0b0206bc171156e00440d380d713ea0e044f78aa680f7170c03d412998e228f203dc61f063d00460b881810252266c55b817103020a2422a845702e2060403d89f50352004454e8631126a21344e7840f277a4d5498684311496288c3ea8ab1060a258450b81318186098a094c18102e201ec4fa8011153a04a451e8ab70fb2299422a845702e2060403d89f50352004454e8631126a20d44e784131e924d0452541298c1e05c42288457020a1dfc2aa88ad156e035e0d4845708aa0bca03dc17103020b640c08171139e01ec0088a9d01ae16942288433294e45a42f281e301da04a44cd85ab154e4fb455b8a4b0faa1a94940924b156228f446189a506160c0c7998a17144608540fd908c825305c40c089cf00f60daca53407b82e206040088a9d139e035c03d819114ca10cc08b8aa70b564ef44cd4117886618ec0b7857680f705c40c089cf00f62a34311927105b101ee0c081710102004454e807b142e045c0c88a64822f05c40c089cf0142029c06b813106962a9c2d5899a80f7183c0b8845108aa1bc426488a112361c543bf8a3d0d4a0b62008c011030205c44e78621032249c4532401182e206044e7824f038204ac51e811f133604a408b825113ea0314008807b086e2adc0f08aa684a305c40c089cf049e04ac51e811f1336045c0d5845304a2292c09e8425156e18c415e826f154e0ddc17481c3090639aa128c18102e22adc0b88181139e093c0e087d926822992127c1710302273c310819122d229920f0c2bd149506460b88265030306440c041c3814602a4013419181ae1f5c0c889a30b722a0a0c8c0d70fae064455185b31505064653882c6826b1dfc2aa407b8c7614c431081ab03c244ec473805b07ca01ea078c0c901e1035e0e187d70386060409a8171154e035c0c8824f13ea06a43188251133605c44b083ad04e909460b88a71054a0942127c39b249506460b8828881af05c41448171032227d431881a901ae266c5388251077a172482740d782e206444fa80d7153a093c08282c1947a0a9605e896081af47640b8819113ea18c40d580f9049e2a740958a3d221a292c1608961035218c411888350caa115422b8877113605c422882a501ae037c2618a8c858305c407c819113ea18c41278a9d025628f48868a4b03560b04152c5c107723c14174424f8c6206a422b84550c1e4b24127419182e218ec15280f90fb229944f7843302aa266c0f18a9d0276093c4118190849f114422b824e854b05c4144863b08a2114c2bb8433294e01e40f18131008241742c6905a82df05bc0f141c3826a060455581c3152a05c455b896d0a2a1824228845708aa0bf404084c3113e22c43f08a6d081e0a94551854f0a9a03e43bc877f14820efc935835a85fb05c455b82fd01f2529c16342fd82e22adc4b685150c12114422b84550636130444f88b10a9e0bf4551431b82e22adc304845108ae1b8c37386f1157a287420a81f3138618845148aa30a9e22b489a82a713fa0b1c185c3052501070e09a8aab030225b40e18171156e0bf615282c78fc229b2152c40f14e2268c15289fd0c760552152c171156e182422b8455035218ac2f1883d0fba0a9c8d38abd145229441dc927883872a8c152877f14820bf45368171156e182416381c315790bf60b887e1156d0b1e0b88ab708ae11541df83eb12da492c51489fd03520afe3159209054d)) (q (ReplayFast.packedGroup 6 0x12ee23590b6895719cc25544b98f7e1f0c34886d6896717a403f44af8a6e1b82251d3c128ed02de0af80b682a705740a9428781420a1a101c09b025a1b54101449389064902244c5310c3e1a2a242c7d718b911ee241859e82a7054c01344698fae2dfa233c7d708831f7464044178ce60fca1a2c7d70fba2d42154c7d70fba2faa144c7e10fae2ca203cc5c9088e4f9c0ac9241123a480c02e85e7004e01e40f940eba7ca0f7c9f38159019203ac16593c2802f005c24240dd894e1dbc06e4287814e009a11fc0930dd609f2118c3b5258902c636287a680ef01dc16d80b126aa01dc16d8287047e08c405885d10c6a149c38f93690e061d9411591dc850f02c403b93bb00ee036c17c8416816710e412d8415088e00341ab80b301ca496c89d400d829e043c006423f80ee036c17c80db051201da0f5c433277906f62e8854a815b10040de407781620d14143844305520d141438467015a07ac11f861b086206cc05885d1272a0f0c9aa93610c9a4ee41eb83d90bde17c41ed9301088251cc26b81a1034603b444a81790f0e1e0c03b866909521b5c162908a88831de4204861701621104234856b09ce03e437184e50f9911a62b381a2888312cc273915703450f6e3df845d0f8908fe1a282870862014c05841eb868a0a1c23381b30162036c1e19159016a11043308f9303d608fa154c1e5050f0a1c0568a0901610a1e05680b10ba24dec1a280ad01624e54285846701b60a1c15487d507b50aa66788c79055236c21edc61719e6367463d86e707b5119e05680b10ba24d3c61987d526f630c21a2c231015a4df4058423184620d12232c6130dce0d2628b8348854b0d5c2f7810f246902b623282a5015911963f080ac888f105475943ef8142179c07580e501ed02b605880ad082e0fbc221c30326a90f762078389878649e2164c2ff0ae10b061c483dc847f366c3788cbc815b110c1f784170162036c1e1823f017a33bc6908403058231dc1648cbb04aa02b46178dd7104e44d47028dae815b02f4690840f261a36bc6a5831101590b2620686fd060a44bc2238c2f07c236bc14c82c91c090b0605e8d210806006c9258cbb058230ba1e9c08f0d9908fe05883c301b608fc3eb846507a633cc63d8cbf08a60a9a1e9ccf307861194619840f277a4d049538c7b197e353c20c8d2503520a9c203825507a5119620686fd060a111c6c78cf318f60f8428c85f50531089e11382c78cd6197c3c78ab4847f0f0c06d801b24960b1a104c63d0392188c07891410412239a08cc411035a0c740ab843727d23b1c08c823e88af3a4c229d22927c10a1e05883c321390a0e141828707e5110e05883ef0886105a228c5e51c21110e06d844308a2036c2298cef1b3230bc63b8daf08ab4e1c92c445388a61f5c6ce44538a2a1f5c63d8c3319e60244061835088a30f0c538840f277a4d541ef8305182a11446778d991a4232ec6d2877f1cd111463eb8c7b19e636743898cbe88870f0c06d843300361a94948924b07ae02d432d84411f1a0b1c690839f1a950b1e35282c688831104049809117f11106657808f1845105e13a8d6e87df0fbc6d687d71b610fbe87c80da83d71b9c3748cae816302c40f587d917c90fb63e3919483d702c43ec80db00d6363a008c01103d50f8e00887f087bb004446443d1802219721c4c0110fd90b4e00887e484df097407a42318fbe415a058c27104de2efc058823107ba0c0c1c44231816209bc5df827101b62f4c1f1823b16c62f94181843107d62ea41188b7924b210b43188827226a076c293871f0176140c47082d2846318dc99191c707d902c61378bbf04e20f8c5ce80db0162010c5bc80c307a22d8c5f28655106a20646eb8231171502c606d8b9d07a22d8c5e983ef01622de21f7d259104e44d47028be481632f4c1e88b630c6e1a94058932317520fb65c5932717b50f8e13783dd97c61f545f240b1881a448c358863701b62d8c5e98091173a1a94991934117522f6c0998bb51bf6003c08380b1276e08547bc43db81220d221e8cbe50faa4d245f143c98dfa3f0a1c4c5290c6a0e22164c2c910690f1e2ac890087330c0c218825b0322149c38f87650da6388a0c8c40d03210e3e3739232855338143ea88350552366a1c6c60f0efe51221c4c71f1ee21d9411581e8846318d411885290c360c1437e85a30ece4e1405583818daa46321bfc2e104aa26221bbc7850f1203620dcc0910a2216dc0dc436f884a04f41b5c10329310d468958656869f172c1a7434b8faa3632063d28f0a6a031a1a4c0c301d2204c40a9135113a4cf47494229882608a21a2cd710faa35ca199c61718e10cae1808950863f02cc789431b895e45c217ec31126b109c613880db00d22f82179c40905b3023c17082550d950b1e3eb8cf3186632fc69282e108120b066eb82bf811e095436642bd860a0df2152c7d91b5d0a261738cd884eb1f5c3f08d7284e31f5c5f2826f80d2036a132c21506e1098e9db822500be49ba128c02523d20082127c439125e078c0a780b2845318749879129007a10dc1148079121900fe04d803e8077488c8a193af023a179c05080e500760f7c07b80ea83a702647c940db96961f643ea8b231692093c57d840d060a2f9c9aa8b1915aa094457280db2366209c89a8f4903a5036e07c810102062c3c59f83bf01b5) (ReplayFast.packedGroup 6 0x12163f084848a1b1f5c60b4143876a050a263c62b0cfd110663888ff19210ad6211821505690f9e3eb8aea869b2d4c5b7932716ed06e63eb87dd19f105ae2dd87d7161201ac67140758fae01d42dd8b0900d6178a0aac8ff0a1a528203ac6090fae01d459e8bd900d6360203ac2010fae157431f815500ea0d140dc84410c7605ac163431784aa1bc416742c78cde33120dcc7130fba33120aac2010fae157416384d302aa11a45c88adb0c7605ae33b820c82ab1f5c16384d302d606e418b81550fae134c2ae820d00d602ec2bb8c6882ab09542ae8aeb15ea2c7c92584070c76108c1df8155162a13242af8b44862f08040348b00837315743eb82c709a605ac10081b30ce6195c416884503720dfc2028255034e2bd458f86f10866108c341827f05b60df458a41b98fae08045808317197206e465543178aba0b1c10087d7188610cc269816b193206cc339865710322354415885d105a228418b94710cc90c5e2ed84c70f960f9c26d8c9082d7080418b8469172205ac56d4317a7da01a457a416b82d60832163c2010fae0b1c5c8871315b50b1e3eb820109a6157431582c706be10a42898521234e04f441a88850b6a1a1c18b8b450e260d32343c20128e210a40d48713226e2c52290cb1f0e263262289c3b90f4a10bc100862b058e0d7c28984c9085218ac0d485ed110a190c580813b11aa095420391cb0725144e2078be707721e9410085310b82204431085130f8614843ad865886bf2ffc3898aea858f06cc3398657104e44d47498639290e0d7c16346858fba368a341c8ff0132087213fc4070de223fc04c8827105a1c3c437884504fd1a0620494990cae03e4040835b284a0a6233fc5b50e95148650993170ad50f9e01c85c11c6e102c1df878b06fa14e455987c501b201341f387570a750b1e21787a507724d041eb840b07220e4c1638e4886bf170421787a507724d043e1852107ae465c1c842039c6e0d7c2a1871b0405083e1d3820e8cf714e406c467981262fb2251d173094513262648bcf0b662f7a03ac51500e919de05d8bf08ce725bc57580991601134e2699458863719cc18d423f85ee08fa1c7c613071d0b2e08d82ca87070e0c7994567835646ea26dc4010acd0d4e1a984da8ceb1f1c4e94669884e19a2338c553234119be39390f88cdb080403b4161886a0582334c14113f10b3e20282ce828710440a146658c16190a2c7c71b0f4212042c7464f820252622efc7d71ad915fe3eb8d328abb157414445579c6e155a2b8cb8111fe2d5a2b6c7d719b915a602d81e28abf1dfc1d08311020a177a297c52f002115763f087d70abd13b63738cc48967517c66e447ba2760f8425988e6840315c49998200807f096c01f44758c7208e68b9847b28ed08062b8857f26ae080211ac7d7166508062bf8571060a193c2068be7044a170411a82390fae1992017c0390c72170429881ab0c42207c79d832501fa15a42b68201121e11d4349855d005e13b43af466595b616e4599464f8afe193c9ab85708c9f15fc2b88305268e15c42bf91c7085e10cc11a84e7a906139c3eb8adb15ea2d1458a874b163d139e3eb84e68bf30e548b1457f846a0d121c1c47f24560e0c2cf451388fe1704799923f0f4a0ee402f941a8473410c11c9034882f0c9c20b447ba2e65032192c7c91d9d09168c48897052901d65a88513167900fe10f803f00ea0fca01fc325044200fa02bc057034501ee31c807a846b15c4999857f0b9215c411a87b90bf2113211ac571046a0c1422681911e8a091211ac57f0b9211ea117c22f212a42f411a90e88aff15c4327857f089900be2988765005e1afca59457f8ae215fc206864f0cca1b5436987af0f6a04b425783df0895199e9ef8298805f1d9c01780e301fa1eea332c571081a193c5f38f33048915fe2b8864f0afd19768ea909b26c519668108247046642fa327c571060a192e03686258c7e07d49ed44598f4211622ffc7dd1fd917e6182847a8b13197c94242fb8cd61b5a149d2d90b3d06be218825b081a162414982fb0dfd03be0d780ee8beb1f5c6c44225a2e64edc9b78225278e3d022f8c7d7189117b63158741054d15e648885788bc71f5c67145d78fae33b22dec7d7177516ee3eb8ba28b6f01a42cdc06d0b231f5c5e74581a596071a2bfd35508f701a41544059a3c6016423d429385321a6c14945738ede4e020b6c21f02da15ca18dc027050e01fa12ec25d063515c614487d70fc201b46b0456786220404a2245638fae34222b0c7d71acd157e0348bc48aaf0d7c10145538fc21f5c3ee8d788a93305c47686568057179c2f2802a8a8f1f5c6b043c986020f222a1c7650ec61b4c04d453d81b2120414b45398f121b543e2435f88de1a741af44bb8f1a12ea290c5310b32018490645098b8233d425ec5c10f4212f2283cd5918264d746814297894e149427f416981761952055c0ab052d02960b480a489f313e4245849b20d113e682d849120bd029606280a4895701140cd439d873a2762102c2050d45029625580a5004d07b60f68ae315a6040458644ef882a009c143811b039d139e56d85b5168913962f392c2895712ac01344db800a461a210c4210856333226bc0c50a7213eca3b44d38a3214546c044cb89021e842cf44c98b7216d46c444c18a6e167214dc005053512f629880fd02de))) (q (q (ReplayFast.packedGroup 6 0x18dc352932302660d22033c3e30de2019c0368b5c87c72b0c31b86a52646139a084c31907c62e042b88ac70de220b4450804b173604245cb43e38c620f8c5aa845515890f8e27c8ac10de2019e202825507c6019a27cc4f91d25019e12a8ac1080a019a222cb9117462b6c5b484050de209541f1c2e10d050f465c88baf16d24c9c5ef427184e2376a1a0c6d50df61d9a15bc77f0e650a8e06c854284af095c566806d177909ee1ec82611c29095e3ec86970fb22b6a0efc4450752210437940ff8d3246743b340e986222802033c2dd0d0500be9ae83a9105100b66ca827b2666365401e827b060a2f545cf802d08662b5c05e8bab061606442268b65176e0e6c92c84230622085417388271096218c9ac83710276077c5f480bb0f9e0ada016cbd50c262e7c6ca803d04f60c14206899916f606a42148ad7017a030c5d5840317d218c47028835107220dc41d881910b6245440b8867125649645b29265176e0c443f4825304ae0964368802f17ba2f2c3bf851128921b8c3768299052a02040fc80e906820a8c033802d01fe1f4c1f187950f260f42368cbb716f610a45f08e390f2e44cc156837a84f7365401e86d104f60fac5d5427b807a36543688bd503ca2e3437883ff06062dec56b809324ca2edc0fd82f104f620fc421913510ba376c5f0801917ba0e7c3bf833c8da31b743688b7b171a2e7c12a8d9517aa1bc437f8b65034e09fc2158be88dff2e341ff832904aa103c9cd9281176e449456b82db1f920c4404981fb1ca24c1a368cb8d173e1b445ea46dd975602f456b46d197d22b5c28bce0509f33c6c1bf434f869e1cd4a1c434fa0921d0c8404349970650445c442ed844a39ea0d7d1030932446a01ed1a305da1b440d7866109f22e3c3788ad901260d247c9932f081e007401e863505220d3c2a544f98dce1f541a4861d081e05345bf933526822f940b986dd17750d2605a8f9306330c64049809116a90c665608099158906be0d782ed97ae1f545ec41af881a0bb456c81af0c3a05349998b7d17d62e840619341266a23d45f181730f2e05240008fbf0c6a24142a5932309e62f3418c87ad09f106be1768ad9081a2d9c04881af16fa10cc35880bb08960b6c1a88511179906be1768ad916ce49644139135081a2fac7028655174202ec21882ff04b606bc5f3872285db184c37387d505da4c4c0a6808126660d245bf42ed8dfe4ccc5bf8ba315b62da435882ed0a2e024405d83508dff1b9c309933306922b6c0488b6886932e8c56d82ed06911b862d485828dbb05247fd46d18da22f143ef8bea8da31f543ec8bc28d9f213c433820e86cb04fc1b28c708d9704040818d168d8f020422242d7885a0b5a0ebc1d70fae01a459e46c58fae31ba35fc7d71851075e3f081d685ab209c16a882a83af075c35a436582020d9235ac06906891ab62059340896b1f5c61c41438622050a137d34107724a6a132c2dd119d075e0eb826f04ca12d41a946ab82821e5c7aa462984aa0c441ff81fb02860b749928864896b01d420786a5268201dc25a86288d1322fc7aa46298fae18a428a8b15160225d45a246298b5e189c303864311aa22bc314816d00d22c52314c0691689134e0fd8215203512d620784330c423b9c708899303bd09960eb826f04ca0d4a16bc79711d5099603a80770c52134c16b87d704c911061d3897a85af0fac207881117ce0b6c3eb84410a2a2bd45808b4505ae2c240d484070de214b441a8255126a210425a827c89a701d403b86290fae1a24132c4d30b5e181c13286428d13103c1dc8be724f20b6c2208515162a2c2458082d707fe07ec12a86f1264a20d2220c5af0c0e190c469913500d20b5e57a933f161109be0eb807504de0b5a16ac8b105a90b5e9f5868885ab069c16b426f80ea01dc31385af0fae19cc13783eb0882195c16a44418c0e20b440c884511aa190c28a8b011612101c37893d284df0b5430384411032235413746898c0e16d4286827511fe16bc40c88d50d12190a139c5152941075e0eb807504e60d4e034828882db1dfca284071882206b421b83b5063a4de486c83591d8e3b0c1a9807102d909ce1858191086601dc15e87d704e60b5603483e684e716bc13985150abe2c54118c141046109ce2d786270c0e190c3a288d5081237a458a4237828208da138c83b1256395a0ebc0750c52181c31f87d704e216bc13984850d5610642148cdd04b60c0438f8b2903ae0b52355c13f0b5e181c44286898a2a0a22139c5af00ea18a4303819104ca09be269864284cb1a244699135234e01a458f4231874209ca0ebc0bb0a2a075c32141438846050a0b6c26f119505961e7833a82870e9c13241278b5e5052057c0af07e2050a08ac7a5086a06ac20983b502c20c7471b823102da059c026816501c20454093802706b209841a946858fae1a12354c7d709a51a9e3eb8bd889eb13d45ac469d8fae2b6a1bec303250101d603a81e506f91a6e01c80fc86fb0df43eb8adb0d2f01b45e746958fc22f12346c2f108891a2603486878fae2bd233fc7d7188519de3f0850c8b6b1f5c3f08ca086fb01a41be42c78c7e1f5c163437d86fa0a22273c1ed02663dda1bec34500ea10c4181837d24ca01d400c84e68aef1f5c58a455f8fae2c7a290c6f11881144e21a91c4895b1d943b184ad0daa1c1a01fc005007d) (ReplayFast.packedGroup 6 0x162c06c44c98c1218ac749883910a220d440c80c3085238dc34486670fae1322344c075094e149431c82010b221f5c6c48cab08b61a24610870b0c460f2e14b83cb0902013c26c468985c247d22b1c6b505510bb62c180d10ac60bb2341c6d30ea21d5c254804c8ac71b1410085c9077a4a9c23384e38a72122471b86390a4a158c06c909b25b60a5c8c68481009e138a176c58302d6034417646818ec61d94369804e85db1f5c1df840b16fe4d0462b83a705d9160e13a858302d6034433d848504020a2438985b48cf71f842b0458384ea160c2a9816b0fc219ea2c5c6d51c6a162c29c467b8c1212ec33d85de8977129c31c8e370a62170430f80390976013c02680d911a119ee2a385b30cce0a22337c25505ba4e72333c5190bd9196e1da941c8b07034424245718a4a4e120b5c16b0b0506e60a4888482d705ac06884870ae24d5c0dc45718ae21cdc2eb45718ae219663eb8c888ae31f5c2f885710c5618245848dd7103223542f185c38b66146432145718a9215b63eb8c028ac714941e085c91c6e19ec956454988160ae2280c5010d6514ee45d93e081a3034429d86a50b0514ee06884878fc215b2068c0d10a76121c3f085630ae215222b1c01b0ac515c62068e948a77034429d85768a93341c3ed8d088a77121c29d87e101a2158c21983c326aa4a4408c827305b60f5c1fa825527c2023c32d882d04c6211413b81f90cf914ee24381eb01a214363f08562890f121c06884b38c7e0d1433794a281e318f4207887f01e22fc2243c7e101a2158c00d87e101a2158c24383b904c615c429292bb140a15dc3d787b9096600043b087510c82146483c87cf1a2912ce3dc8936890f03442b8852525760b3c2bb86590a3211fe3eb8d14859f18f423f86c1052d09ce3eb8c0a82331f5c64840d18b6e199c2a987e10b6e143430581b30fae2ca40688201082219b49f584f51ada169c08c856104e6152208cc1191a6614947978215059e3582068c50d1652182c65084b3080a09549f0808f105a206442288d504ee07e477f8d6d01a201dc9f585a70b850b3e28c903281a30f0496081591c6e172426584090b6a14e4026825527c2023c17080d9105a0b3c42286e304ee14ec0fc83e1090e0484068450d8a1a199e21993b88a1b14341e092a700760a242b085b50cbb095417080c109ff1de427f45c38b86190a2ecc3d11685045e3119271022e07322dbc7e10fae16dc3528b288b8714646b045838fae332a2b8c1d70ad31f5c5d744f9882213e22a1c71b094e19d406c8505809e11ac38844ff9a72336c3c042cf84aa0b3a27cc3c10b9e1e2c4b893510f8a1efc190930289eb0f042e7878b12e24d443df87c506421b4c3d344e9a0124dbc80040578b86015a273c3110846512c27444ad9b8e09e223ac1491d46374a197c311042a376c0a48ea285a7100c48a832e828b051416940f787ae03da239c49d094206ba222cfe1030a3f62022c04508e510de890824121a50f8e0fd8c3e87a318b4355432d8776196a191c835065a512a089c32302264d9a1b4c62d0cd21e5c0a08688869b10b40a4879723b6395a171c2e327550d2667b82151aa506ee308831d252a0d6407c877903750cde1cf915c86334d0c49442c190a647d2150c5ab27c5096643c8f0684af0c4442b88710f9e219c9ac422b886e196a10cc5a91ab9085e0ac8f5e805f0fec0174203842e086416041ed863a3bba0b7c1e518fd04463c8813b0b0503ee0888121004d0046204831101f61dec19b877d0fd20dc412c80108213501c69440ff8b8a4dea033c6d30136199a01ec63b0ad100b601e802d04ae019c1cc80ff1732006c5ba8ad117b238140c88bb3106a245440c863108520c1420685272692012c5af8bd10c2e4d745d382bd077e080c1ef83e100ee052434040ff8322006c182840d0a4e4d24025831902122d4c5618b7116ee069c30a9259104e05bc1018b6f026603fc5b981070a221b7a0b7c9210a4e18d403b862d0a5a395c43b870b094a1d9427f822b0a0904262068305003606449a483190a4e0d0408481ed24b211544138b95226a19544608ddb017604ec03b85c526d21764272871702dd07b608483052692103400d8191063218c4216804b0a4e2b2c56982a10b8a080c9b48133159207b407f8acf0bce0c443bf949908c611d491383691fd50a860c88acb085a01dc8d887970dc22b3a084c3052692103400d8191063210b40d4804b0a4e2d5c5608b5b16c2381441a81090b8a080c9b48b5901fe2d742f384030622144423184750fd2431c15090dc82132d6c2168077021205243708b5c8633012c2938adb17462da45dd8b7f24b2030c413913510963cbc6f8823d05ce085403b82531fa2080c32e410996b61e5c5b1406784ae00b401e8067060608ec05a8109170e2b445af808f05e23e2a084c3d100ce08ec05a8303063204245aa8ac506920f8c92c41698c6e4c8a084c067060608ec05a83eb07a2111447f8827226a0794025810902d20d32222c3191582149c38f8763273e13d21e8c06707d608ec5ec804b07a10f8e41391350caa02ec084c6350a4e1c7c256850480cf019c5c38b9915a24d2405a8b5f011e389c5ec88351c0a2dd4352804b02662e9ca088bd080cf4d2405a8319088a04241a4806716ae2db437886370d4a1c3c9918b930efe2e6a1a4cb5516d6)) (q (ReplayFast.packedGroup 6 0x218c0ec813b0d52078416f86ab0b6608d20f0c2df0c86078435542df872a157c31c869905be483a18fc6d10d321a1c197869901ba01ec14486092906064418f86a90c850bf630483e7104e0bf218fc3e70c12235440c82fd8d5e02b206ec60907ce1a1c214948305121a7439e85b91de6040403b910d104e157c89a842f0f4a0ee49a0838b03b101ee1f386990d0e10a4a41828907860fc4320846b00ee0e542e486390abe01ec355935d063e209c09d913510c6076c05d82df0f7e13942ce85fb01b90b7e3c882fc80f7172403d80390f9203f416f446b87ce11ac15b86aa88d70a2430483e70d321a1c214948301b20cbe197855e81b3187c2e783c3094e1494217819102e2136426f808125b651cc23580ad104e44d40ec813b0f3e0364281875d0d7636ea0b8c6f5013a46bc0b843f18d321a1c21494830d8a1b4403b8639046a16cc355861f00f60fc43e384ed07951b462d682348d8b0a241e1860907ce190c44288d502762064a49935d01f24f1435546c1851210cc34c83c325220f5c19682631c1a157a2dcc5b904691ad634c828906524ef41e18a71085e157c1138e0c8d5f1f5c0a746ab8fae2d1234cc7d716111a5e3108e3c85830a9c061842905811a562d786270e891a2612a882e8d0b1f2c34646838602457a1fbc3f70752245a17ec39f05f919e618387648cdf1f5c64c45ef87fe07ec1d683428bbf0c4412a81fb073e504a0dcc42503710d961d68364846316bc11845c385ba170a108c211203d170e0fd825508460c441cf93a70f96504a197c39f065d05562d681548b6f04fc0a084a28b171f5c5f945838b4a13da191c429034e076419194988b031f5c608457d8fae313a2bcc5bd08d215a41cf80e9065e2e8a2b5c7d717210cbe214832e83331f5c0cc45638fae2da20aac60b02a9153e0fc92f9276209e215bc5a70a5a0ada2a3c7d719ba44dc69941cd8bca07320ccc19917fd0bee2bc82fb0f1d10862108cdd084634ca23ac311073e11d22a1c6d50d0511d621284748a7318142e144ed8a4a150a26bc4230cdd1356308929c859f3b4c16744738b4a11ca141c005050505b6307816c82a3107c0a842ed8aea0bb208bc40f022d0c5e0b58cc682630ca409841d786520c5a0bdc17b03ad12a60d684d688db10542c0445387860682108c211262e4c040144439a62a1f121abd31703450cf698a9372863f18aca4b935c854b0f0c7af416587fe07ec15240c782ca09da039c53308d601cc29280c6854b0e7c19e4151885a10a466e411382a2044a0ccc1fb1815056e1dd815b033d055e2e7811f0c4248042b5878728dd053e3398b3c8247048c236802881ef046c0cd40e582ae0eec152811b033100360e4800d029e0c7c072400d88720d5c0f1810f001a17bc07b42a5a27e055c152435f917602b21a9c1fb04c909d62548c6a843f079406841ed88a637c20b3c11d082606ac18e843502ce24f200ec3c1023a529c953904b003a07b49b5412789da32ca05bc7a5016d045633c8bef1879038608a80e1065204c49998160822b0d4c0708329266604c2070c53901c2075c194813107d60582070c539065204c41f581610a720ca409880e10b720fac289410b8fc2177a070c539043e1f8419481310c7e16dc1f58397254a03e424281150c5606a42ef82750c1214b4093842d084a042c69988b90fea24d41da80e1115e235c252835f0a9e190c04e846109a9045608a87e10c560fac2bf8425027a12d61d3876c843f14e4194813107d6087c31586770b6a144c14482618a32138a10fc5b70a720ca409883eb0909042e20981ab1a6635b41da811501c210d425a8d7304c204fc08586af043e1e44322453b97e62bd49ee8c428a730ca4098855308164e9210ec405043a522a289c7e10a8d138e29d8664896b0c7428984a9800a0d620b0c7d70d2903860b087890f0a03843a7804f00e612a2220c5af0881059e0b380e08883169c2d68bc68553443c2be900c82630c5c0b580d10aba102c2209341055211a42de84b5107221449a383050fae2b6c0988b908977198c32f87a6896b376c1538aca88831574205934101a215740eb816b062e1ad42ba8173077e12d42928f2f088201a42af4441827e110225ac1d70d6a15d40b983bf0946050429284a31e5e1102251c7d718ad0d9e07c9498824f1bdc41b8825106a22bc47587910aea18fc09393d707361de41afc5d30f7d0c5e03b82ed8b060bb425a80d102d60c5c10084bb06ce0d7c1b6c7d716010d7e100862b1d2620d440c87d70ce6195c1af4367862e08042588075077a172429c8e37016a10a431581a904aa1c4c1f3809911fe1014413913503b6076405d813b026a157c437836706da03642518fa0862f12c403a82010a921f5c5f98af518860b8418b44bb840212c42a48074896b0bb40b584b504020d1438982c6896b034423343778d0a4a9c22d42ed86ee0bb42c1816b01a212d410084bb0a9213263eb8457985218ac59e8457196512ee10083bd254e172427144b58d0a080431592a7068a3a4c163883510324f8422dc7dd09690dde17685830ac601d40b580d1097601d42538525040210a431581a9081613241df8e370b1602ec0ed883510321f5c5a28b0115b6116c12a840715d61fa4311830f07961c6c1bb804f289a0d621e5c4a70a4a18e41e5458b9c6e149431c8ebf23f2) (ReplayFast.packedGroup 6 0x19e31380830c86169c2fa40358fc215fa00cc0ad0aba02b40468011003219b420a86970142207c195830104b6047c2e786210652144c0ab82450b5a14cc29a856f00ce13bc96391bd045e088c04d40198022006405685b503f60ca42e78035015a144c2d6902281ef1f5c65540eb8fae34fa056c011047602363f0808d01d619dc30482890cda02b41e4801081d74ccc008408d802200640758677051216d49f0881911aa182404640eb81ba03aa001c9530e3e3f0c29284a70eca1b8c37c91bf000604bc27d40eb8022006600c807681bb189c03d80dd02f61a9c34e85630ad6145427185ad0b21037600880a3860610c438f85250896499434083d90cd6388a042c627167a2c040aa823480f7110c008c07b0022037203dc7e101460044042866d0c4e01ec304912f0ac214548bd810b0efe169c296864311aa22bc2a684630a25028e00880850cda01ec33b8609014602b62b084d11032235404640a3810a004430486770cda0adc08580850dfa19b4008807b0db2020428980a3015902160088487002216d4008808501bb08c40b040858fc21f5c04240d981d6056407b408584aa01ec17083ff002218240428d670a2a024c389820d0de2317405d93e90842165469940858022021406c820918b90366304807b002206a40a882a7106a44d42a388d3072a01dc046c0830a25021600885b5002219dc12a807b05c20ffc30583d327b90046042801102f616ec1e18329011a103c9aa830526823f2432c833701b90236042801102f616ec03d808d0be215b406c866d032203746ed839f106a03a440c84d119d10366042856d002205ec2dd83c30c1201ec19480b50cb207ec9ee808f01b220ac03b885d072a172406e8165073e1de421c8f9a81bb1f5c66a40d9810a0362051c8bb01050216008817b00f60ca404280dd081e006c7e480fd0ad64e6c13180a281fb03740f5808481bb021400d8011010a05ec03d808d0d4e158c2688e7304c102364f780dd00ed0216008817b06520214182866d03224d542bc4085802205ec1948085011a15ac1e193bd14e210bc1138e0d0cdd0236008817b00f60234353871308d10236042840f00f6004419483c3277a29c42178fc9044e023426984a2811b06a438987d707fe170c6a24085802201ec04682e1010a01dc03a807b00220234170808500ee02d41e183950bf203f42518115042a0e7c7d040fd8e261322046c67f0fae0a9c41a881928fa115a042c60907fe0954042858b022a1b349ee408583da1c4c35f401181fa021432c80fd010a01ec00880690b75004607e81fb065200442078623011a0f0c538930d203e089c8cc40fda25e0042042c01101e20212051c4d300d216f2042c01100f6021403b80a301fa01ec00880a300d2095417083ff08d206a421482a70186170c2de842f07721e9414640a3839245ac0518153054902163eb807b002207840348084811b47ec98b81ce810b11a42b5899f035237c421480c307fe0b8412a81fb0c1220d441c82c110821fa4169885104ca0c4c18a86db0dde0acc042808d040507862078329078629c49a081999f92089c33e40118022084403b819900f627bc0f041998022084403b89ef0cda01ec16f89ef0331098620082d90ad5084600880dd0422158c118c06900f5084600880dd00f608442f185190d2a16ea108c01101ba01ec0cc819104621f5c10842318462166a108c5bd1a7e146434a419984c220b442282f301fb01a42b540dd80f60ca41e1801b252211341eb83f505b608ac13180dd033216041cf833d203d037606e87d70652322466a82b7073e07ec10885d681bb1f5c06e8e0d1931037615f93e0802301ec00880dd0cda03f42b6807b05bf0984416882b108a21743eb8ba31912040404782998d0a17ba07ec1e104c2209c89a82a701f9098630593dd1de615aa06ec0dd0be215b43eb860b174616bc1b240dd80f603740f0c0690ac5037603d83290c1603f439e80dd032215e207ec06908d1037630581ed0e7a15aa008c07b002201dc33680dd0be215b43eb862b072a322466a93e1084a209c40c913511aa07640ed813b017618e475f85e30e2e14e42eb84bd241d03761ca807b01ba162c2c081a908520a9c18888350fae512c5ff40dd872a01ec07e87d70802182c0d381e1104e44d41538c4301ba128a0f0d3dd26ba32e207ec7d70802182c0d3839501fa310c29d8689094503f630f84010c1601ec1538835103224540569493010203e485c877903c10046008856d002203f4305807b081a0c148e386fd07c2178c14c808301020d7a07ec01101b301ec3eb860b19124f8440c88d50106178a008c07b0022182406c858b1be244d446980830fae308206cc60901b21f5c07e81ed056e31d207ec2b71971004603d80110b1637c489a88d30fae18240418c20802301ec305801101b3103418291c70dfa0f8414c8081015a209c40c913511aa0a9c045d3930107189c28c85ad0c8500463eb84010c16069c03d80fd188637c42148835106e206448a8867015a524c040808b0106036464c8149002207865fd87cc81b3310c305862701b103f631381ed18d216b413040dd84aa4cb203dc07b0d82037201cc1ad0c3e0c9401c85310b82142407e88fa80f701ec35a80dd8d3a01bc11a407b8d321a1c214948307ce182406e807b063e01dc33682fd226a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c3719449122644d44318dd31e3e0dea04ec011006a019a01dc20b262a47ec44484bb1f5209047de4011a69e000c008803b062e2c14031c003017900ee008806300760f0c9258003013a020c05e80a2813b000c5888cfd189a34a40618dd3226620e438688511a4e4d5c26b8c8c8077027405683c1254e00ec04280c109fe03aa060c003254e358c32e8c9c815b000c008933a813b000c0318011015a000c5888c4d1a0a0ff491d809c80c74e6c001801100c602b605e808580060142031c0032675004603180110c3a07c2008c00300223c5c0f580628023000c031801101ba030405680f7010a04343ec8da8810b0bac20e87d90006100c6a98da11b52330c188811f010903de056801101ba018c3bf820901d70bac3ec80031b4239a466140dd800600cc008c00300c607ac5928d77085603046978015193a0b8400840c19eca018a056c01500c702b49a48062810b095430986f1012603041bf93070ef2211c2f082590051018e0018085234a018a056c08500c61f7c3ec8c8081171f645a84085a69e000c0318ecb00c6021420183a9013902169a780030066018e9a78003015a100c19480d1081e29c49ab9355277a0f0c9a082db08323f240318085188e31cc61f8c5307c61dfc1cf8e8f0bbd02160d480850006022c3bf8ceb1a8e030c06e408b800603ac061808b01ba351a075c00319a232140a483110f2e0e7c073c16527960dd2045c0030c1e14b40d4862d0806030c06e8c950116095425680c10dc63504311916b24e2020407c8265107e210c43b88b1094a1554230944e810b000c5828b410efe0212045c0030115034600180d11649038610c854c81bb10a40d4840302920c443cb8dd3226620d441c88370fd2214443382ad0199034600190d6819745ec6b440b784aa081a057c5cd269502b69a780748147000c8d4409d85d610747018df0811b000c09c408b83f63252042c00315fa2c6c1ff85de80eb000c8f540678006113a031c003169e31fc67b83491aa6030c23a403f894e478201ac415035623f438f830104b610d41f68683044200fc04d82948033159c03b40038032018c001821f0909006603185530032019c28c80630a25006603180030a1a038403a894d0216028c03180030a1a027403380e1003201dc05b8035084a01d433d866d0b6a1724303808c8033027403180750cf6181c001850d0c56022c04286430b6a234c1809135015e006204ec06300ea19ec30380030a1a019c0b581d7011617b203ac06300ce01d404e83c90b690276033807500c6000c28680e1010a01dc244810b013a028e2d98512813b018c001850d01c21224085860500ea02dc01a84250b9202361e0862b09c6221433b813b023a067a042c0850117018c2d68512810b019c03180030a1a038431584e30cee059c01a8609037101d603180030a1a0384315816b03ae0bb4153913511a601d42da912f09f219dc042810a80eb018c001850d03ae05ac07081ed0af638b433b40678512018e033806300ea1a94233407580ce01d4031834501c2080427c8609000607040b5866d0bfe169c333862480eb019c031834501c218ac163808b08621cdc9de85ff08b61fbc40c88d500e9022e0338063068a038400181d702d607b43898376810b169c332406780c6000c2594063811a0fac0989357000602341f580d10262019c00e867f00c6000c04683eb01a2019c2c5860903ae4f8440c88d50115020e9ab854880cf0214046806301c2102c00183bd24f20bb427a860902d60a9c89a88d303ae019c354808d060a06440318003081603841de927902d60a9c89a88d303ae0bb427a8609010620e442880c30dfa03ac033850b0ec60b9c10a942e810b018c001808d081603841de927902d60a9c89a88d303ae182404180f700c6000c046840b01c20ef493c816b054e20e442880c308520bb40eb81d104ce0b8412a81ed0566084c00e84f5015a169c042823d0b01021621786b302221912031c08d07d604c4031935706d9018e04683eb0262099c2a483e703ae018c3eb808480c7000c04683eb01a21a1c09882670a920f9c20281d708160bb427a86ab0a5a169c304816b0852189c1df8525094e028c6ed81db03b2157c05d813b03761acc0128a132526018c04e926109bd028e29282dd04aa1aac29685a7106a20e441b8819108221443fa948b0102028c2af814909ae0ad419a80bb0e164a1a051c4050a9e06ea046c003014615a4034808c8147000c05180cb08860342065c0030af9028e00180a326ae0462051c0030786099c0518273081e4ef45388389085e0662051c08d0c56000c30593e1104e206489a88d5054e05ac218830307120f5c1ec871f266202ec32a81db084a34040da8077010611fa046c0030aed01ee1ab901e8007000c325834480eb14e4312401580f6043c1658075002a0a1a03dc44701960f7c20a81c707de44a203ac63d0236043c16580c508f5004612a83ff06520c1c10a839f03f6095c74493111d49000e00180110a2500666ed80348023000c036828880070044181807b011a006403b80750c461c7c29280030a6e1a0200cc07b00220c0c0469281081e2f9c2ba81730032028c31f84410ba6166c0bd85b70a4a400c073901481471a743558687098e157a046c07b0022023403b80a300e902b63eb8c2c811b004421891c701b9) (ReplayFast.packedGroup 6 0x218c1b881a910de44d49c481d705562684014400f829a10cc00789ef27da18ec08b81e3005a04ec009803d014e076c0d781130de20df435281d70c5204e2076c3a106221dfc8b040a79f5600f6009814d0616028a009c00f022e27bc034802c801f01dc008939b139637ec00780f3081e03c431e89930026071a007d39b00ee0044219840f007a003c05381cd03c500f603b80112736272c6fd840f007a03b40098209039900f601e94a681e74e6c03b80110866103c007887f24de11440f140efa0a602860c48fe4802710cc5f8801303c500f60508433014e00f403b801124e209342f280f5245a05d40778285250103be219840f035603bc5f881e301e6004c1f985eb24e103be219840f0bca17cc0779270841310cc9188286840f01ac0a940e386220404a13409b81c6130404d420386420f04466406781f2019a100c62f027e0daa04ec09d1625000e0018348805b000c01641f7800607da0f9c003255d07b6001912483d7000c20d41e180062e320efc00312b9076e0018b1a83af000c58241cf800632120e4c003188d070e0018b9e8377000c5a641b980062c920d7c003167106660018cd08327000c607417b800633f20b8c0031a7505be0018d8482d7000c5a0416780062f720b2c0031a8d05860018cea82bf000c6c5415b800631920abc00315e105560018bc082a7000c6ae41518006346209cc003162104c60018baa8247000c68e411f8006341208dc003176d04660018b64822b000c5e5411380062bf2088c0031981043e0018cb4821b000c60e410b80063092084c003180d03f60018c2a81ef000c57340eb8006147a073c00315ad03960018ce481c3000c60040df800633ba06ec0031b3d03360018cf68197000c6c840c1800635f205ec003165d02ce0018d10815f000c66f40ad8006329a04ecd2b0006349c04e8bad015a186405740ad8006349c04e8bad1a3e02b466485d1016502b60288c09015a348c04e8bad1c0a030c41a8839106e206442888670fde323c206930d19fe085417381490f2e0332059c09d175a347c0288c09015a348c3089333191e4f7441391351182376c09d8cff076e0682056c0031a4e02745d68051181218cc2e3864d0c36346c048845519924ccc05a866109c23e4a04ec00300a23024693809d1a3e040c8d98827226a0b344608f491a4604ec67f85c50f4a132c1dc84b8813b000c69380511812172c3b48d1b24b2209c89a82cd11823d24691813b19fe1e9401840518006349c30e933500a1017602e90b880a334ac02887d91a0d01460018051175a34ac2168d230dee20dc3fa8d27081e4d0467f83d11406347a028c0510022348a028c00300a2349a026c7c70f92013203ec3fb10524bb203cd38324b101ce1ea92b280cf18746e040658efe160a02ec3250d3501663cf878e806b000c3ec8108806711cc01981af092a441a019c49f28c5009e008807700a2000c00a935723d5005600880770b9215440018015002201dc013808502720c0407184470b9223f401987af285500ce008807702a60682013c01100ee005422388fd1b72054c2498026802b0054008807700661e9421d805901c61e743d08447225e10540e585c9035604b401a8775064e01742ea847100cd01763ba807d00e500d6008807700661e9422385c904ba054c02e922b0336019401a405d888e004403b825d02a63d7a02cc01100ee19c4028c61d26a500ce00880770b9210540d5807900661dd402c805103e6071c03e85eb09ca057c0c9843b00b900ce0088077088e172420a825d02a6490414084e52252120c0194073a3c60a6c20b40678d1e1eaca1182830d4501761f987710f7d01460ae805d248100d620a81ab0236043c01985fd082d00ce08d810f06350046008800d1f2a00ca00ec011001a00cc164801c8067000c00693cd017a000c00693cd00a100369a7800c804718dc127400d80060044006802307ba4cea011c0030576003600893bf0006004400680350fb200cc011816f0006354c12f8cc28047000c019800d0fb200d400880b318fe354c17c80228067000c019800c806b000c006801101ca1f64014813926ee31fc31780350656330c0fd83f710f644d46f585252576037c81040358006004400687d90052039409c93771b4200d466182f50de2024c0ef402980062d3a006c00300222c9404e8c9d00ce01cc0568d630052000c0398011164a027464e80ad1ac6003462d80031a5e10940a48311193a35dc3cb923b01cd02b60018d2f06221bc40498d770f2e109c91d868d108a21a41ba814925f502a648c885d02c901ce0018067013a32745928011015a358c05480298ef21dfc6b4811f0b9e048c9008073005102a600180a91236211448c88b1013a32740338b25015a358c17883bb0a4a032c23080c1000635a4296860f01c1032e2538623288246b437186c68153000c04e8c9d0022019c59280ad1ac60eec38f80a90183173c0b880c08153000c29286231ad20e3437184d9270a1d7405483808183044c2e7811f0db2056c0e140ad80061bc404980ad12361c541c687791ad2047c6ae80290a22118426288a510921a32056c0930de22114346409d8006004420a80b318b6019c1958d771ac6184c04e8d2f0e3e02b43bf80ca815b000c0a48797062210b418080ad27e248ec371837510da5122056c1490622)) (q (ReplayFast.packedGroup 6 0x3bac658408980b201fe06e93cd184e0f042e8840b1b464d843528011086231b467381cb1c0901668778d6480a34cd46cd4011813a0164931805115b2004457981bb02d22d0c03f8b1d26824fb420680db15fe052c06a94a880ff016493181bb00222bcc0b48b430efe003c574805115b204042048617224604ec1d080ed0622136c42c885f10c6228c896816d1c66036c99a8b510c36109c59d896906ea0dc437286ed097e025c04493330f2615542978b0680b300443528af280a30044579843300a24ee4931405180222bcc0078ae9086606ec9b0816903e210345a1861b15fe4c9c59d401180b22b640dd809d00222ba403f9335263e186c5a18b3b0252014458e407f8376016456c809d00222ba403f80db0116186c30c8b3b168601449da8b1c811706ec02c934d15b1004630e80110311016604e8b5100b2036c03f842d01162ba430b94948117016406d807f0376103c9a08b1d06d2280c5a1405983760164574861d266a06ea02cc059163a04f4212807f020252643188b5080b3022c59381bb0c6601fc194842f16a218c421685c50f4a0ee42a587c30f7e2ba43488101293204ec906805880ff498c03f809d81162c9a03fc12b077e06ec20581d1027602749dc930d0ba20f7c2188b1d16a225c45838631168601fc06d82e50f2e1da459d8b31288e3a9c2d48463266e1fd411689271d0a03a203fc1bb013a17441df81a30376027499a861b1676102c9dc815d07be25c45a193cd15d2185c20493950a1603e409080fb00fe06fc416882b114222c45988463098613142ee87cb0aa901fe0dd93350c362cec2f485e70c66102c9dc83df12e24f3457483e10ba24e541df8081013201fc57f84f31d8646342cc845d0a822cc204ecad902760efc0e881b5013a2d4406d8173118210bc12886c301ae20d49c68779168622bc26a8ae882572d442168631077e06ec0ce8ad9026a230404e883701b61fd40db8ae9271a4cbc217812b0bb22c720dbc1bb293203e40818b430f16172c1ae856f0f7e1f14350918a826b04f409f8b1d026a036a0cecb51085a18c40dd83bf08164ee498693cd0ba20f7c58e8ae9033a25c407c8b432932491499a81290c362cea0dac79116a210b431881bb077e04ec0da93cd0ba22ba4a4c80f9034506d609d81d116a210b431883bf15b2027406d817311d610bc5a1938d01ae0d9c574409d96a2230441a8819085a18c40dd86330b8a152c5749499101e03e45a1878b29350146986842f0d5a0f5c20681b5013a4c9c02841298c6612c42e389ef0a962bcc5748b510c6204a4583933315fe02d4330896903a504a69aa83c30352171c319864d0bce19442588363053e085411c8309206a3834206809d26c20f7c76181b720721f2c81e812920620fa40d141298c1a151429f84b7025106de14585892562422a088c311073e489a074d0c922160ac47eb40c78ba21f12028c0511882031c0889345032a2e3a063c0511882072408880c70aca0392063c11100a2310431b81c9018e327c358864d0ca202ec57f861b0a1632c40ca8091171e4eec1a840c780a231040e48cbd192e044431b864d2646186c65b839d24c6031c5c783c10746198482987d901e9031e1fd8141074a06dc9f140519432014407281c9197a044457f8195171e4d541e180e9192e1ab40e680c7190d07366f881cb906a20641c281a281d332f40ca8b8f198a0f0c074926308160a42074c39f01d1014665e862f1416327c20781cd268233145c78c9703961e5c65b8243072e0142082c5ab020907360088cbc8397103c9a08cc505ae325a0e4c111195217445c7806b15fd071e3bf83110742489a0dbc5ab0b6232920cac06f00d22bda082c3ab020a26f2072cbf500da2b72063c43126c20f5c1ec80c705860b142e8934b0bca17a490d8ebb036a2382063c2ff0ba20d5c9ca83032116031c3df86910c6a4c8c17d40c7832a422a01dc0c70075037e202938b04f9031e181807480f720b4415884510ba031a01dc1d7011a0c1401d840f038e0ae401d840f038e4c340cc81d7011a0c140e7831703f60e7c2078fc90786407a01dc1d7011a0c14031803b039e0c5c0fd81d701c2023c20280df03320e7c07281c30786172403d40e5820206dc07140df872a071a01dc0cd03ae023418281cf00c60c5c0fd80e105b600ec217934107720f5c1ec81c70456185c0e493dd104e20b489a8845118223dc09d80e50a4a1e7c95d854323f900ee0cc8317073e037c0668797084e075c0468305039e07ec070808f0c2e08dc0e1803b0786428c9e381cb21421ea484541cb8786075c04687790efe05840e587570f96424a0e5c3c32801071e0eb80690385062699a80da82eb3dfc7d6818d1f71053630d9384824f0eb409c41178ce6023c61440f5824e1ba493f40f38dd22fda078c6e70dd230f2054c52118d9029e5fe86f1184d00f6319807680330ffc12a82dd03f63d4413b4013801e055c0ed8425035204e420784030026039c01381cb022605ac3bf80a9071a1ba40dd93890bbe075a009c00f02ae00a43188075081e076c09c801302d618841d0813d08060c4421281a924e203e49c481d70b86050c089886510d644bc8e3830510b61fa441d83e107ca0cfc19d81dd0ef207e41578295069a006403b85f70b824c62009c3a108060c44082877f067e2164051813d084a) (ReplayFast.packedGroup 6 0x7ec04d81af014a185403d409b8c7a02fc1678525052e033c95d88df2115025616e842b04aa10cc07081ad074e085404a870b006a036c0a080e91e56026c273816b10ca02ec09c878b10821fa405f840b077e0c3c0d786f104e9026604c84430109026607b8113080a021c0d381d7010a10cc1e184490d4a0f5c09c832d01b1025621583190fa5021e04a8085005203dc04381af0c2a1f5400880fb05b60c14089809904aa1bc410e40fb810a4d540834095820e02141e18157005218c42168087035e03dc0d381d700761f54008838907d6456409c811304fe4c9c04c88ff0de20f3c0b5870f104e20642e78779012a1efc0ed8791073e03ea075d35d22b60e3204ac3d907ae10c4318842d226a24840ec8655027602ec1c98efb2661021e08380f70052021c07e803b26a9021e204861702ae00a4318842d0962069c0ef829f0faa0044042935507864d5c16d811304aa14940848139257607ec80f90210b860c8c10d80eb03b6025404388a9072a036c0a3814482131f54008935526ae044c292825507860a7c2048631085a069c9dc840b0d5a0f840ed8f2f042a40bc08480f923664f3ca4c41098406150c9b9410782ae03dc0738107005203f40848139077e042c0eb803b2399042e1df829f0d5a076c10a83a7027a40bc9d08ff2821318c430b864f292a04ec09e807703b610bc3d2826e820f055c21680288207425c3e5909881fb1f640dc40fb924a219419c40e18c5a0382074c3d1117e3caa070c03501b503768b284da81a310940d4886f04a607f2066c9151082101c3e681ff04f10326016813302ed02ae30d84a708f901ee1ff807b037d029605281af013203da052c093011e042a04fc267022e053a02dc26700b6027c0478c1880b7024404f404d80221f7c3ea8b288093186495e403fa4ba193201cc0392026060c8784039831e06148024035807e00d40078038807f01b40684039813a054a01ad3ed005f000c017802d00d20342017c0d1011a00e40018ed3009a00bc01f81c301c206640e38160805f00d4292802f086618ec18286fd0156029201fc02f086618ec0f18049009a149401c80d1000618ec0b180cd007e47e40628041270a180c0f6805a80fb01a408a403f81a200bc01c8003009a01f40f681ad0b26032401f40cd809207b4026803901a2000c26c80c98c06016e201805b0efe01a408c811b03c2069c2ef405b82ce03f4087873b02c90126068802f009a01f4292863b035a033429b803f06f213740248ebf0e9a2632024c035000600bc219863b0192078c099805b273e012203ec63b0f8e01f4066c6f90a7a013a03ec5eb086618ec26c8571008247cc89d404d8a4a129c31d81ad05d219d42768297090214140264039806a0344001813100d607da017c0d1006a000c0f293ed005e0424098831702f6047c0748409083a0e9421f807d10fa048c40c8edf00720542017c00327da00d4017802d0232055408d839d0072059a017c00327da079401a80dd01a2100c9f681e5006a0ccc40c887d01f61f6401782eb019903ee10380d0814b078c0b180a481d30c5c175811e8123024404980e481bb03840c983c5044a3832068c085006a04e4201800f01ee069c068811303ca4fb40eb80d98b86076a068c01b00e900d6352803481371b3c26b40978faa0042045c08b056900d60318084805f07ac01a843e8007085c0ac85c913de000c2728729010a27bc0f381590c76000c90785c909ca1ca406c93e5083207cc068806d03ee0434017816e800717240ac93e700064d4c32885e709e651da001d3e713de000c27984fd0ce21ebc0f389ef013619e2001c5c903ce0e0c1dd89ef010a07cc0468097060e40b406887d9000502763ec80ca81374f9c9f283df0c7617240ac84cb0136085c04b84f309fa1d7436a87af0f6a12bc0964097a7ca0f949f3863b0b920564265809b248251dca2a87af0f56179c09684a909560812045c7cf041d02261a082a280ff433c810405987aa3b8a028cff902fa3f8a01ec44502fa062c7fb400980124e82006c0dd001a00b48778d651b460144205803d1b360164636842d2682350c3cb8635264623ac6cb4059a1de35943528050807b01448778d65007a1a94636403d9b4601646a18427007a03743198051001a00b4318813d0a96309c1b794991b2e03e430c878b2271016601e80511b4643bc6b2800d005a0ec49f68c6d085a18c49cd87a5184e00943df813b0f1652640818d9680a30374006802d00a243bc6b2813b224631b409f8d9b0c6604f46a185c507721e943e1803109ca167414087bf0d2217eca1e40519b4601646368631085a498c8778d65001a00b406e807f0c9e309c20788c1106e219c0288da321de3594006802d0cd24d046a1407f9b4618c4216800d005a037430e8619184e1b2ca4c4059a4c603748778d65001e309c31b800d005a0ccc41588b12646365c3bf816d0222366c9f68d42807b171406e400d80b2003403f9262801b0ca401e80dd1aca0ca40448d43268a10bc1db8c6d0ba24d549b0939b05b600442068da3184e32c433080b5085a185c006808f1f26086c1ab826b1f0d02261cf800c807b498c1d4800d811203740458c27037a003401e408b81ba01641e180891406498c2018d97020e4d743bf8fdd105620c4088885d123e350c1a1838d268207e4371840d092e))) (q (q (ReplayFast.packedGroup 6 0x9c01d86910dae19ac9a585e5127100ee00083c3000e00ec8ac930100b2016c05a8f911f1a09247c3405981aa006201dc01901aa0f0c00c85d11222009c0009355000e18d4991864d12720c2470785e70bd217ac34f840d26c20164a1481370345009e9be8018800300649ca8527003217441e183db07861e14356803b002a01ec1a58797000202c4013403b8f124ee43568431003217441e18633266a179c11c8027007e4b643e140278f524dca00cc007010e02f400c8dd7105a211404781f7080a4d541a9803a8033009c0564007812602f4046809b000e188c93880f922d20204049912f015a07dc207823b268202bc03d839f0622006204ec099003e054a04dc09902a6024e06a800680fb1f546af400780fa4d2403e8007166218d403481bd179901f604c8153013602bc01d800f02b6103c03a80c1017a024c056802700f9024e0fb8403017a02640a9843101261bc41c48be724f2045403d839b06221a34068883e813702640a9800f02b601d406080bd01360c1404e409b817a02640a9800f02b6030404d809d815a145c065409b8132054c007815b081e009c08a80bd018607dc214809902a62f9c03d813d03aa20dc4338142800f07d404c90a70c3a028c1ea9129261e0f849a5800f086202742268007016e026c14a92df0e7e1ce482240078e4e001c3dc834e816f411c3a187b920fd028e393861d269606ac859840f001e4cbc989938d0896065c04e93331c2a09ec330809b1cf20d1c2e59442813b0b6c040809d0faa3604599846518d102763ea8ce281371b9c3748ca281331f6404c87d9002a03fc04e409581aa00b2029c7bf0ae61f0a00ec0f9265e069200ac09b010e014c00a83971a290056065809b010e014c2e580150aca31a200ac01d179e028c6b083ab0fbe364c00e8bcf1b1e520489a887b083e032c04d808700a6172c32885291666360400a8094814700745e78d8f027e032c04d808708061874938939b01f201ec21283a10622376c41a883710b6219c19d806784660dc2029c09b010e00745e78d8f019636240518d6100ce3454082805280cf363c00e8bcf0136021c6c480a31ac20ff4307852d0b56032c30e841300ce0c741da822918d21f7c0d4862f2902364c41a88af122a21cc25280b701f24a541ad92f90ef21f342a686e3096e360429484de816f16ac1d789bc80cf16ac065806700a731a43ef8053051d019e03d83a50282032c317806711dd028e6c7801d179e026c04385ab019618740079271273631a407c807b18c618bc21284b4813700745e78d8f013635840518d15077e1a94634813f014b1ab403d81731db5028e065861708120ccc413882d105644d442288b102da36240b485cb18d218bc09f8ddb03b21cf403d83cd19c60ee48ac8b331956012c3b48d93047e360204dc01d179e363c0658b330fbe364c04d8d15066620ac458816d0096362204dc7df1b26102404d8d8925d2209c416882b103244d442288b110fa520426a8c690ef21f2c051807b00e232ac17a808f04fa0ebc1e683f8814705041d282a08137012c065401d803a032c2e8937b101502663ef8d9280a7149c6c9401d9b1e032c0298c690ba20f0c04c8d93003a021c59981cd19c610c48ac93b919563a8468a4099a6fa032a029c0cb001e10cc0438053238e010c65588a7277236046c493271a29014e21980531b262ccc065934500f6003c0438cab011e0bdc04c81e519c5026637486170812069c2118255016e0b8c06f877906620c3c07c8d1508160ef41ad409587f21f646554015883e12c41fe843d002a01dc01686f7226a21ec04a83af122d02563ec8b3280f3355c03c8c58807b00f4016405b80b623c2043c08716ba01a45704087984204343ea937d183d00569e6801480f701ec6068d3f012a4d240b8407b962e05c430b8087199e01ec6498dd7011e0b8412a8827043a44d437486f11a7a34d40218c511c0a34fa03dc087199e05c403d8d2d162e34fc04c8c511c0a11543ea88351a6a34f440c86fd099e195a04cc01b012b1f5469e4087810e34f43ea8d3e810f01ec696817107d60c0c69f8cfb26aa2ec41998827226a021c64980951a6a010c6288655118202ec4a98c62812b05c4993804b1a6d021e0b8807b073234b203dc7d91a7d018e0d981a52365004e009803480bf018c01a404f863a10bc280402780be01ec013804f023a0ef49dc83df08d901ee01a805fa6ae0232027c0350a3a009a01ac0a3006a021c00d8084806b01d401480fd013200a40738087086600d43c8804f0d5a04e4089812703f60ee49a0844d07ae0c0c1c883932622017c484909e809f021c352808702260264014803503b61e5c06d863b084e03dc07386170f2210cc20281a70272040418883a103f6038c42c885f10ba078c431886f225a246409d837104a609540df821303ae00ec052826904da0b449c480ed0f9a1c741eb816b0ef212bc6d3804f020500d604384330226026401480e101ce03dc01a81d700760fac09c926503b60e841888427080a07ec07188592712248443183d90fa64c741b9403582260264014842b04aa021c07080e701ee10140d382dd012a076c01a87d3124a216c30b86ad0272040416987cb0bdd00d607b81a7010e044c202809901ce00a404a81db07720b7438586ad010e00d404c80e7022603dc09c81270202) (ReplayFast.packedGroup 6 0x3ee40c38fac8097012c027800c8103172c3e2407d800200ec82d407ba0c6000483d4051805e01d48ce9120806b41bc02880350b1a41a2039c07321e501e6830803320d501d60228043221101ce02290ec80e3029c07286eb01e501be3d2864480db0ed43c5943e80d70254001c0530005019e30d81ee80cb17241774063a0aa060c7fe405f80a6000c06a80530006149c0298003272a003c016405b855243f2000c4990001016624d800080a701b4000404f8a220002025c51b0001011624a800080871274000403f8b62000201ec491000100ee2478000806b1234000403389160002018c4a1000100be24f8000803b19cc00e402b8762013a014c693008900961b087088043410471a401f81e202a200ec09f1965006e0cd803c803300cc00040158a1e0002002c00523124be42668a66802701ac000400f80de0002004c5410001001e2318000800700a407e8007085e000c1d8803508261122003c03500521f640dc800f02ae076c00180750106039c09e83eb03ae0efc22683050226001c42688650115001e0ed802900061f640dc807507d6075c01a808301ce003c0ab813d077e1134182811300260e5c0b583a7042a03a403b8e3704aa101c307841308920f941f083df05b6001c21381ab1082033437881af0c4645ac2a1808104ca07e400487d30e160f2a004c7cf09d200248454013924e24a443388510115001e31880068007000c042400781c2055a001c0352736004a000c0990002358404c800102a6000c2e58099000200640a94003813200040a980190b4a000404c80031ab618b400a8c59000e021c6ac86111642054c3ea8d5f00362ef40218d570b42203c413882b05aa22dc45883d109aa05b4293807b0ef2340c7c780710169006e00080990ba2054a001c0010132005462c8b2102a6001c043800319361f542e28d5f013a355c6eb882d108a0dfc66b80d30619000e04c800102a6171400a8c59000e021c6ac86110faa357c04e800326d2149c5de85e70b1e4fdc03d85571a061dfc06e40158002026400a8d5b013200040a985c500331944293807c802b10b40038087000202646ac801504022ef200ac00101322c8400a88351c0a195466b80bb013200040a985d10faa0c346af4015800202646ac801500f6001c0438b210c2220649ee8c9b000e026400088190a0e10441d98b2102a6021c2e891b30cae03e42d087d5252a357c97c86fd0a52485200ac52d0c62001c043800101322c840e881530f2e376c0a48271106e1c2c3fa858508f207a403c40018036005400c8001000e021c00e80630b96007c92c87691a15007e00d8b0a803b00bc00a80070666021a00dc01b002a001c043865701020074010880f165a49646eb8d7b194a1f5400f8d868043001c04380150cae0204000802d178e2b3c3f78b850faa2f3400fc2bd060a1bf4039401d80022f3c00d8007010e00544078d8880371ab400c931f00321864205878b077e172c3e287bf0d721e9c190877306b21da41aa4015805e006400d882b1162209c89a8001000e021c00f8575002a008462584090866448c0b4813b003a04cc68682a109aa0e6c3e58449014210349cf82471fb5008600f83bf0d4a15d400086ad24ea029200fc01b0042007c68786a50055007e00f801b00d22c2a00fc019105a21143528e3700b6007c1f58c5f188a2bb41bf8c3b060a149c04440218032006c41688a1104e44d400381d100561714010807b1e9210948d3813d166634540ea85db0186338c3b483eb038236046c98673071d008600c85c507721e943e187bf0d2200c48988021004a1af472483030dad00c63d280190036209c89a8d15118204ec018803a80570004687840b077e4d0463180a48037209c89a801b0056012c0298015007e363200ac2cd0029014e0008386809700640158001000e021c025802d17922dcc30d863702d219340328bc6809700ac0258015105622c400d801902d200ac03b87d502da361a025c02b0036319c01fc7d5002900ae025807b003218cc00d8007010e1004194882b10ba00042e28053005a04041d080e303f2016402d84330d6205a499a8651026600ac7ee84f3248e00fc2958a0480b7319c3ea8c6880b320ac42e8007010e100407183a10622209c431813d084a019a029cdab0031012e00c801b065217141dc87a50f861efc348931f05f500be00c80010129006e0178019065220ac4588001003a012c00d8007010e185c0168bc7179214a43bf80eb0a5a13dc37185550b4a118490a401b803600641dc83290002001c099801d075a3f72025c3290002001c0998019003a006c0c883b9003e1714016805b016a3df40c78f7a807718cc1dc85c50f4a167414084e50bf6014a00dc01b00f60064413913500b2012c01d405980f60c440008007010e07149c7403b803235ec021801f18c2376c6c1401b800e021c30b807b06220004258802d07424e3c00084b1005a209c89a8007010e00bc6c48f4918c2006c39d8194805f012c00cc001000e045401780b301960164413803b226a218c03d8f490cd2006202cc007010e00bc05980010666045201dc075032202f401780b3015a001c043808f105621744168845000204540808298805f001c02f4027a85250b200cc15f005e056a000c0190ba24e549aa83c300021efc3e2875b0a55000600080190ba2)) (q (ReplayFast.packedGroup 5 0x31493440098096022400d83c30f86031c0d181a107d2494c004401b8036017c1e1806d00fa1b5a00dc6bb003651d4229401b80be027c00d83c300da4b6400d80c10bce017c04f84592555006e1e1809f0342068c069801b0f861f9c01c401b813e06840ae805b014a026c29880d500ad005e05e9075007641a2006c0cf0019004e04f80188017012c04b40078266470c2058f26800b0044373808680030004002906b007a41fa002c005000201e2002c005249202343dc80ef00d5001683b803b20d60006002800100b241fa000c001000a1184005809d000e004c016808d0129001e00b84f100020014230800b010e001c04e80ad015e481c04687b90f5a2d14035879b00c5000600b80050126000483b4017800a0114838400b811e02649c240059cee001400d800b0112026406684a7013a023c1e38587002d002e002800b00373d747948693025d002e73b800b09d6418400d8029009202c48ce800f0f7500a68c4802e8017002c8828075000a4444903900f011a00b40c187b900e5002e04e80051cee00a400580490fce467488f804300a200d4032400b9cee0bbc005809b223e18040218559224100a68c48029005f23840058036805317a400284810052523c05192e700ca46747f8817d203100a673b80290116447a014d19d0052017200dc181013a13ac2ad400f813213ac92980490fce006a002d061001e00c43648041000a238421b4005806200bc020911d1cee0294002824b216101060598064802f02040558041231a198c32f801708bd019601680a100c9035e06b80590062417206bd0750002417a05ec031007a419a03ec65f0d6e02f404e8095013611bc03e40d583620a72069c09f0111034622c806d0525033e3ef87d51acd01b6348868f0f7d000e0368002819b053400140c7818e000a033c067000501260248002815702ac00140cb8c92000a061c169000503069a980028047008c00140bf8a96000a05ec1e9000502ee4a48002816f224400140b381aa000a058d4ad000502be9918002815b4d2c00140a98ca6000a053d1d7000502963198002814716fc00140a18b9a000a04fc5c70005027631a80028137186400140998a46000a04bc6510005025632680028127191c001408f8c36000a046c5d10005022e021912081131da400140818b46000a02dc0030bd617cc326804b8006174401fc00f00d500e62cb80088067237c2cf803900ee00fc019805a802b012c00a808680fb01f4833803320b9002e46f800b24e5005600a804b002101b61dc85cb02d21e2c06b806d04a202043d189c70dad021e59e805f012d0216293800281071f54006404f9f0a) (q (ReplayFast.packedGroup 4 0x1c352917d01a21174019400b809605dc00640058166003c01440038096000c3d287c300da1efc02f80210dae1aec05b82fa8007012c044800300be0012001c09d0026000c006804b017e002405a895b22b200ac013817e800b50cc04e80130006003402580bf002a03e403b86610022013c00280f500e2007c16688351032497c0054015813a004c001800d009602fc03b8661002205d400f813f1f063dd40c68f808027027402580bf0012004c06186a50191004600e80150046004200ac0910105000e025800d02ee02740048361009602fc01280b900be000a007c001009646740c087c48003012c000800f002d004e0258066801f004c00780150096027404c82ef0136025200ac04b0112012c0008019001e0bbc04e80ca8027012c00080d6801f00fc000804b0112003c02f801512ae490c009801b00fd003e0258089000202940149189001e02bc0c0400f92ae490c02587bb1c56015400740298096035a000c7b500be012c044940300020274057919d0f9601ea006c00900d5001e97c9157000d002e005808500520032010c40b077e10bc18e87a50cb601bc0108cac805300240168069010d008e3ea801c8037012c95a804714261a8423b83c1251a1044054812501761a2c29a9379033e0184025805f02f2029c01180a923ce) (ReplayFast.packedGroup 1 0x29800100be0132000c001013a02bc04e800d0006012c05f8009000a017c0058133224e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30501 : (runProg 6 (evenMask 217) (s30501,get4 s30501 0) p30501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h4 h16 h20 h62 h64 h72 h80 h84 h100 h103 h124 h126 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7321,(R u1 Z5 1)⟩,⟨Z926,Z4314,Z926,Z926⟩,⟨(R u29 Z1506 29),Z5110,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2328 109),Z6132,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z247,Z3632,(R (R Z7475 u16 16) u80 80),Z247⟩,⟨Z1121,(R (R Z4586 u100 100) u127 127),Z1121,Z1121⟩,⟨(R u103 Z1808 103),(R Z5309 u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z471,Z3848,Z7741,Z471⟩,⟨Z1231,(R (R Z4812 u72 72) u127 127),Z1231,Z1231⟩,⟨(R u103 Z2025 103),(R Z5597 u127 127),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2782 u126 126),Z6500,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z569,Z4074,Z569,Z569⟩,⟨Z1391,Z4952,Z1391,Z1391⟩,⟨Z2211,(R (R Z5760 u100 100) u127 127),Z2211,Z2211⟩,⟨(R Z2970 u60 60),Z6921,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R (R Z7403 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z980,Z4402,Z980,Z980⟩,⟨(R u29 Z1557 29),(R (R Z5156 u100 100) u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2362 109),Z6198,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z281,Z3675,Z7519,Z281⟩,⟨Z1149,(R Z4670 u127 127),Z1149,Z1149⟩,⟨(R u4 Z1838 4),(R Z5463 u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2558 113),Z6386,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3880,Z7818,Z499⟩,⟨(R u93 Z1287 93),(R (R Z4849 u72 72) u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u39 39),Z5638,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2829 103),Z6544,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R Z4118 u127 127),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨Z1416,Z4975,Z1416,Z1416⟩,⟨Z2240,(R Z5810 u127 127),Z2240,Z2240⟩,⟨(R u124 Z3033 124),Z6960,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,(R (R Z7426 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 (R u4 Z999 4) 20),(R Z4467 u127 127),(R u20 (R u4 Z999 4) 20),(R u20 (R u4 Z999 4) 20)⟩,⟨Z1637,Z5218,Z1637,Z1637⟩,⟨(R u64 Z2452 64),Z6258,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z306,Z3726,Z7582,Z306⟩,⟨Z1179,(R Z4733 u72 72),Z1179,Z1179⟩,⟨Z1945,Z5499,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z522,(R Z3998 u72 72),Z522,Z522⟩,⟨Z1332,(R Z4884 u72 72),Z1332,Z1332⟩,⟨Z2145,Z5675,Z2145,Z2145⟩,⟨Z2856,Z6586,Z2856,Z2856⟩⟩,⟨⟨Z714,(R Z4152 u100 100),Z714,Z714⟩,⟨(R u124 Z1455 124),Z5007,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2271 124),Z6046,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3102 124),Z7057,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3570,(R (R Z7448 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z4531,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1712,(R Z5270 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z363,Z3774,Z7646,Z363⟩,⟨Z1204,(R (R Z4758 u72 72) u100 100),Z1204,Z1204⟩,⟨Z1972,(R Z5547 u100 100),Z1972,Z1972⟩,⟨Z2731,Z6464,Z2731,Z2731⟩⟩,⟨⟨Z550,(R Z4031 u72 72),Z550,Z550⟩,⟨Z1359,Z4914,Z1359,Z1359⟩,⟨Z2177,(R (R Z5716 u100 100) u127 127),Z2177,Z2177⟩,⟨Z2889,Z6660,Z2889,Z2889⟩⟩,⟨⟨(R Z772 u80 80),Z4203,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1490 93),Z5042,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2310 45),Z6084,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R (R Z7195 u16 16) u80 80),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7349,(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R Z4332 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5123,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6152,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z256,Z3639,(R (R Z7486 u16 16) u80 80),Z256⟩,⟨Z1133,Z4595,Z1133,Z1133⟩,⟨Z1821,(R Z5430 u127 127),Z1821,Z1821⟩,⟨(R u49 Z2530 49),Z6353,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z482,Z3854,Z7749,Z482⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4825 u72 72) u127 127),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 Z2029 103),(R Z5607 u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2786 u126 126),Z6512,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u4 Z579 4),(R Z4082 u100 100),(R u4 Z579 4),(R u4 Z579 4)⟩,⟨Z1400,Z4959,Z1400,Z1400⟩,⟨Z2220,(R (R Z5773 u100 100) u127 127),Z2220,Z2220⟩,⟨(R u124 Z2987 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨Z35,Z3452,(R (R Z7408 u16 16) u80 80),Z35⟩,⟨(R Z985 u84 84),(R Z4419 u127 127),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1567 29),(R Z5164 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z6212,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z291,Z3690,Z7526,Z291⟩,⟨Z1158,(R Z4690 u127 127),Z1158,Z1158⟩,⟨(R u109 Z1905 109),(R Z5469 u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2577 49),Z6404,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z503,Z3884,Z503,Z503⟩,⟨Z1307,(R (R Z4858 u72 72) u127 127),Z1307,Z1307⟩,⟨Z2070,(R Z5646 u127 127),Z2070,Z2070⟩,⟨Z2841,Z6552,Z2841,Z2841⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4123,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1424 20),Z4985,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2244,(R Z5846 u127 127),Z2244,Z2244⟩,⟨(R u124 Z3080 124),Z6969,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3534,(R (R Z7430 u16 16) u80 80),(R Z87 u68 68)⟩,⟨(R u20 Z1004 20),Z4487,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5234 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2482 u128 128),Z6270,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u103 Z341 103),Z3737,Z7590,(R u103 Z341 103)⟩,⟨Z1184,(R Z4738 u72 72),Z1184,Z1184⟩,⟨Z1949,Z5517,Z1949,Z1949⟩,⟨Z2628,Z6436,Z2628,Z2628⟩⟩,⟨⟨Z531,(R Z4008 u72 72),Z531,Z531⟩,⟨Z1341,(R Z4890 u72 72),Z1341,Z1341⟩,⟨Z2154,Z5689,Z2154,Z2154⟩,⟨Z2867,Z6610,Z2867,Z2867⟩⟩,⟨⟨(R Z719 u80 80),Z4163,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1471 29),(R Z5015 u100 100),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2278 124),Z6056,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7070 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),Z3577,(R (R Z7455 u16 16) u80 80),(R u20 (R u4 Z158 4) 20)⟩,⟨Z1098,Z4539,Z1098,Z1098⟩,⟨Z1736,(R (R Z5276 u100 100) u127 127),Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,Z7667,(R Z377 u16 16)⟩,⟨(R u20 Z1208 20),(R Z4764 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1976,(R Z5558 u127 127),Z1976,Z1976⟩,⟨(R u62 Z2749 62),Z6472,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z556,(R Z4036 u72 72),Z556,Z556⟩,⟨Z1368,(R Z4920 u127 127),Z1368,Z1368⟩,⟨Z2183,Z5733,Z2183,Z2183⟩,⟨Z2893,Z6676,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4215 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5050 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,(R (R Z7200 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7362,(R u65 Z22 65)⟩,⟨Z934,Z4342,Z934,Z934⟩,⟨(R u93 Z1531 93),(R Z5137 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2336 45),Z6170,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z262,Z3645,Z7495,Z262⟩,⟨Z1140,Z4608,Z1140,Z1140⟩,⟨(R u4 Z1828 4),(R Z5442 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2550 113),Z6358,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z488,Z3868,Z7754,Z488⟩,⟨(R u29 Z1255 29),(R Z4833 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2043,(R Z5612 u100 100),Z2043,Z2043⟩,⟨Z2805,Z6524,Z2805,Z2805⟩⟩,⟨⟨(R Z588 u16 16),Z4088,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1408,(R Z4965 u127 127),Z1408,Z1408⟩,⟨Z2229,(R (R Z5782 u100 100) u127 127),Z2229,Z2229⟩,⟨Z2999,(R (R Z6940 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3458,(R (R Z7413 u16 16) u80 80),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 Z991 20),Z4427,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1581 93),Z5179,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3710,Z7547,(R Z295 u72 72)⟩,⟨Z1167,Z4695,Z1167,Z1167⟩,⟨Z1924,Z5477,Z1924,Z1924⟩,⟨(R u49 Z2587 49),Z6412,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z507,(R Z3978 u72 72),Z507,Z507⟩,⟨Z1317,(R (R Z4864 u72 72) u100 100),Z1317,Z1317⟩,⟨(R u109 Z2110 109),Z5659,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2845 64),Z6560,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4134,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1440,(R Z4992 u100 100),Z1440,Z1440⟩,⟨Z2251,(R Z5859 u127 127),Z2251,Z2251⟩,⟨(R u124 Z3088 124),Z6995,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R (R Z7438 u16 16) u80 80),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u20 (R u4 Z1009 4) 20),(R Z4511 u127 127),(R u20 (R u4 Z1009 4) 20),(R u20 (R u4 Z1009 4) 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R Z6293 u16 16) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,Z7612,(R u103 Z345 103)⟩,⟨Z1196,(R Z4742 u72 72),Z1196,Z1196⟩,⟨Z1956,Z5527,Z1956,Z1956⟩,⟨(R Z2649 u60 60),Z6444,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z541,(R Z4016 u72 72),Z541,Z541⟩,⟨Z1348,(R (R Z4900 u72 72) u127 127),Z1348,Z1348⟩,⟨Z2159,Z5698,Z2159,Z2159⟩,⟨Z2873,Z6638,Z2873,Z2873⟩⟩,⟨⟨Z724,Z4175,Z724,Z724⟩,⟨(R u29 Z1478 29),Z5022,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 Z2287 124),Z6064,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 Z3217 64),Z7095,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u4 Z163 4),Z3591,(R (R Z7463 u16 16) u80 80),(R u4 Z163 4)⟩,⟨Z1108,(R Z4553 u100 100),Z1108,Z1108⟩,⟨(R Z1760 u100 100),Z5292,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2515 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3816,Z7698,(R u65 Z441 65)⟩,⟨(R u20 Z1213 20),(R Z4779 u72 72),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2009 103),Z5573,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u62 Z2754 62),Z6480,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z560,Z4050,Z560,Z560⟩,⟨Z1381,Z4925,Z1381,Z1381⟩,⟨Z2187,Z5739,Z2187,Z2187⟩,⟨(R u113 Z2928 113),Z6889,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4231,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1498 93),Z5068,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3327,Z7278,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,Z7383,(R u65 Z26 65)⟩,⟨(R u20 Z943 20),Z4354,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1553,(R Z5148 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6186,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z267,Z3656,Z7509,Z267⟩,⟨Z1145,Z4651,Z1145,Z1145⟩,⟨(R u4 Z1833 4),(R Z5453 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2554 113),Z6374,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3876,Z7776,Z495⟩,⟨(R u29 Z1267 29),(R Z4843 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2048,Z5620,Z2048,Z2048⟩,⟨Z2817,Z6536,Z2817,Z2817⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4101,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1412,Z4970,Z1412,Z1412⟩,⟨Z2236,Z5802,Z2236,Z2236⟩,⟨(R Z3020 u60 60),Z6947,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R (R Z7418 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u20 (R u4 Z995 4) 20),Z4442,(R u20 (R u4 Z995 4) 20),(R u20 (R u4 Z995 4) 20)⟩,⟨(R u93 Z1593 93),(R Z5189 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6250,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3718,Z7567,(R Z299 u72 72)⟩,⟨Z1172,(R Z4708 u127 127),Z1172,Z1172⟩,⟨Z1936,(R Z5493 u127 127),Z1936,Z1936⟩,⟨(R u113 Z2603 113),Z6420,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z511,(R Z3984 u72 72),Z511,Z511⟩,⟨Z1327,(R Z4871 u72 72),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z5666 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2851 64),Z6576,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4146,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u124 Z1446 124),Z4998,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2260,Z6034,Z2260,Z2260⟩,⟨(R u124 Z3098 124),Z7017,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R (R Z7442 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u29 Z1057 29),(R Z4516 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5258 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2494 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z356,Z3763,Z7640,Z356⟩,⟨Z1200,(R Z4747 u72 72),Z1200,Z1200⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨Z2681,Z6456,Z2681,Z2681⟩⟩,⟨⟨Z545,(R Z4027 u72 72),Z545,Z545⟩,⟨Z1355,Z4908,Z1355,Z1355⟩,⟨Z2164,(R Z5710 u100 100),Z2164,Z2164⟩,⟨Z2882,Z6648,Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),(R Z4188 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5028 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6076,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z7173 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3613,(R (R Z7470 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1117,(R Z4563 u100 100),Z1117,Z1117⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u113 Z2519 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z459,Z3830,Z7724,Z459⟩,⟨(R u20 Z1218 20),(R Z4804 u72 72),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2016 103),(R Z5583 u127 127),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2772,Z6488,Z2772,Z2772⟩⟩,⟨⟨Z564,Z4062,Z564,Z564⟩,⟨Z1385,Z4931,Z1385,Z1385⟩,⟨Z2198,(R Z5749 u127 127),Z2198,Z2198⟩,⟨Z2946,Z6904,Z2946,Z2946⟩⟩,⟨⟨Z883,Z4240,Z883,Z883⟩,⟨(R u29 Z1502 29),Z5096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6124,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3337,(R (R Z7301 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3355,Z7336,(R u1 Z12 1)⟩,⟨Z927,Z4316,Z927,Z927⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5114 u127 127),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2329,Z6142,Z2329,Z2329⟩⟩,⟨⟨Z249,Z3633,(R (R Z7477 u16 16) u80 80),Z249⟩,⟨Z1122,(R (R Z4587 u100 100) u127 127),Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z5422,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3849,Z7742,Z472⟩,⟨Z1236,(R Z4820 u72 72),Z1236,Z1236⟩,⟨(R u103 Z2026 103),(R Z5598 u100 100),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2783,Z6506,Z2783,Z2783⟩⟩,⟨⟨(R u4 Z573 4),Z4075,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨Z1394,Z4953,Z1394,Z1394⟩,⟨Z2212,(R Z5768 u100 100),Z2212,Z2212⟩,⟨(R u124 Z2975 124),Z6925,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R (R Z7404 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z981,Z4403,Z981,Z981⟩,⟨(R u29 Z1564 29),Z5159,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2364 109),Z6206,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z282,Z3677,Z7520,Z282⟩,⟨Z1152,(R Z4671 u127 127),Z1152,Z1152⟩,⟨Z1839,(R Z5464 u100 100),Z1839,Z1839⟩,⟨Z2574,Z6394,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3881,Z7824,Z500⟩,⟨(R u93 Z1292 93),(R Z4853 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2058 103),Z5639,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2832 103),Z6546,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z4119 u127 127),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R u20 Z1418 20),(R Z4978 u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2241,(R Z5813 u127 127),Z2241,Z2241⟩,⟨(R u124 Z3034 124),Z6961,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3530,(R (R Z7427 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 (R u4 Z1001 4) 20),Z4470,(R u20 (R u4 Z1001 4) 20),(R u20 (R u4 Z1001 4) 20)⟩,⟨Z1643,(R Z5221 u127 127),Z1643,Z1643⟩,⟨(R Z2457 u16 16),Z6260,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z308,Z3729,Z7583,Z308⟩,⟨Z1180,(R Z4734 u72 72),Z1180,Z1180⟩,⟨Z1946,(R Z5502 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z6430,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z524,(R Z4002 u72 72),Z524,Z524⟩,⟨Z1333,(R Z4885 u72 72),Z1333,Z1333⟩,⟨Z2150,Z5676,Z2150,Z2150⟩,⟨(R u64 Z2858 64),Z6592,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z715,Z4154,Z715,Z715⟩,⟨(R u124 Z1458 124),Z5008,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2272,Z6050,Z2272,Z2272⟩,⟨(R (R u124 Z3103 124) u128 128),Z7062,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R (R Z7450 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z4534,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1723,(R Z5271 u100 100),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u4 Z365 4),Z3793,Z7652,(R u4 Z365 4)⟩,⟨Z1205,(R Z4761 u72 72),Z1205,Z1205⟩,⟨Z1973,(R (R Z5550 u100 100) u127 127),Z1973,Z1973⟩,⟨Z2734,Z6466,Z2734,Z2734⟩⟩,⟨⟨Z551,(R Z4032 u72 72),Z551,Z551⟩,⟨Z1360,Z4915,Z1360,Z1360⟩,⟨Z2179,Z5720,Z2179,Z2179⟩,⟨(R Z2890 u128 128),Z6664,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z773 u80 80),Z4206,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1491 93),Z5043,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6086,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3318,(R (R Z7196 u16 16) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7354,(R u65 Z19 65)⟩,⟨(R Z931 u84 84),Z4333,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1527 93),(R Z5126 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2333 45),Z6154,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z258,Z3641,Z7490,Z258⟩,⟨Z1134,Z4599,Z1134,Z1134⟩,⟨(R u4 Z1822 4),Z5434,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2531 49),Z6354,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z483,Z3855,Z7750,Z483⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4828 u72 72) u100 100),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2030,(R Z5608 u100 100),Z2030,Z2030⟩,⟨Z2787,Z6516,Z2787,Z2787⟩⟩,⟨⟨(R u4 Z580 4),(R Z4083 u100 100),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨Z1403,Z4960,Z1403,Z1403⟩,⟨Z2223,(R Z5774 u100 100),Z2223,Z2223⟩,⟨(R u124 Z2988 124),(R (R Z6934 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3454,(R (R Z7409 u16 16) u80 80),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z986 u84 84),(R Z4420 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1568 29),Z5173,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z6218,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z292,Z3691,Z7528,Z292⟩,⟨Z1160,(R Z4691 u127 127),Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z5472 u100 100) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2578 49),Z6406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z504,Z3885,Z504,Z504⟩,⟨Z1309,(R (R Z4859 u72 72) u100 100),Z1309,Z1309⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5649 u127 127),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u64 Z2842 64),Z6554,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4130,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z4986,Z1425,Z1425⟩,⟨Z2246,(R Z5849 u127 127),Z2246,Z2246⟩,⟨(R u124 Z3082 124),Z6974,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3536,(R (R Z7431 u16 16) u80 80),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u20 (R u4 Z1005 4) 20),Z4495,(R u20 (R u4 Z1005 4) 20),(R u20 (R u4 Z1005 4) 20)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5237 u100 100),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2483 u80 80),Z6272,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3738,Z7592,(R u103 Z342 103)⟩,⟨Z1186,(R Z4739 u72 72),Z1186,Z1186⟩,⟨Z1950,(R Z5520 u127 127),Z1950,Z1950⟩,⟨(R u20 Z2638 20),Z6438,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z533,(R (R Z4010 u72 72) u100 100),Z533,Z533⟩,⟨Z1344,(R (R Z4893 u72 72) u127 127),Z1344,Z1344⟩,⟨Z2156,Z5693,Z2156,Z2156⟩,⟨Z2869,Z6630,Z2869,Z2869⟩⟩,⟨⟨(R Z720 u80 80),Z4165,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5016 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2280 124),Z6058,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z7071 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3578,(R (R Z7456 u16 16) u80 80),(R u4 Z159 4)⟩,⟨Z1102,(R Z4550 u127 127),Z1102,Z1102⟩,⟨Z1755,Z5280,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3810,Z7688,(R u1 Z408 1)⟩,⟨Z1209,(R (R Z4767 u72 72) u127 127),Z1209,Z1209⟩,⟨(R u103 Z2004 103),Z5567,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2750,Z6474,Z2750,Z2750⟩⟩,⟨⟨Z557,(R (R Z4046 u72 72) u127 127),Z557,Z557⟩,⟨Z1370,Z4922,Z1370,Z1370⟩,⟨Z2184,Z5734,Z2184,Z2184⟩,⟨(R u49 Z2895 49),Z6680,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4219,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),(R Z5053 u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6102,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3324,Z7217,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z7363,(R u65 Z23 65)⟩,⟨Z936,Z4345,Z936,Z936⟩,⟨(R u93 Z1532 93),(R Z5138 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6178,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z263,Z3647,Z7496,Z263⟩,⟨Z1142,(R Z4618 u127 127),Z1142,Z1142⟩,⟨Z1830,(R Z5444 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2551 113),Z6362,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z489,Z3873,Z7769,Z489⟩,⟨(R u29 Z1260 29),(R Z4834 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2044,(R Z5613 u100 100),Z2044,Z2044⟩,⟨Z2809,Z6526,Z2809,Z2809⟩⟩,⟨⟨Z594,Z4094,Z594,Z594⟩,⟨Z1409,Z4966,Z1409,Z1409⟩,⟨Z2230,(R (R Z5785 u100 100) u127 127),Z2230,Z2230⟩,⟨Z3012,(R (R Z6941 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7415 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u20 (R u4 Z992 4) 20),(R Z4430 u100 100),(R u20 (R u4 Z992 4) 20),(R u20 (R u4 Z992 4) 20)⟩,⟨(R u93 Z1582 93),(R Z5182 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6238,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3713,Z7549,(R Z296 u72 72)⟩,⟨Z1169,Z4696,Z1169,Z1169⟩,⟨Z1925,(R Z5480 u127 127),Z1925,Z1925⟩,⟨(R u49 Z2589 49),Z6414,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z508,(R Z3979 u72 72),Z508,Z508⟩,⟨Z1321,(R (R (R Z4867 u72 72) u100 100) u127 127),Z1321,Z1321⟩,⟨(R u109 Z2115 109),(R Z5662 u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2848 64),Z6562,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,⟨Z1442,Z4993,Z1442,Z1442⟩,⟨Z2253,(R Z5865 u127 127),Z2253,Z2253⟩,⟨(R u124 Z3092 124),Z7001,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R (R Z7439 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1042,(R Z4512 u127 127),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6294 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z346 103),Z3758,Z7613,(R u103 Z346 103)⟩,⟨Z1197,(R Z4744 u72 72),Z1197,Z1197⟩,⟨Z1962,Z5528,Z1962,Z1962⟩,⟨(R u124 Z2659 124),Z6450,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z542,(R Z4022 u72 72),Z542,Z542⟩,⟨Z1350,Z4904,Z1350,Z1350⟩,⟨Z2160,(R Z5701 u127 127),Z2160,Z2160⟩,⟨Z2876,Z6640,Z2876,Z2876⟩⟩,⟨⟨Z741,Z4176,Z741,Z741⟩,⟨(R (R u29 Z1483 29) u61 61),Z5023,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2290 u100 100),Z6066,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3237 u61 61),Z7096,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3593,(R (R Z7466 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1111,(R Z4555 u100 100),Z1111,Z1111⟩,⟨(R Z1761 u100 100),Z5293,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2516 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3818,Z7707,(R u65 Z446 65)⟩,⟨(R u20 Z1214 20),(R Z4780 u72 72),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2010 103),(R Z5576 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2757,Z6482,Z2757,Z2757⟩⟩,⟨⟨Z561,Z4051,Z561,Z561⟩,⟨Z1382,(R Z4927 u100 100),Z1382,Z1382⟩,⟨Z2188,(R Z5742 u127 127),Z2188,Z2188⟩,⟨(R u113 Z2933 113),Z6893,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1499 93),(R Z5072 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3328,(R (R Z7296 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,(R (R Z7398 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z953,Z4356,Z953,Z953⟩,⟨(R u29 Z1554 29),(R Z5150 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6190,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z269,Z3671,Z7516,Z269⟩,⟨Z1146,Z4652,Z1146,Z1146⟩,⟨(R u4 Z1834 4),(R Z5454 u100 100),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2555 113),Z6376,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z496,Z3877,Z7797,Z496⟩,⟨Z1278,(R Z4844 u72 72),Z1278,Z1278⟩,⟨Z2049,Z5621,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z6538,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z4103,(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1413,Z4972,Z1413,Z1413⟩,⟨Z2237,Z5803,Z2237,Z2237⟩,⟨(R Z3023 u60 60),Z6948,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R (R Z7419 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u20 Z996 20),Z4447,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1604 u127 127),(R Z5212 u100 100),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z300,Z3719,Z7570,Z300⟩,⟨Z1173,(R Z4718 u127 127),Z1173,Z1173⟩,⟨Z1937,Z5494,Z1937,Z1937⟩,⟨(R u113 Z2604 113),Z6422,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,(R Z3990 u72 72),Z512,Z512⟩,⟨Z1328,(R Z4872 u72 72),Z1328,Z1328⟩,⟨Z2133,(R Z5667 u100 100),Z2133,Z2133⟩,⟨Z2852,Z6578,Z2852,Z2852⟩⟩,⟨⟨(R Z694 u16 16),Z4147,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1449 124),(R Z5001 u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),Z6038,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7022,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R (R Z7444 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z4519,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),(R (R Z6302 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z357,Z3765,Z7643,Z357⟩,⟨Z1201,(R (R Z4750 u72 72) u127 127),Z1201,Z1201⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z6458,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z546,(R Z4028 u72 72),Z546,Z546⟩,⟨Z1356,Z4909,Z1356,Z1356⟩,⟨Z2170,(R Z5711 u100 100),Z2170,Z2170⟩,⟨Z2885,Z6654,Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),Z4194,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5036,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2303 45),Z6078,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3272 64),(R (R Z7188 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3614,(R (R Z7471 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1118,(R Z4567 u100 100),Z1118,Z1118⟩,⟨(R Z1787 u39 39),(R Z5302 u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z465,Z3842,Z7733,Z465⟩,⟨(R u20 Z1220 20),(R Z4807 u72 72),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u103 Z2021 103),(R Z5588 u100 100),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2773,Z6494,Z2773,Z2773⟩⟩,⟨⟨Z565,Z4066,Z565,Z565⟩,⟨Z1386,Z4932,Z1386,Z1386⟩,⟨Z2199,(R Z5754 u100 100),Z2199,Z2199⟩,⟨(R u62 Z2953 62),Z6906,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4250 u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1503 29),Z5097,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z7302 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3359,Z7344,(R u1 Z14 1)⟩,⟨Z928,Z4318,Z928,Z928⟩,⟨(R u29 Z1508 29),(R Z5117 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),Z6146,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z250,Z3635,(R (R Z7481 u16 16) u80 80),Z250⟩,⟨Z1124,(R (R Z4588 u100 100) u127 127),Z1124,Z1124⟩,⟨(R Z1815 u100 100),Z5426,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2527 49),Z6350,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z475,Z3852,Z7743,Z475⟩,⟨Z1242,(R Z4821 u72 72),Z1242,Z1242⟩,⟨(R u103 Z2027 103),Z5603,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2784 u126 126),Z6508,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u4 Z574 4),Z4078,(R u4 Z574 4),(R u4 Z574 4)⟩,⟨Z1395,(R Z4956 u100 100),Z1395,Z1395⟩,⟨Z2215,(R Z5769 u100 100),Z2215,Z2215⟩,⟨(R u124 Z2976 124),Z6927,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R (R Z7405 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z983 u84 84),Z4404,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1565 29),Z5160,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6208,Z2382,Z2382⟩⟩,⟨⟨Z283,Z3679,Z7522,Z283⟩,⟨Z1154,(R Z4672 u127 127),Z1154,Z1154⟩,⟨Z1871,(R Z5466 u100 100),Z1871,Z1871⟩,⟨Z2575,Z6401,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3882,Z501,Z501⟩,⟨(R u93 Z1293 93),(R Z4854 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2059 103),(R Z5642 u127 127),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2835 u127 127),Z6548,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z618,(R Z4120 u127 127),Z618,Z618⟩,⟨Z1419,(R Z4981 u100 100),Z1419,Z1419⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u124 Z3035 124),Z6963,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,(R (R Z7428 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R u20 Z1002 20),Z4471,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1653 u80 80),(R Z5225 u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2466,Z6266,Z2466,Z2466⟩⟩,⟨⟨(R Z323 u39 39),Z3733,Z7588,(R Z323 u39 39)⟩,⟨Z1181,(R Z4736 u72 72),Z1181,Z1181⟩,⟨Z1947,(R Z5505 u127 127),Z1947,Z1947⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z525,(R Z4006 u72 72),Z525,Z525⟩,⟨Z1335,(R (R Z4888 u72 72) u127 127),Z1335,Z1335⟩,⟨Z2151,(R Z5679 u127 127),Z2151,Z2151⟩,⟨Z2859,Z6606,Z2859,Z2859⟩⟩,⟨⟨Z716,Z4155,Z716,Z716⟩,⟨(R Z1460 u84 84),(R Z5011 u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u124 Z2274 124),Z6052,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7068 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3574,(R (R Z7451 u16 16) u80 80),(R Z139 u68 68)⟩,⟨Z1091,Z4535,Z1091,Z1091⟩,⟨Z1734,(R Z5272 u100 100),Z1734,Z1734⟩,⟨(R u113 Z2509 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u4 Z366 4),Z3794,Z7653,(R u4 Z366 4)⟩,⟨(R u20 Z1206 20),(R Z4762 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨(R u62 Z2742 62),Z6468,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z554,(R Z4034 u72 72),Z554,Z554⟩,⟨Z1362,Z4916,Z1362,Z1362⟩,⟨Z2180,Z5721,Z2180,Z2180⟩,⟨(R Z2891 u128 128),Z6666,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),Z4207,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5046 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),Z6088,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R (R Z7197 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7355,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),Z4334,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1528 93),(R Z5128 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2334 45),Z6156,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z259,Z3642,Z7491,Z259⟩,⟨Z1135,Z4603,Z1135,Z1135⟩,⟨(R u4 Z1825 4),Z5438,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2532 49),Z6356,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z485,Z3861,Z7751,Z485⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z4831 u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2041,(R Z5610 u100 100),Z2041,Z2041⟩,⟨Z2796,Z6518,Z2796,Z2796⟩⟩,⟨⟨Z581,(R Z4084 u100 100),Z581,Z581⟩,⟨Z1406,Z4961,Z1406,Z1406⟩,⟨Z2224,(R Z5775 u100 100),Z2224,Z2224⟩,⟨Z2992,(R (R Z6935 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3455,(R (R Z7411 u16 16) u80 80),(R u4 (R u1 Z37 1) 4)⟩,⟨Z988,Z4422,Z988,Z988⟩,⟨(R u29 Z1569 29),(R Z5177 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6222,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z293,Z3707,Z7532,Z293⟩,⟨Z1161,(R Z4692 u127 127),Z1161,Z1161⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5474,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,(R Z3974 u72 72),Z505,Z505⟩,⟨Z1310,(R (R Z4861 u72 72) u100 100),Z1310,Z1310⟩,⟨(R u45 Z2084 45),(R Z5653 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,Z6556,Z2843,Z2843⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4131,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1427 20),Z4987,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2247,Z5853,Z2247,Z2247⟩,⟨(R u124 Z3086 124),Z6987,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3538,(R (R Z7432 u16 16) u80 80),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u20 (R u4 Z1006 4) 20),Z4498,(R u20 (R u4 Z1006 4) 20),(R u20 (R u4 Z1006 4) 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5242,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6282,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z343,Z3739,Z7598,Z343⟩,⟨Z1193,(R Z4740 u72 72),Z1193,Z1193⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨(R u20 Z2644 20),Z6440,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z536,(R (R Z4012 u72 72) u100 100),Z536,Z536⟩,⟨Z1345,(R Z4894 u72 72),Z1345,Z1345⟩,⟨Z2157,Z5694,Z2157,Z2157⟩,⟨Z2870,Z6632,Z2870,Z2870⟩⟩,⟨⟨(R Z721 u80 80),Z4167,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5017 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2281,Z6060,Z2281,Z2281⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7079 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3579,(R (R Z7459 u16 16) u80 80),(R u20 (R u4 Z160 4) 20)⟩,⟨Z1105,(R Z4551 u127 127),Z1105,Z1105⟩,⟨Z1756,Z5281,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,Z7692,(R u65 Z434 65)⟩,⟨Z1211,(R (R Z4774 u72 72) u100 100),Z1211,Z1211⟩,⟨(R u103 Z2006 103),(R Z5571 u127 127),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u62 Z2751 62),Z6476,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z558,(R (R Z4047 u72 72) u127 127),Z558,Z558⟩,⟨Z1374,Z4923,Z1374,Z1374⟩,⟨Z2185,(R Z5737 u127 127),Z2185,Z2185⟩,⟨(R u113 Z2921 113),Z6692,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4227,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1496 93),Z5058,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2317 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,Z7370,(R u65 Z24 65)⟩,⟨(R u20 Z941 20),Z4348,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1534 93),Z5143,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6182,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z264,Z3649,Z7505,Z264⟩,⟨Z1143,(R Z4619 u127 127),Z1143,Z1143⟩,⟨(R u4 Z1831 4),Z5449,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2552 113),Z6366,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z491,Z3874,Z7770,Z491⟩,⟨(R u29 Z1261 29),(R (R Z4837 u72 72) u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2045,(R (R Z5616 u100 100) u127 127),Z2045,Z2045⟩,⟨(R Z2810 u39 39),Z6528,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z601,Z4095,Z601,Z601⟩,⟨Z1410,Z4967,Z1410,Z1410⟩,⟨Z2232,Z5797,Z2232,Z2232⟩,⟨Z3017,(R (R Z6943 u16 16) u80 80),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3462,(R (R Z7416 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u20 Z993 20),(R Z4431 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u93 Z1590 93),Z5183,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6242,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3715,Z7552,(R Z297 u72 72)⟩,⟨Z1170,(R Z4706 u127 127),Z1170,Z1170⟩,⟨Z1928,Z5489,Z1928,Z1928⟩,⟨(R u49 Z2591 49),Z6416,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z509,(R Z3980 u72 72),Z509,Z509⟩,⟨Z1322,(R Z4869 u72 72),Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R Z5663 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2849 64),Z6564,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z688,Z4142,Z688,Z688⟩,⟨(R u124 Z1443 124),Z4996,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2255,Z6030,Z2255,Z2255⟩,⟨(R u124 Z3093 124),Z7010,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3547,(R (R Z7440 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u29 Z1044 29),(R Z4514 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5254,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,Z7618,(R Z347 u72 72)⟩,⟨Z1198,(R Z4745 u72 72),Z1198,Z1198⟩,⟨Z1963,(R Z5531 u127 127),Z1963,Z1963⟩,⟨(R u124 Z2665 124),Z6452,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z543,(R Z4023 u72 72),Z543,Z543⟩,⟨Z1353,Z4906,Z1353,Z1353⟩,⟨Z2161,(R Z5704 u127 127),Z2161,Z2161⟩,⟨Z2878,Z6642,Z2878,Z2878⟩⟩,⟨⟨(R Z745 u16 16),(R Z4186 u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5024,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6070,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7110,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3594,(R (R Z7468 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1114,(R Z4556 u100 100),Z1114,Z1114⟩,⟨(R Z1762 u100 100),(R Z5297 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2517 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3821,Z7713,(R u65 Z447 65)⟩,⟨Z1215,(R (R Z4783 u72 72) u127 127),Z1215,Z1215⟩,⟨(R u103 Z2011 103),Z5577,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2763,Z6484,Z2763,Z2763⟩⟩,⟨⟨Z562,Z4054,Z562,Z562⟩,⟨Z1383,Z4928,Z1383,Z1383⟩,⟨Z2189,Z5743,Z2189,Z2189⟩,⟨(R u113 Z2934 113),Z6901,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4235,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1500,(R Z5092 u100 100),Z1500,Z1500⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3333,(R (R Z7298 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z7399 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z954,(R Z4367 u127 127),Z954,Z954⟩,⟨(R u29 Z1555 29),(R Z5152 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),Z6192,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z270,Z3672,Z7517,Z270⟩,⟨Z1147,Z4655,Z1147,Z1147⟩,⟨(R u4 Z1836 4),Z5459,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z497,Z3878,Z7798,Z497⟩,⟨(R u93 Z1281 93),(R Z4845 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u39 39),Z5633,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2820,Z6540,Z2820,Z2820⟩⟩,⟨⟨(R Z614 u80 80),Z4106,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1414,Z4973,Z1414,Z1414⟩,⟨Z2238,(R Z5806 u127 127),Z2238,Z2238⟩,⟨(R u124 Z3028 124),Z6949,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,(R (R Z7420 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u20 (R u4 Z997 4) 20),Z4451,(R u20 (R u4 Z997 4) 20),(R u20 (R u4 Z997 4) 20)⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6254,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z302,Z3721,Z7571,Z302⟩,⟨Z1175,(R Z4719 u127 127),Z1175,Z1175⟩,⟨Z1940,Z5495,Z1940,Z1940⟩,⟨(R u113 Z2605 113),Z6424,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,(R Z3992 u72 72),Z518,Z518⟩,⟨Z1329,(R (R Z4875 u72 72) u127 127),Z1329,Z1329⟩,⟨Z2136,(R Z5668 u100 100),Z2136,Z2136⟩,⟨(R u64 Z2854 64),Z6580,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4148,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1451,(R Z5002 u100 100),Z1451,Z1451⟩,⟨(R Z2268 u60 60),(R (R Z6042 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7025,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R (R Z7446 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5267 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6304 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u4 Z359 4),Z3767,Z7644,(R u4 Z359 4)⟩,⟨(R u20 Z1202 20),(R Z4753 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1970,(R Z5541 u127 127),Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z6460,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z547,(R Z4029 u72 72),Z547,Z547⟩,⟨Z1357,(R Z4911 u100 100),Z1357,Z1357⟩,⟨Z2171,(R Z5712 u100 100),Z2171,Z2171⟩,⟨(R Z2887 u128 128),Z6656,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z750,Z4198,Z750,Z750⟩,⟨(R u93 Z1488 93),Z5037,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z7191 u16 16) u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3615,(R (R Z7472 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1119,(R Z4572 u100 100),Z1119,Z1119⟩,⟨(R Z1788 u39 39),Z5303,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,(R (R Z6336 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z466,Z3845,Z7734,Z466⟩,⟨Z1225,(R Z4808 u72 72),Z1225,Z1225⟩,⟨(R u103 Z2022 103),Z5593,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2776,Z6496,Z2776,Z2776⟩⟩,⟨⟨(R u4 Z567 4),Z4070,(R u4 Z567 4),(R u4 Z567 4)⟩,⟨Z1388,Z4933,Z1388,Z1388⟩,⟨Z2209,(R Z5756 u100 100),Z2209,Z2209⟩,⟨(R u62 Z2964 62),Z6910,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u20 Z895 20),(R Z4251 u127 127),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5098,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2325 109),Z6128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R (R Z7303 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3372,Z7348,(R u1 Z16 1)⟩,⟨Z929,Z4322,Z929,Z929⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5122,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2331 45),Z6148,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z255,Z3637,(R (R Z7484 u16 16) u80 80),Z255⟩,⟨Z1132,Z4594,Z1132,Z1132⟩,⟨Z1819,Z5427,Z1819,Z1819⟩,⟨(R u49 Z2528 49),Z6352,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3853,Z7748,Z478⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4822 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u103 Z2028 103),Z5604,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2785 u126 126),Z6510,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z575,Z4079,Z575,Z575⟩,⟨Z1396,Z4957,Z1396,Z1396⟩,⟨Z2217,(R Z5770 u100 100),Z2217,Z2217⟩,⟨(R u124 Z2986 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3451,(R (R Z7406 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z984 u84 84),(R Z4418 u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1566 29),Z5161,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6210,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z290,Z3689,Z7524,Z290⟩,⟨Z1155,Z4675,Z1155,Z1155⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5468 u100 100),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2576 49),Z6402,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z502,Z3883,Z502,Z502⟩,⟨Z1304,(R Z4855 u72 72),Z1304,Z1304⟩,⟨(R u103 Z2064 103),Z5643,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2840,Z6550,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4122,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1421 20),Z4982,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2243,Z5843,Z2243,Z2243⟩,⟨(R Z3051 u127 127),Z6966,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,(R (R Z7429 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u20 (R u4 Z1003 4) 20),(R Z4475 u100 100),(R u20 (R u4 Z1003 4) 20),(R u20 (R u4 Z1003 4) 20)⟩,⟨(R Z1654 u128 128),Z5230,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2472,Z6268,Z2472,Z2472⟩⟩,⟨⟨Z340,Z3735,Z7589,Z340⟩,⟨Z1182,(R Z4737 u72 72),Z1182,Z1182⟩,⟨Z1948,Z5516,Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z6434,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z530,(R Z4007 u72 72),Z530,Z530⟩,⟨Z1336,(R Z4889 u72 72),Z1336,Z1336⟩,⟨Z2152,Z5688,Z2152,Z2152⟩,⟨(R u64 Z2860 64),Z6608,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4162,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5014 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2275,Z6054,Z2275,Z2275⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3575,(R (R Z7454 u16 16) u80 80),(R u4 Z148 4)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨Z1735,(R Z5273 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u4 Z372 4),Z3795,Z7654,(R u4 Z372 4)⟩,⟨(R u20 Z1207 20),(R Z4763 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1975,Z5555,Z1975,Z1975⟩,⟨(R u62 Z2748 62),Z6470,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z555,(R Z4035 u72 72),Z555,Z555⟩,⟨Z1363,Z4917,Z1363,Z1363⟩,⟨Z2182,(R Z5724 u127 127),Z2182,Z2182⟩,⟨(R Z2892 u128 128),Z6668,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z776,Z4211,Z776,Z776⟩,⟨(R u93 Z1493 93),Z5047,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6090,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R (R Z7199 u16 16) u80 80),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,Z7357,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),Z4336,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1529 93),Z5133,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6158,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z261,Z3644,Z7494,Z261⟩,⟨Z1137,Z4607,Z1137,Z1137⟩,⟨(R u4 Z1827 4),Z5439,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u113 Z2549 113),Z6357,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z486,Z3866,Z7752,Z486⟩,⟨Z1254,(R Z4832 u72 72),Z1254,Z1254⟩,⟨Z2042,(R Z5611 u100 100),Z2042,Z2042⟩,⟨Z2802,Z6520,Z2802,Z2802⟩⟩,⟨⟨(R u4 Z585 4),Z4087,(R u4 Z585 4),(R u4 Z585 4)⟩,⟨Z1407,Z4962,Z1407,Z1407⟩,⟨Z2225,(R (R Z5778 u100 100) u127 127),Z2225,Z2225⟩,⟨(R Z2997 u126 126),(R (R Z6938 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3456,(R (R Z7412 u16 16) u80 80),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z990 20),Z4426,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1580 93),Z5178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6226,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3708,Z7546,(R Z294 u72 72)⟩,⟨Z1164,Z4694,Z1164,Z1164⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5475,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2586 49),Z6410,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z506,(R Z3976 u72 72),Z506,Z506⟩,⟨Z1316,(R (R Z4863 u72 72) u100 100),Z1316,Z1316⟩,⟨(R u45 Z2090 45),Z5658,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2844,Z6558,Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4132,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1430 20),(R Z4990 u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2249,(R Z5856 u127 127),Z2249,Z2249⟩,⟨(R u124 Z3087 124),Z6993,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3539,(R (R Z7437 u16 16) u80 80),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u20 (R u4 Z1008 4) 20),(R Z4510 u127 127),(R u20 (R u4 Z1008 4) 20),(R u20 (R u4 Z1008 4) 20)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5246 u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6286,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3741,Z7606,(R u103 Z344 103)⟩,⟨Z1195,(R (R Z4741 u72 72) u100 100),Z1195,Z1195⟩,⟨Z1954,(R Z5522 u100 100),Z1954,Z1954⟩,⟨(R u20 Z2647 20),Z6442,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z539,(R Z4014 u72 72),Z539,Z539⟩,⟨Z1347,(R (R Z4897 u72 72) u127 127),Z1347,Z1347⟩,⟨Z2158,(R Z5697 u127 127),Z2158,Z2158⟩,⟨Z2872,Z6636,Z2872,Z2872⟩⟩,⟨⟨Z722,Z4171,Z722,Z722⟩,⟨(R u29 Z1477 29),(R (R Z5020 u100 100) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2284 124),Z6062,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 Z3216 64),(R (R Z7080 u16 16) u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3589,(R (R Z7462 u16 16) u80 80),(R u20 (R u4 Z161 4) 20)⟩,⟨Z1107,(R Z4552 u127 127),Z1107,Z1107⟩,⟨(R Z1759 u100 100),(R Z5284 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2514 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3814,Z7694,(R u65 Z440 65)⟩,⟨(R u20 Z1212 20),(R Z4778 u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2007 103),Z5572,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 Z2752 62),Z6478,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z559,(R (R Z4048 u72 72) u127 127),Z559,Z559⟩,⟨Z1380,Z4924,Z1380,Z1380⟩,⟨Z2186,Z5738,Z2186,Z2186⟩,⟨(R u113 Z2927 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4229,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1497 93),Z5064,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2318 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3326,Z7249,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,Z7371,(R u65 Z25 65)⟩,⟨(R u20 Z942 20),Z4351,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1552 u126 126),(R Z5147 u127 127),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6184,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z265,Z3651,Z7507,Z265⟩,⟨Z1144,(R Z4620 u127 127),Z1144,Z1144⟩,⟨Z1832,Z5450,Z1832,Z1832⟩,⟨(R u113 Z2553 113),Z6368,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z492,Z3875,Z7771,Z492⟩,⟨(R u29 Z1266 29),(R (R Z4839 u72 72) u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2046,Z5618,Z2046,Z2046⟩,⟨(R u103 Z2816 103),Z6534,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z607,Z4099,Z607,Z607⟩,⟨Z1411,(R Z4969 u100 100),Z1411,Z1411⟩,⟨Z2235,Z5798,Z2235,Z2235⟩,⟨Z3018,(R (R Z6944 u16 16) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R (R Z7417 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u20 Z994 20),Z4434,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u93 Z1591 93),(R Z5186 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z6246,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z298,Z3716,Z7558,Z298⟩,⟨Z1171,(R Z4707 u127 127),Z1171,Z1171⟩,⟨Z1930,Z5490,Z1930,Z1930⟩,⟨(R u113 Z2602 113),Z6418,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,(R Z3982 u72 72),Z510,Z510⟩,⟨Z1323,(R Z4870 u72 72),Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z5665 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2850,Z6574,Z2850,Z2850⟩⟩,⟨⟨(R Z692 u16 16),Z4143,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1445,Z4997,Z1445,Z1445⟩,⟨Z2257,Z6032,Z2257,Z2257⟩,⟨(R u124 Z3094 124),Z7011,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3553,(R (R Z7441 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u29 Z1056 29),(R Z4515 u100 100),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5257 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2492 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u4 Z354 4),Z3760,Z7638,(R u4 Z354 4)⟩,⟨Z1199,(R Z4746 u72 72),Z1199,Z1199⟩,⟨Z1966,(R Z5532 u100 100),Z1966,Z1966⟩,⟨(R (R Z2677 u84 84) u100 100),Z6454,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z544,(R Z4026 u72 72),Z544,Z544⟩,⟨Z1354,Z4907,Z1354,Z1354⟩,⟨Z2162,(R Z5708 u100 100),Z2162,Z2162⟩,⟨Z2879,Z6644,Z2879,Z2879⟩⟩,⟨⟨(R Z746 u16 16),(R Z4187 u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5025,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6074,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7130,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3595,(R (R Z7469 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z1116,(R Z4562 u100 100),Z1116,Z1116⟩,⟨Z1763,Z5298,Z1763,Z1763⟩,⟨(R u113 Z2518 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3823,Z7715,Z455⟩,⟨Z1217,(R (R Z4803 u72 72) u100 100),Z1217,Z1217⟩,⟨(R u103 Z2013 103),(R Z5580 u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2764,Z6486,Z2764,Z2764⟩⟩,⟨⟨Z563,Z4055,Z563,Z563⟩,⟨Z1384,Z4930,Z1384,Z1384⟩,⟨Z2197,(R Z5746 u127 127),Z2197,Z2197⟩,⟨Z2942,(R (R Z6902 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4239,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1501 29),Z5093,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6122,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3335,(R (R Z7300 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3420,(R (R Z7400 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z979,(R Z4368 u127 127),Z979,Z979⟩,⟨(R u29 Z1556 29),(R Z5153 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2360 109),Z6194,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z273,Z3674,Z7518,Z273⟩,⟨Z1148,Z4659,Z1148,Z1148⟩,⟨(R u4 Z1837 4),Z5460,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2557 113),Z6382,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z498,Z3879,Z7803,Z498⟩,⟨(R u93 Z1286 93),(R (R Z4848 u72 72) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2054 u39 39),Z5634,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u103 Z2823 103),Z6542,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z615 u68 68),(R Z4117 u127 127),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u20 Z1415 20),Z4974,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2239,Z5807,Z2239,Z2239⟩,⟨(R u124 Z3029 124),Z6954,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,(R (R Z7421 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u20 Z998 20),(R Z4466 u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1627 u16 16),Z5217,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,Z6256,Z2435,Z2435⟩⟩,⟨⟨Z303,Z3722,Z7580,Z303⟩,⟨Z1177,(R Z4720 u127 127),Z1177,Z1177⟩,⟨Z1943,(R Z5498 u127 127),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z6426,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,(R Z3994 u72 72),Z519,Z519⟩,⟨Z1330,(R Z4883 u72 72),Z1330,Z1330⟩,⟨Z2138,(R (R Z5671 u100 100) u127 127),Z2138,Z2138⟩,⟨(R u64 Z2855 64),Z6584,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z696,(R Z4151 u100 100),Z696,Z696⟩,⟨(R u124 Z1452 124),Z5006,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2269,(R (R Z6044 u16 16) u80 80),Z2269,Z2269⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7053 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3569,(R (R Z7447 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4527,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5268 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u4 Z360 4),Z3773,Z7645,(R u4 Z360 4)⟩,⟨Z1203,(R Z4755 u72 72),Z1203,Z1203⟩,⟨Z1971,(R Z5546 u100 100),Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z6462,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,(R Z4030 u72 72),Z548,Z548⟩,⟨Z1358,Z4912,Z1358,Z1358⟩,⟨Z2176,(R Z5713 u100 100),Z2176,Z2176⟩,⟨(R Z2888 u128 128),Z6658,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4202,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5041 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2308 45),Z6082,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R (R Z7192 u16 16) u80 80),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨Z244,Z3620,(R (R Z7474 u16 16) u80 80),Z244⟩,⟨Z1120,(R Z4576 u100 100),Z1120,Z1120⟩,⟨Z1789,(R Z5306 u127 127),Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z469,Z3847,Z7735,Z469⟩,⟨Z1229,(R Z4809 u72 72),Z1229,Z1229⟩,⟨(R u103 Z2024 103),Z5594,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2781 u126 126),Z6498,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z568,Z4071,Z568,Z568⟩,⟨Z1389,(R Z4936 u127 127),Z1389,Z1389⟩,⟨Z2210,(R Z5757 u100 100),Z2210,Z2210⟩,⟨(R u62 Z2965 62),Z6912,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u20 Z896 20),(R Z4252 u127 127),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1505 29),(R Z5101 u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6130,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3352,(R (R Z7305 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30501 ok30501)
