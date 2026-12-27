import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s34431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 1135017070347386952) (lf 15637880999) (lf 15637880999)) (node (lf 8412670172895966150788) (lf 9298023799943902789678) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 108860778528776) (lf 15906676933) (lf 15906676933))) (node (node (lf 145136138895364) (lf 3195235) (lf 145136138895364) (lf 145136138895364)) (node (lf 532525) (lf 100067101294636) (lf 532525) (lf 532525)) (node (lf 130305886871749) (lf 882790748511567884) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1153012775078117412) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470319301) (lf 11007123492) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298262528114529304756) (lf 1153035866970128452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1279038238836817932) (lf 963877534184423468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559221) (lf 6715398556030482104350) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 936857584546742342) (lf 6510338127) (lf 6510338127)) (lf 9445872513900345000124))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 138551552344142) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 1153011673955860492) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3342711) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 11677581358) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898083468) (lf 698140415144149006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 130852890460196) (lf 7449944145) (lf 7449944145))) (node (node (lf 12147925125) (lf 1335422) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 14362329174) (lf 12953526455) (lf 12953526455)) (node (lf 12617996332616565440534) (lf 1130512369261789222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 135805995245751) (lf 130855172161606) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12953313437) (lf 900827139535339566) (lf 12953313437) (lf 12953313437)) (node (lf 4228309039) (lf 864777998329970718) (lf 4228309039) (lf 4228309039)) (node (lf 23623114846) (lf 1044949473161969744) (lf 23623114846) (lf 23623114846)) (lf 141303889002688))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 138551552360572) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1117002667207360584) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 108861181181966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 95118293049483) (lf 3473791) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 138550545711156) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535523156041) (lf 698140415546802196) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056519836713138) (lf 129753513033766) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 12282159251) (lf 12282159251)) (node (lf 516157) (lf 7527046286976412385308) (lf 516157) (lf 516157)) (node (lf 778323) (lf 882806692436803640) (lf 778323) (lf 778323)) (node (lf 141303956300021) (lf 9003074071839315427408) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1466531) (lf 918833290969448500) (lf 1466531) (lf 1466531)) (node (lf 141300197744825) (lf 7527082324569524437036) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 2097307) (lf 1892581) (lf 1892581)) (lf 3260681))) (node (node (node (lf 4764852231) (lf 3424599) (lf 4764852231) (lf 4764852231)) (node (lf 61026049810447) (lf 94568603549726) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758980235) (lf 16845438984) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 6125057705276382412822) (lf 8389500973) (lf 8389500973))) (node (node (lf 43432789794823) (lf 13087703092) (lf 43432789794823) (lf 43432789794823)) (node (lf 93694038668630720082395158) (lf 117660629778496) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159329734856) (lf 891797948437413910) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664576181) (lf 127555697705016) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237129) (lf 1116982328389730334) (lf 1237129) (lf 1237129)) (node (lf 2056371) (lf 9150449837458353291292) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1130512371275055172) (lf 1728667) (lf 1728667)) (node (lf 1007731) (lf 17181884534) (lf 1007731) (lf 1007731))) (node (node (lf 10847144912193109418018) (lf 1008906383028650038) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 46734412161093) (lf 954857687458938924) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 140754334629998) (lf 1876069) (lf 1876069)) (lf 3440925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637717129) (lf 954875284275494988) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 1135002772065714222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8781587002582412951560) (lf 15369543845) (lf 15369543845))) (node (node (lf 145140366778374) (lf 3178857) (lf 145140366778374) (lf 145140366778374)) (node (lf 92487031301390908245950482) (lf 11543363628) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306155323589) (lf 16845471756) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 1153022670682914852) (lf 7449731119) (lf 7449731119))) (node (node (lf 29139004465157) (lf 14362894422) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 14362001486) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704470204565) (lf 1130533259848810532) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511255) (lf 134153572876356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121506572181645) (lf 1116987276527599660) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 7895990176750040891422) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1044943975603830854) (lf 8523604055) (lf 8523604055)) (lf 14093884496544902529086))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 15771984011) (lf 1135023665269669972) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 963870384271835190) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 114358605185036) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 136351119769646) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 882790748645785614) (lf 44535523106831) (lf 44535523106831)) (node (lf 893033) (lf 1153051257985663012) (lf 893033) (lf 893033))) (node (node (lf 117108525670533) (lf 774708756574732316) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 138555109113976) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 1044926383417786406) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028513516011702) (lf 1153051260267364422) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1581213) (lf 107214061289518) (lf 1581213) (lf 1581213)) (node (lf 8523341871) (lf 963857190132301854) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 1130537660848177232) (lf 15101321425) (lf 15101321425)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674276) (lf 98966515908636) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035209) (lf 129752774959212) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 1153035863346249742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002839869819446395028) (lf 112162400469046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5436465225) (lf 891797948303196180) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 17181229094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14429708439) (lf 878296495940796446) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558540946620442) (lf 6715398554930970476572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12765696389844098957338) (lf 936849887965347896) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 136905775456441) (lf 129757942218856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10773348923200854310916) (lf 963869287243235380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17248559289) (lf 819749695416352812) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1071984265065775208) (lf 1876131) (lf 1876131)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 105563719991326) (lf 105015105872015) (lf 105015105872015)) (node (lf 42336231399437) (lf 1071941932593037320) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639725) (lf 90170020102166) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911371) (lf 13087719478) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 12885934144) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 1044920335768289302) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028021) (lf 135252279214136) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515657) (lf 783720904101576748) (lf 1515657) (lf 1515657)) (node (lf 9224227824150015983770) (lf 918820094346887196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 16845930564) (lf 15101305045) (lf 15101305045)) (lf 2056427)) (node (node (lf 11745419399) (lf 1135014320695902262) (lf 11745419399) (lf 11745419399)) (node (lf 97926681115943859833552900) (lf 7084369475098456277038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 1152999579059339272) (lf 7047258149) (lf 7047258149)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3195187) (lf 1335429) (lf 1335429)) (node (lf 127554490237064) (lf 1117004870861127756) (lf 127554490237064) (lf 127554490237064)) (node (lf 127008023044231) (lf 9150485879449511854132) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 17180983304) (lf 7047274535) (lf 7047274535))) (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 12282388627) (lf 136350985551916) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629957) (lf 1071941932861472780) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 8560181053094384680996) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537312403) (lf 15033983072) (lf 10537312403) (lf 10537312403)) (node (lf 1405158271937331252) (lf 1032270) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1098995421161226388) (lf 140748494503963) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975162423) (lf 1153055658179723332) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10551960982613777399830) (lf 94566456066083) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 7084360459103108497438) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 1071965573368102982) (lf 8523603999) (lf 8523603999)) (lf 141304224751841))) (node (node (node (lf 4630585349) (lf 3506497) (lf 4630585349) (lf 4630585349)) (node (lf 7315234859) (lf 1135024766928781398) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874249) (lf 1135012667535769664) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1153051256375050252) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888523) (lf 3441021) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517816152213) (lf 105565196386356) (lf 99517816152213) (lf 99517816152213)) (node (lf 61028197556239) (lf 1044920335231418382) (lf 61028197556239) (lf 61028197556239)) (node (lf 1990771) (lf 1153029267886997542) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 6420178592157042720796) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804653068439) (lf 1071947981182058534) (lf 135804653068439) (lf 135804653068439)) (node (lf 66528440393833) (lf 129756331606096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 123158188507292) (lf 1116988376039227438) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575583) (lf 6715398563727063498796) (lf 12953575583) (lf 12953575583)) (node (lf 17248821457) (lf 15838961772) (lf 17248821457) (lf 17248821457)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763625100) (lf 112160655638556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044945627757707400) (lf 738675560167014408) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 17181032462) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 13087522846) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510223437) (lf 1044920335634071572) (lf 6510223437) (lf 6510223437)) (node (lf 112434676557187077582389300) (lf 1153055656166457382) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 100615985488019) (lf 878301993499017246) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548443) (lf 783712105525526556) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1130531062167699512) (lf 2056413) (lf 2056413)) (node (lf 141303956185273) (lf 17181769832) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15369347237) (lf 1116991674574110772) (lf 15369347237) (lf 15369347237)) (node (lf 581699) (lf 9150449846254446313516) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1071986464089030764) (lf 1892515) (lf 1892515)) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3375457) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 116558836432926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551661581) (lf 698136016963354636) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1153030366324899862) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95667109314694) (lf 13087801408) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 123158724870216) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 1107970730551590934) (lf 16309182611) (lf 16309182611)) (node (lf 139104664461525) (lf 8781713129760258621496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 819749693805658147) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 6715389548831227346974) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 1071964473856475204) (lf 14832804045) (lf 14832804045)) (lf 1711436586065756220)) (node (node (lf 15503515783) (lf 918844288233209928) (lf 15503515783) (lf 15503515783)) (node (lf 125908377215173) (lf 7822239238048180518958) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 7305658325498614562824) (lf 7852564549) (lf 7852564549)) (lf 3490079)))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 117660831105102) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 7822284278442500816950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1153003977374351372) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 100067235512366) (lf 1482805) (lf 1482805)) (node (lf 8117504253868195217548) (lf 1130538755796418572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1153030367264423972) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117110136283283) (lf 16912449571) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 14228111444) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426781003847) (lf 1130504672680280102) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538359) (lf 8781587036667273412678) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14966579343) (lf 819750800632234030) (lf 14966579343) (lf 14966579343)) (node (lf 4362592311) (lf 9150404802561591132190) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340830) (lf 1130538759688732742) (lf 123160269340830) (lf 123160269340830)) (lf 141304157634784))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 1135043458626453624) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614661) (lf 1135012667670364224) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757368004680) (lf 90169483231246) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702591025317) (lf 116560312827956) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364581849158054887438) (lf 1130534357884059662) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 107212853329948) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581241) (lf 7895918118056491204636) (lf 1581241) (lf 1581241)) (node (lf 1108007568553951382) (lf 1130538757541249062) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693419988264583272) (lf 17181573200) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 417827) (lf 107214061682734) (lf 417827) (lf 417827)) (node (lf 864796144030826654) (lf 783720898397323308) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 827427) (lf 16375832692) (lf 827427) (lf 827427)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 123155772080156) (lf 7449468967) (lf 7449468967)) (node (lf 5302231115) (lf 891797947497889800) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 114359142055956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 13087637548) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 109964048269376) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 1130494776001740822) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104933028083) (lf 8560226100085774745656) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782145159) (lf 107212987547678) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564827) (lf 7822239228152575868956) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1107986673805738040) (lf 2056415) (lf 2056415)) (node (lf 1153058410315186360) (lf 135255903092846) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 125906229502117) (lf 900827140072210486) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 7822338316140471222316) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1099009161364930670) (lf 1990851) (lf 1990851)) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3490145) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 138549069316126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124497688531337228) (lf 738675560435449868) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1067481769849749676) (lf 17181098006) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675923) (lf 13691543628) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 13690847308) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158293) (lf 828752501791981604) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298276040563618513108) (lf 1153030369411907652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269907) (lf 918841537910636588) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 7895981169550786134046) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 1107993270875504708) (lf 14832738461) (lf 14832738461)) (lf 141304224653533)) (node (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 819750798149206062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 7674728314962298044424) (lf 16443580645) (lf 16443580645)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 90119) (lf 90119)) (node (lf 15637733513) (lf 109964250038344) (lf 15637733513) (lf 15637733513)) (node (lf 1630279) (lf 864786794422992942) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 114358336749576) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188989884648439812) (lf 3228003) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167130062766124) (lf 105564659515436) (lf 167130062766124) (lf 167130062766124)) (node (lf 112713566560397) (lf 891797947766325260) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 7305739405685070168100) (lf 8523735147) (lf 8523735147))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 138552156323916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 16845668388) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 127556503011396) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1279055281468424212) (lf 1008900885470511148) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953559213) (lf 7527055295275178770462) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 1130517868967493702) (lf 8523620447) (lf 8523620447)) (lf 9445872513899808129212))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 13087260750) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 900819989488533558) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1153012773467504652) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 116559910174766) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523139655) (lf 738675560569667598) (lf 44535523139655) (lf 44535523139655)) (node (lf 909417) (lf 134151425392676) (lf 909417) (lf 909417))) (node (node (lf 14295408773) (lf 1032259) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 136354475212896) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672278) (lf 936839992360697894) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 135805189939383) (lf 134153707094086) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15100797085) (lf 918829992434565166) (lf 15100797085) (lf 15100797085)) (node (lf 4228309023) (lf 900806792127774750) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818512) (lf 1130533262801600592) (lf 193520556818512) (lf 193520556818512)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 86871887822876) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 117656200593486) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016101) (lf 114358739402766) (lf 16712016101) (lf 16712016101))) (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936804533563976614036) (lf 12080627764) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412365) (lf 738675560972320788) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007157) (lf 130853024677926) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 89620667678748) (lf 14429642899) (lf 14429642899)) (node (lf 499763) (lf 774704903049543708) (lf 499763) (lf 499763)) (node (lf 778315) (lf 1130511270958104632) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 1153051260938453072) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1351717) (lf 918841538447507508) (lf 1351717) (lf 1351717)) (node (lf 17248559295) (lf 9297969755648862617644) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 2097403) (lf 1925349) (lf 1925349)) (lf 3293449))) (node (node (node (lf 2617434119) (lf 3490135) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 1044920334828765192) (lf 15772246155) (lf 15772246155)) (node (lf 7315497005) (lf 6789140491931134230550) (lf 7315497005) (lf 7315497005))) (node (node (lf 43433863667727) (lf 12214255651) (lf 43433863667727) (lf 43433863667727)) (node (lf 93696104730989123407855654) (lf 123158187999296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 936833944711200790) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 129754720993336) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1515671) (lf 1116999920575774750) (lf 1515671) (lf 1515671)) (node (lf 1400987) (lf 9298023790048298139676) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 936856485035114564) (lf 2056395) (lf 2056395)) (node (lf 1007723) (lf 8781713156148537688168) (lf 1007723) (lf 1007723))) (node (node (lf 10847144907794593103878) (lf 1116992774085738550) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 963864886713696300) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 140754334679156) (lf 7315726437) (lf 7315726437)) (lf 3473693)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 15637880969) (lf 1008918477656555596) (lf 15637880969) (lf 15637880969)) (node (lf 98531217821735768159698950) (lf 7379517383576880857140) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455))) (node (node (lf 145140366778372) (lf 3211625) (lf 145140366778372) (lf 145140366778372)) (node (lf 12282405043) (lf 116559775957036) (lf 12282405043) (lf 12282405043)) (node (lf 114912724033677) (lf 1044920335097200652) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 107763145932836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46731190509573) (lf 15033172003) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279136309) (lf 15033172046) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653364932) (lf 1071946881670430756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827109511223) (lf 135253084520516) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8117414155484147122316) (lf 1116999921515298860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 9150368773764572102686) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1130531063107223622) (lf 6376054815) (lf 6376054815)) (lf 14093884496544902398014))) (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 8633859947400709554314) (lf 116559172321364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 1135007170112225334) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 8707800028486463782924) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 138550143057966) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028331806735) (lf 891797947900542990) (lf 61028331806735) (lf 61028331806735)) (node (lf 893009) (lf 1153055656032239652) (lf 893009) (lf 893009))) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 16644030584) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 1130531060959739942) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028512710705334) (lf 1153052359779008582) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1843357) (lf 954858789453594670) (lf 1843357) (lf 1843357)) (node (lf 8523341855) (lf 1008893186406088734) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 1130538760359821392) (lf 17248821471) (lf 17248821471)) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 100066027552796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747652) (lf 130852286586990) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 13087506460) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 12214452278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510223439) (lf 936833944576983060) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867061) (lf 1153051258119880742) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 783715955963707422) (lf 12282159239) (lf 12282159239)) (node (lf 1564861) (lf 7084333436405832597532) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130517868027969592) (lf 1827037) (lf 1827037)) (node (lf 141303956283625) (lf 130857453863016) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10773348927598900822020) (lf 963877534721294388) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1153027620231151800) (lf 819749698637578284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1130534363923857512) (lf 1925351) (lf 1925351)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3473755) (lf 10134560903) (lf 10134560903)) (node (lf 131404458746023) (lf 109961766567966) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162629) (lf 1130534357481406472) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 8560027923010472411158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 12885426211) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505339063) (lf 112163608428616) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 1130531059885998102) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205973) (lf 17181376568) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101165137297544) (lf 878297596391964716) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548349) (lf 1116978477951549468) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 1044942876092203076) (lf 15101305037) (lf 15101305037)) (lf 2072701)) (node (node (lf 15503581351) (lf 100066497904694) (lf 15503581351) (lf 15503581351)) (node (lf 117111747322053) (lf 7379517380278345973806) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 6124994647185017716744) (lf 7852630117) (lf 7852630117)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 1044936279761125512) (lf 1135019269370642508) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035945575462789314) (lf 1116991671688085556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986864231) (lf 1153051256106614792) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004101) (lf 3375473) (lf 13490004101) (lf 13490004101)) (node (lf 16308953267) (lf 138550008840236) (lf 16308953267) (lf 16308953267)) (node (lf 121509793800333) (lf 1130534357749841932) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407344877742) (lf 8781541981979301953572) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12147925139) (lf 16643981347) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058262908980) (lf 123159530176596) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9003002017000365523092) (lf 140748495478820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 114362497499206) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10551960982613777399822) (lf 94568939765804) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 9150395795362336374814) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1130534361642156102) (lf 15101321431) (lf 15101321431)) (lf 141304224751809))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 117660831432790) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532530700077023300) (lf 9150539929242110165056) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 1153055654421626892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932939) (lf 3473789) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573477) (lf 109963242962996) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028197523471) (lf 1062934733740933134) (lf 61028197523471) (lf 61028197523471)) (node (lf 7986913395) (lf 7674737338654227218470) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650327059) (lf 819744752848519196) (lf 30238650327059) (lf 30238650327059)) (node (lf 1515701) (lf 6715326497336932417564) (lf 1515701) (lf 1515701)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393785) (lf 130855843250256) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 303139) (lf 1116999921649516590) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 16846258284) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3449251))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 10469621788) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747592) (lf 1130494775062216712) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726059) (lf 1153052356020912142) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 11543085091) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796951) (lf 136351656640566) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510223433) (lf 1071941933398343700) (lf 6510223433) (lf 6510223433)) (node (lf 112434676557187077582258228) (lf 107764488110136) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 118209782145171) (lf 900827138461597726) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 810733703289798684) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1071957876786708536) (lf 1810587) (lf 1810587)) (node (lf 1153058410315284712) (lf 134156257230956) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12148056197) (lf 1135006073083625524) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 864785694911365164) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130534364192292972) (lf 1990891) (lf 1990891)) (lf 3195157))) (node (node (node (lf 11208351879) (lf 3408225) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 117658348077086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124497688531386436) (lf 698139315498287116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 139104127393965) (lf 114359276273686) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95668115988618) (lf 13423108168) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418983) (lf 136352864600136) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929188018558074372242) (lf 1130538756467507222) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461493) (lf 1153055657374416952) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221195) (lf 819749701120606252) (lf 221195) (lf 221195)) (node (lf 8389140541) (lf 7084324430306089467934) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 1130534361507938372) (lf 16980353237) (lf 16980353237)) (lf 1711436586065690684)) (node (node (lf 100617059360903) (lf 109964249645128) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 7896026214343152943150) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517)) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 123158389325902) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 9298023804341949300790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 7305649320498383061004) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 105564793733166) (lf 31339638579221) (lf 31339638579221)) (node (lf 8707800064226900869260) (lf 140747891376140) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976937) (lf 114360215797796) (lf 7449976937) (lf 7449976937))) (node (node (lf 10537312389) (lf 16912769148) (lf 10537312389) (lf 10537312389)) (node (lf 12416639157) (lf 123159664394326) (lf 12416639157) (lf 12416639157)) (node (lf 47834326425623) (lf 882796796832153638) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775440087) (lf 1153035867104346182) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 122606218043535) (lf 900815587817930787) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 9297978755151535980574) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 140754334302278) (lf 1843297) (lf 1843297)) (lf 141304157634752))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 136350381621368) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147973) (lf 963880277192065096) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 8781388847497343172622) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 103915996881045) (lf 117659824472116) (lf 103915996881045) (lf 103915996881045)) (node (lf 100949364644900102929465358) (lf 1098963530759962638) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 8560226090190170095654) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 954852741669879836) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711688377) (lf 9150296715071022415900) (lf 16711688377) (lf 16711688377)) (node (lf 1108003719927611542) (lf 140748628738075) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693419988264583224) (lf 8707908152260916215888) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1351843) (lf 819754099167117364) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7822203208151649861676) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 16846323828) (lf 942183) (lf 942183)) (lf 3178761))) (node (node (node (lf 4764803079) (lf 3424597) (lf 4764803079) (lf 4764803079)) (node (lf 7449468943) (lf 136349911810076) (lf 7449468943) (lf 7449468943)) (node (lf 7181279307) (lf 1130512367248523272) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 129752305074196) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 11678277678) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 112163071557696) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027423944) (lf 1130504671606538262) (lf 14027423944) (lf 14027423944)) (node (lf 136905641320661) (lf 8707800052675719594040) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 7896026205551422750854) (lf 954852741804097566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056383) (lf 9297978754052024352796) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130538758749208632) (lf 1826971) (lf 1826971)) (node (lf 1153058410180968632) (lf 17181818990) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8412526040113556504708) (lf 918834390481076278) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 9150503889449974857772) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130537662861443182) (lf 1990819) (lf 1990819)) (lf 3326231))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 4362461229) (lf 10604232734) (lf 4362461229) (lf 4362461229)) (node (lf 114912724082885) (lf 1130493675819008012) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 6789149506826970382372) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3422740499) (lf 13691805772) (lf 3422740499) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 116561923440716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 882795697320525860) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 114362363281476) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269899) (lf 94568939372588) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 9150359766565317345310) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 1130538759554515012) (lf 16980353181) (lf 16980353181)) (lf 141304224653501)) (node (node (lf 12416508069) (lf 1008916280780783688) (lf 12416508069) (lf 12416508069)) (node (lf 7822338331541218279556) (lf 7379562416274619760686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 107761266884616) (lf 15638241477) (lf 15638241477)) (lf 3260709))))) (node (node (node (node (node (lf 155659) (lf 3309863) (lf 155659) (lf 155659)) (node (lf 12416491657) (lf 112163272900684) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 1116988373153202222) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 8560226073697495678984) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188989884648439812) (lf 3309923) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 936833944040112140) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523735119) (lf 101166076067876) (lf 8523735119) (lf 8523735119))) (node (node (lf 29139004465171) (lf 14362001443) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653868811560468630) (lf 13691240524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 1044925283906158628) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 129755526299716) (lf 2023543) (lf 2023543))) (node (node (lf 1279055281468424204) (lf 1008913530458210348) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953559197) (lf 783713201815928862) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 13288824902) (lf 6510338079) (lf 6510338079)) (lf 9335178535360133824700))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 1008922877850550356) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 918834387998048310) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 107761535320076) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 117659421818926) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523139599) (lf 747682759824424974) (lf 44535523139599) (lf 44535523139599)) (node (lf 909393) (lf 135250937036836) (lf 909393) (lf 909393))) (node (node (lf 14295670933) (lf 1597566) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184567) (lf 138553498501216) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038389123694614) (lf 11141341222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1117028513516142806) (lf 135253218738246) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1581215) (lf 918841538044854318) (lf 1581215) (lf 1581215)) (node (lf 8523341879) (lf 9298113863140357341214) (lf 8523341879) (lf 8523341879)) (node (lf 23623114832) (lf 1071971070926241872) (lf 23623114832) (lf 23623114832)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 94568469331996) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 1135023662786642004) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241481) (lf 8707800029585975410702) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465229) (lf 882790749048438804) (lf 5436465229) (lf 5436465229)) (node (lf 66528306159701) (lf 134151559610406) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546503) (lf 107212853723164) (lf 10671546503) (lf 10671546503)) (node (lf 516147) (lf 9297933718055750565916) (lf 516147) (lf 516147)) (node (lf 680011) (lf 891813891691561016) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 1153052360450097232) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10773132750418740527108) (lf 98966985883700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953559225) (lf 810742499382820908) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1062977065811017832) (lf 1990885) (lf 1990885)) (lf 3326217))) (node (node (node (lf 4764917767) (lf 3539287) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 1130531058946473992) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 7231862349700968775702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961448981879698046982) (lf 12215148598) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407855638) (lf 136352327729216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 10403102742) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028069) (lf 130854232637496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220745) (lf 1134996726899245086) (lf 1220745) (lf 1220745)) (node (lf 2056363) (lf 864776898818342940) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 1130517868833275972) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 1153052362329145452) (lf 2072827) (lf 2072827))) (node (node (lf 10847144912192639614982) (lf 1116999922186387510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681079912863791333380) (lf 1116987274044571692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 140754334695542) (lf 7852597349) (lf 7852597349)) (lf 3490077)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 101166211170440) (lf 1008918479804039244) (lf 101166211170440) (lf 101166211170440)) (node (lf 127008023060679) (lf 9298023803242437673012) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 129751499767816) (lf 7986815079) (lf 7986815079))) (node (node (lf 1122439) (lf 3309929) (lf 1122439) (lf 1122439)) (node (lf 12148170899) (lf 117659287601196) (lf 12148170899) (lf 12148170899)) (node (lf 130306960662733) (lf 1062934733606715404) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826438094895) (lf 1153029267752779812) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 15033720928) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 16643981390) (lf 66524816023607) (lf 66524816023607)) (node (lf 990909030104334484) (lf 1098968479434702884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440148023) (lf 17181474884) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302559) (lf 1135001675037114412) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9297942726354516951070) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 1062958374113345606) (lf 8523604047) (lf 8523604047)) (lf 14093884496544365527102))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1117010366271782998) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 129751768203276) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025196665124454420) (lf 11677974574) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 61028197556295) (lf 936833944174329870) (lf 61028197556295) (lf 61028197556295)) (node (lf 860241) (lf 101166210285606) (lf 860241) (lf 860241))) (node (node (lf 117110136283269) (lf 783715955829489692) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 16912466044) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 1062940781927301158) (lf 135804653068487) (lf 135804653068487)) (node (lf 1112522164304265398) (lf 1153055658313941062) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15101075613) (lf 963877534318641198) (lf 15101075613) (lf 15101075613)) (node (lf 12953575607) (lf 1134993975972691998) (lf 12953575607) (lf 12953575607)) (node (lf 15101305041) (lf 15570526312) (lf 15101305041) (lf 15101305041)) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877763674252) (lf 105563585773596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 936859236700815496) (lf 698134917183275016) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 109412288176133265261412394) (lf 130851414065166) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552966797) (lf 10940039198) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 116560447045686) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 10403086356) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528305913909) (lf 1153052357631524902) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 810737553727979550) (lf 14429642887) (lf 14429642887)) (node (lf 1548467) (lf 783712102304301084) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 12349300792) (lf 1810643) (lf 1810643)) (node (lf 141303956283577) (lf 134155988795496) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12148121765) (lf 1008905283517022260) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 864785691690139692) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1099005862830047336) (lf 1990887) (lf 1990887)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3490139) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130538755527983112) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 9076536757075279380502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 12886237248) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 13422411848) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 1071941933532561430) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 8707908139066776682552) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269787) (lf 810742501865848876) (lf 1269787) (lf 1269787)) (node (lf 4362575925) (lf 1134992876461064220) (lf 4362575925) (lf 4362575925)) (node (lf 16980386013) (lf 1062957274601717828) (lf 16980386013) (lf 16980386013)) (lf 1711436586065756268)) (node (node (lf 12282290311) (lf 107214598553654) (lf 12282290311) (lf 12282290311)) (node (lf 125907840344261) (lf 7527091332868290822190) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 7305586267904576503816) (lf 7315693637) (lf 7315693637)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 127555698213000) (lf 112161125810252) (lf 127555698213000) (lf 127555698213000)) (node (lf 963880284776317062) (lf 1135006070600597556) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 1153052355618258952) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 16308920467) (lf 11543756844) (lf 16308920467) (lf 16308920467)) (node (lf 130305886822541) (lf 1098963530625744908) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040935598) (lf 9002902910864219226148) (lf 16040935598) (lf 16040935598))) (node (node (lf 14295408787) (lf 16644333688) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732695606) (lf 136353669906516) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1098999269653250196) (lf 140754334023716) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 113038991888536552793096246) (lf 8560226107782356140102) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671546511) (lf 810743601377476654) (lf 10671546511) (lf 10671546511)) (node (lf 9298023808193998979228) (lf 7084369466302363254814) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101321375) (lf 1098987171132375110) (lf 15101321375) (lf 15101321375)) (lf 141304224555201))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 123156242088032) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532530700077023240) (lf 9298113881832055013440) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1908841) (lf 82472901722126) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 3506557) (lf 24740957888517) (lf 24740957888517)) (node (lf 134702322573461) (lf 112162266251316) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644900102929465414) (lf 1130533258372415502) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 878301993364799516) (lf 47830836371475) (lf 47830836371475)) (node (lf 16711622837) (lf 7526983236581629083676) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568553951430) (lf 1098969578946330662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440295481) (lf 134154378182736) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 1135002774548742190) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 7379481350381815316524) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 15973179502) (lf 843877) (lf 843877)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 1044949476249731208) (lf 882790748243132424) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 7305649324896429572116) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 11544059948) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 34638441930791) (lf 138550679928886) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 1098963531162615828) (lf 123709085556937) (lf 123709085556937)) (node (lf 112434528969722038816768052) (lf 108863999754296) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100615985488007) (lf 918823944785068062) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 7084369465202851627036) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1130534360702631992) (lf 1827027) (lf 1827027)) (node (lf 1153058410315284664) (lf 135255768875116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15369412773) (lf 1135014320561684532) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130537662727225452) (lf 1925315) (lf 1925315)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3440993) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 123155906297886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12248998395249496195084) (lf 666609718919331852) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1135037413930598604) (lf 129752439291926) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95668115988614) (lf 13423370312) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015642742935) (lf 138551887888456) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 140747891458070) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 7674737355146901635140) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286299) (lf 900827139401121836) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 774706002561171486) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1098986071620747332) (lf 14832803997) (lf 14832803997)) (lf 141304224719085)) (node (node (lf 127005875364007) (lf 954873085252239432) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 9150404811357684154414) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 91268592222216) (lf 6778560549) (lf 6778560549)) (lf 3178789)))) (node (node (node (node (lf 1204363) (lf 3211577) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 136350381572174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 900819986267308086) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 7674584201973245181964) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3211639) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 109962840309806) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898132620) (lf 140754333827084) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 127554355527716) (lf 7449976913) (lf 7449976913))) (node (node (lf 12147990677) (lf 16913031292) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 136353804124246) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775440055) (lf 127556637229126) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191210140077751713934) (lf 900815593925050414) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 819742002056183838) (lf 4362592287) (lf 4362592287)) (node (lf 193520556818512) (lf 13959913552) (lf 193520556818512) (lf 193520556818512)) (lf 1157563659344150720))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 136352529105016) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 109959619133512) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 1153012773601722382) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797121271134789642) (lf 3408255) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134702859460773) (lf 123157382692916) (lf 134702859460773) (lf 134702859460773)) (node (lf 100949364644900102929432590) (lf 140747891392526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 8707800042780114944038) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 963877533110681628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711688377) (lf 9297870667660967264284) (lf 16711688377) (lf 16711688377)) (node (lf 1108007568553853078) (lf 140748629696550) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693419988264484920) (lf 8781695128555888640080) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 1368227) (lf 900818892459933748) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 16510050422) (lf 843843) (lf 843843)) (lf 3211529))) (node (node (node (lf 1543626759) (lf 3539285) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 138548935098396) (lf 25841409253391) (lf 25841409253391)) (node (lf 5302214667) (lf 936833943771676680) (lf 5302214667) (lf 5302214667)) (node (lf 8389501035) (lf 17181081620) (lf 8389501035) (lf 8389501035))) (node (node (lf 25840603750411) (lf 13087653934) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258007) (lf 12885540928) (lf 65424633258007) (lf 65424633258007)) (node (lf 15034097868) (lf 882790749182656534) (lf 15034097868) (lf 15034097868)) (node (lf 136905641320629) (lf 8781587028970692018232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237141) (lf 963877533244899358) (lf 1237141) (lf 1237141)) (node (lf 1466539) (lf 819740902544556060) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 140754334187576) (lf 1728715) (lf 1728715)) (node (lf 1024123) (lf 135256305746036) (lf 1024123) (lf 1024123))) (node (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9298077842039919706156) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1108016360619688046) (lf 1597603) (lf 1597603)) (lf 3375389))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385069) (lf 95669054717996) (lf 385069) (lf 385069)) (node (lf 130306155323595) (lf 747682759690207244) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 7305658340891777351716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 639043) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 117661435084876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531287650685304900) (lf 891802896575283236) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9298276040563618382004) (lf 8560226106682844512324) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1286173) (lf 107213927071788) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 9297933719155262193694) (lf 8389107757) (lf 8389107757)) (node (lf 1826911) (lf 140750642962500) (lf 1826911) (lf 1826911)) (lf 9445872513900345131228)) (node (node (lf 11208532105) (lf 1117002669690388552) (lf 11208532105) (lf 11208532105)) (node (lf 8412634141899923931268) (lf 7527136368864564609070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1153029265873731592) (lf 15638241445) (lf 15638241445)) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3326247) (lf 286739) (lf 286739)) (node (lf 15637880997) (lf 954875282128011340) (lf 15637880997) (lf 15637880997)) (node (lf 98531217785703672605851654) (lf 1116988373556199470) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 8707800026287440527368) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188989884648439812) (lf 3342691) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3691421747) (lf 112161729380396) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 10403020812) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 9076626836764408348708) (lf 8523735087) (lf 8523735087))) (node (node (lf 46731190509587) (lf 14362632278) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 14227767374) (lf 1515577) (lf 1515577)) (node (lf 121510330671253) (lf 1062939682415673380) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511283) (lf 130855037943876) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10537312397) (lf 1116987273641295907) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 7822203200455068467230) (lf 16980123837) (lf 16980123837)) (node (lf 6376054863) (lf 16845946950) (lf 6376054863) (lf 6376054863)) (lf 14093884496544902529118))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 1117009266760155220) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 9298113876334496874550) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 1153030365653811212) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 123156980039726) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 828747553117241358) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315726417) (lf 17181212708) (lf 7315726417) (lf 7315726417))) (node (node (lf 99516339626117) (lf 734173611149213724) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 15033417824) (lf 1515703) (lf 1515703)) (node (lf 135804116164807) (lf 16845684774) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117028513516142774) (lf 17181491270) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1843359) (lf 95668451000366) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 9298122870339612098590) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 1130534362313244752) (lf 141302345490641) (lf 141302345490641)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3424585) (lf 11074117765) (lf 11074117765)) (node (lf 846771849111306380) (lf 95667980976156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595131529) (lf 90170356359204) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016073) (lf 8781587005880947834894) (lf 16712016073) (lf 16712016073))) (node (node (lf 95118293049477) (lf 10940022812) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424759956) (lf 109963377180726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750412361) (lf 1130511268542185492) (lf 53331750412361) (lf 53331750412361)) (node (lf 64329148440629) (lf 135251071254566) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12282224791) (lf 774708756708950046) (lf 12282224791) (lf 12282224791)) (node (lf 417835) (lf 774704906270769180) (lf 417835) (lf 417835)) (node (lf 614427) (lf 1130512370469748792) (lf 614427) (lf 614427)) (node (lf 141303956300009) (lf 1153056758496673872) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10773348927599370608674) (lf 954862087988478004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 17248559293) (lf 7084369473998944649260) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1130533264412213352) (lf 1876163) (lf 1876163)) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 100066161770526) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679437) (lf 1062934733338279944) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 7305649325995941199894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105863866925062) (lf 12214362166) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101717107957927) (lf 138551351017536) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 16845553686) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028053) (lf 134152767569976) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1515669) (lf 89620801896478) (lf 1515669) (lf 1515669)) (node (lf 2056347) (lf 7527172387765978988572) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 13154607172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 9076897093423981297774) (lf 2056435) (lf 2056435))) (node (node (lf 12282355879) (lf 1135007172595253302) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115941660810297348) (lf 7084360467899201519662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 1152998479547695112) (lf 7047258181) (lf 7047258181)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 127555698213028) (lf 1117004868713644108) (lf 127555698213028) (lf 127555698213028)) (node (lf 118210990497927) (lf 7527172400960118521908) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 130851011411976) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490004103) (lf 3391851) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 123156845821996) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323533) (lf 1130533258238197772) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040935654) (lf 108862657576996) (lf 16040935654) (lf 16040935654))) (node (node (lf 10182981059645083369476) (lf 15033172035) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023605) (lf 16912449614) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269653364884) (lf 1098968477287219236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260727) (lf 1153051260133146692) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551816850382935736334) (lf 1135014320024813612) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 783713205037154334) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 1130533262130511942) (lf 6375989279) (lf 6375989279)) (lf 115457101795695841518534718))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 3020251173) (lf 1117010368419266646) (lf 3020251173) (lf 3020251173)) (node (lf 57729259970569) (lf 900825487046672448) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 17181016076) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 100067638165556) (lf 134702591025331) (lf 134702591025331)) (node (lf 43435743043599) (lf 10403037198) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657385143260479568) (lf 107763280150566) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7822230220957683957892) (lf 878297595318222876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 6346391615862070296604) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 1130533259983028262) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 127557308317776) (lf 2039929) (lf 2039929))) (node (node (lf 1843393) (lf 1008901984982138926) (lf 1843393) (lf 1843393)) (node (lf 12953575599) (lf 6641611587432091074604) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 16846225512) (lf 17248821469) (lf 17248821469)) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 109961632350236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560226109437932765320) (lf 698136016694919176) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 135249460641806) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 10603749406) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 16845537300) (lf 5436448841) (lf 5436448841)) (node (lf 68727329169461) (lf 9076897053841562697766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 819744752982736926) (lf 14429905047) (lf 14429905047)) (node (lf 1548459) (lf 7822203199355556839452) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 16845832248) (lf 1810635) (lf 1810635)) (node (lf 136905641238713) (lf 135255500439656) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11611185285) (lf 1008913530995081268) (lf 11611185285) (lf 11611185285)) (node (lf 565315) (lf 7896071249239915102252) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1108013062084804712) (lf 1892547) (lf 1892547)) (lf 3244303))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 10603839518) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928820162573) (lf 140747891343368) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 7305658333195195957270) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86871016292486) (lf 12885450816) (lf 86871016292486) (lf 86871016292486)) (node (lf 135802102669463) (lf 116561655005256) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 1130534358420930582) (lf 14430134419) (lf 14430134419)) (node (lf 136905641074869) (lf 8781695115361749106744) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 237595) (lf 878300894926897196) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 6420241643651337650206) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 1130533261996294212) (lf 15101304989) (lf 15101304989)) (lf 14020088513050675347516)) (node (node (lf 15503646887) (lf 918844280247222307) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 819750794927980590) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 90169080578056) (lf 7315693605) (lf 7315693605)) (lf 3473695)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 127555698196616) (lf 112163273293900) (lf 127555698196616) (lf 127555698196616)) (node (lf 1035937878814244998) (lf 864791189248278582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 6051198665889813790732) (lf 7449927719) (lf 7449927719))) (node (node (lf 1646729) (lf 3482023) (lf 1646729) (lf 1646729)) (node (lf 8929043885775664726162) (lf 98967723868206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 1130537656284774412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040902830) (lf 9076689887159191650340) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339626131) (lf 16644595832) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405189058732695604) (lf 138552693194836) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1761367) (lf 828753601303609382) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 8707800060372300988486) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095695) (lf 819750793317302307) (lf 12819095695) (lf 12819095695)) (node (lf 1564735) (lf 7527091324072197799966) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1107994370387132486) (lf 14967038111) (lf 14967038111)) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 1135043456478969976) (lf 3020201997) (lf 3020201997)) (node (lf 12101532530700077006856) (lf 9150548936441364922432) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8121032777) (lf 6125057700878335901710) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716973625493) (lf 12080234548) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 1071941932995690510) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 1153030367398641702) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 900827138327379996) (lf 30238650327047) (lf 30238650327047)) (node (lf 16711622837) (lf 7822131141761518780444) (lf 16711622837) (lf 16711622837)) (node (lf 999917328870719638) (lf 1107976778201088038) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 135253889826896) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 352291) (lf 95668451393582) (lf 352291) (lf 352291)) (node (lf 12819226783) (lf 7527055302971760164908) (lf 12819226783) (lf 12819226783)) (node (lf 942181) (lf 16846274670) (lf 942181) (lf 942181)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 3457359) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 117658213859356) (lf 3154436111) (lf 3154436111)) (node (lf 1663051) (lf 1130511267736879112) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 90169885884436) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046286980775231620) (lf 11543273516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 12214845494) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159329734856) (lf 747682760361295894) (lf 123159329734856) (lf 123159329734856)) (node (lf 112434676557187076642734132) (lf 114361557975096) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 118209782210711) (lf 89620801503262) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564843) (lf 819740899323330588) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1107986671322202139) (lf 1827019) (lf 1827019)) (node (lf 1121531563521933496) (lf 17181802604) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413499013) (lf 98966986276916) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 900814488709169196) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 140754334613612) (lf 1925283) (lf 1925283)) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3473761) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 136350046027806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12249124497688531386380) (lf 698140415009931276) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1135037413930598572) (lf 135249997512726) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 783713206178758790) (lf 13690830883) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 13422805064) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 747687708499165220) (lf 46734814781461) (lf 46734814781461)) (node (lf 134705544077493) (lf 108864805060676) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302683) (lf 918828892922937388) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 7822194193255813709854) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1130537660042870852) (lf 16980353229) (lf 16980353229)) (lf 141304224719037)) (node (node (lf 127005338427527) (lf 963880282359513160) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 9297978763947629002798) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733)) (lf 3195173)))) (node (node (node (node (lf 1335435) (lf 3277113) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 136352529055822) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7896107283534492270646) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 90169349013516) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 112161863598126) (lf 64324987412501) (lf 64324987412501)) (node (lf 8707854107422429315212) (lf 698139315632504846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 129753378816036) (lf 909421) (lf 909421))) (node (node (lf 14295474325) (lf 1032227) (lf 14295474325) (lf 14295474325)) (node (lf 136901614297269) (lf 138552827412566) (lf 136901614297269) (lf 136901614297269)) (node (lf 12618104422856248672326) (lf 891803996086911014) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905775308983) (lf 129755660517446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1302685) (lf 900815587818102830) (lf 1302685) (lf 1302685)) (node (lf 8523358271) (lf 864777995108745246) (lf 8523358271) (lf 8523358271)) (node (lf 193520556818512) (lf 16846028880) (lf 193520556818512) (lf 193520556818512)) (lf 141304157438144))) (node (node (node (lf 9463472261) (lf 3162439) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 138549404876924) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 9150548940839411433544) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1153029266276384782) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887797121271134789636) (lf 3441023) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 134702859460757) (lf 136351522422836) (lf 134702859460757) (lf 134702859460757)) (node (lf 1712209) (lf 140754333843470) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 1153035864956862502) (lf 16309182643) (lf 16309182643))) (node (node (lf 10671546515) (lf 1116999920441557020) (lf 10671546515) (lf 10671546515)) (node (lf 2039993) (lf 711654511487467548) (lf 2039993) (lf 2039993)) (node (lf 9076798001593970114710) (lf 140754334040102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988130267192) (lf 8781713142954398154832) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1400995) (lf 900827139937992756) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 7379508371979579588652) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 16846340214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3359063) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 10470015004) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 10402988040) (lf 15772262603) (lf 15772262603)) (node (lf 8389501005) (lf 1153055654958497812) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789794827) (lf 12080930868) (lf 43432789794827) (lf 43432789794827)) (node (lf 65424633159703) (lf 116561118134336) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034097864) (lf 1130511268676403222) (lf 15034097864) (lf 15034097864)) (node (lf 139104664576213) (lf 1153035866164822072) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376981) (lf 1008895937332641822) (lf 12416376981) (lf 12416376981)) (node (lf 1466523) (lf 7822284264148849655836) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 891820488761327684) (lf 2056403) (lf 2056403)) (node (lf 1040507) (lf 17181868148) (lf 1040507) (lf 1040507))) (node (node (lf 10846928735012479320070) (lf 963877534855512118) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613893) (lf 918828890439909420) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130538762373087342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 532527) (lf 98967589650476) (lf 532527) (lf 532527)) (node (lf 114912724082829) (lf 828747552983023628) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413527748780) (lf 91270471270436) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161191059) (lf 1597518) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531287650685304852) (lf 1130512369127571492) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 9150688575524852891828) (lf 8707800059272789360708) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478020865789331144716) (lf 954857689941966892) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 774706005782396958) (lf 8389107741) (lf 8389107741)) (node (lf 6510338135) (lf 140754334285892) (lf 6510338135) (lf 6510338135)) (lf 9445872513900345131196)) (node (node (lf 15637733541) (lf 1117002671837872200) (lf 15637733541) (lf 15637733541)) (node (lf 8412670170696942895236) (lf 7822284274044454305838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 7674737322161552801800) (lf 16443613413) (lf 16443613413)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p34431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x434612b81e2a19f094c07b50cd809a05aa865c86f100943262ab84968bc7178c31c50c78ba61a62862c25903c5430e33b90c18ba61be285fc8a70f760222831cb0d0d0a2caa29ec3d9087a418a29dc53b0aaa14f2803c07b200d42f62738538a1771ad430285de90670f5c41950af85be42ba70ec02f0056387285cc6190a3a102285bd0a900b6223404387c390de1f0a181c62d00de1062180c30106aa0c0a85ac03f2129414e0d99052a15f06d485747cf913e1f3a859c1b503c642c683a8086a15f184403181e488270f6420950ad836a03e416b81e5112304f440187d991221f62166c075082d0b26166834d059142ae0a485970a712ef608f85750a1d1c0e22185fb0c911bf637e8c0d06fa2ef237ec37306da0dbc5e1467f8e06171437e467b8cfe170c33d50a98c1e18e2853c60903b542962818566a1471ad437d42eb8d6a181437d42e985d60ba41b4411787ae18240ed81170256009c0618400a1430ecc17d509f8bb6009a84ed0991e5d1a6e76c8edd0d363b6a84dcf331e5e1a6c79841c9836600d411e81c8a1333cd439b8ed6a12f04ac16350958142034a395c55906d11ca639485cd0e5522b61a488ad115507e60de862f03f13ff61d78ffca12703c411080a1049d42461eb85690ad61002847c8c5104f0d2441a88269033229440c508d8492094411080d0a1171c9c39282f90a6d422605080d0a10f05ec0ba80d0a10b13a4360489991522262841c0a101dd42060df8221004d419e02d9066a0ff0b640f24f5d8c3a101e1e884069dd33d7439b8ee8a0fb0f4403384089137224444d507b85160da2770c7331dc141e61a88363048d41de0de862b0bbd41d634a87baa0e70d442b3507184ae2a82837d06f15821b2455c506f8d961b3458b506d810a1fde3fb906b91521ef2407c89f101d41a634a8888a0cf0f44203883f810a20fc45387baa05f005c8175065843e09ba42dc8a510b5418e02183fea0c3177c3b386bb0acd22b645d88208f6322b43d888730b41228e1b883bc8f671ecc45143e5879e0f9282fc8a7107d41762a985650931416e0d981c88edf1d743b7505984de1a4a82bc61f0c911ade3b386b6a0ab0f3c2f3842b07c91ade35b8566a0a70a842f480390395414618987ff114e206a053c21f014e03b2827c6f50f0111d622c847481b305242cb819c81ab035400680d8a09b15c41f58498a09705c41d380e303251bc637886df0bbd41263af87090f0d411e1be86650ee5411643c887b1061410e3b285730dce1e12291c523208321843f647838aee1e0a81fc7650f021e0c35a85ff0bbd1ea602683fa8f4f00243d487a6883701e420d503d8b461e3481dcf7910e1106e1ec85330c5a106a81cc5fb07f114162f481c88a0314042828566a06f05f481ac59b036140ce2d484dea063029c13280eca05f0074077502d85260da2815c571093940a63778756a04f0a2c17e5025a02e2072811c3d9029e106a40fc891103d40861eb81bb009e009a80fc4e70acd407621d90108fa722a43e94cb9997232dc2b3501ba02e222a80cc609009e0ff241dc86f1075405e45487f6a02b06540795013887e4046311900aa01f03f41b440ad82f602b2806c0a901dd10561ec8414a0170f6420b500787b2401a159c2b30c0e1ae43805003839e009a3f4d0030fd13e2634082748fdf1ed43f7476d8eba1db242bcf8910ad4026327868ea00f18c420b5005837a07e2801c8bb10e1400608a8123004d3ffe2e986fa9ffb087c13a4ffb8ae214327fcc3d908353fde7f285a29feb0f64318841a9fe706f431881f89fe315ac26a8498907320e43e5c89f0f95214e45d88528fab22443ea4fef8d6a1be27f6c56b09313fae2b6838d1fd31d943c14fe7915220da42fc8bb10bd1ed63da88569fcb3e0c439486390f6218a430c7b310c13f6e7ed8ba103522cfa7edc1a51fb53f8e41d886f0ff93f862bb849e9fbf0e0c7d74fdd8c8e11523f0c815114a1f827edc19f16c93f6610f8fa09faf0cec7eac6470eb13f4e41b88a911153f460bb817b01dd3f3e13f8a9c8ee31b2c1bc87709f9b205445288b09f97087c1384fc98c4219227e3c21f0ce207441244fc58b821c9a7e1c5cd0ba61a3a7e0c5c10b861a3a7dfc7b711693ef6057865b1f5d3eee3138726917322e445d8892912b1ed444a4f9586f63e527dccf7911553ede3af858d0d0a1e1a7d3c3771f4d3ed61828fb386ba09e27d8c1bf03820da27d7c21f04993eb623085669f571d941c886730f093ea63ae87709f4f1d7436587709f4b3e341de4fa3905a1f7e45787de90130e2410f81cd1f42123c12447a58f4a202410e4fa1839a0e241234813915e204a7cfc3db07ba159a7cec8f511e6009a7cdc4e50a453e6606581d7049d3e5e08186c30a1d3e5633087729f270a2c7c8c21f07120da20c1c16f03053e3e1408a849f1b3e0c4164f8b850e0b92419c60507fd1a5e3fa8695914e1ffa07ac6950b961a5a079c0f3002a03d23dcc7b9106521fe3d2887f0b7d3e2644b88c09f0f0ebc3cd4f8589ce143a7c1c8af11593df63af8f7c9f0320ac7bfc8bb0fd13df62c781710d0a0eac3c681931ef7230c3f8c87b0fe13de645d88b89eef02bc1264f75871209227b9c8b9117620aa3dbc7b70fc93dc654880b916013dbe26585810b453db60b7837103053dae0b88585073a06427b4c45f092d) (ReplayFast.packedGroup 6 0x39fc7488e849cc339ac7318e651cda39842f3805f11493a462f388a49177411c03788bb1d1610ac74e47af9c721ebc74d91171d22386c747511789522bb2748ce570f5e3a6c57684a91d213a5e04d87a69d2712ac2548e929cd314244194e5780de10523d7c7af1c71386e03788ba8f5f02343d748e79d0a0c0474784a91cfe239c56547afa26a080c89a88bb008617ec1fe83ff02c2082c0b28e1b0f5e15c430f8e570a1e1574804849c9caf187c2fd91389c3739a470d8ea51cae39fc3edc0f90fb5386e1808e1b1caa39f474b80f90c3644b23d7c5fb1d361ebc31091391d0a0b2488b84a91c3f395c70f8ea2a22f39547498e950956387e1528ab68f5f39a418087af1c3e3a9472b8e7f0136186407c9116a2731d0c32447af8602386c72a8e931cfa026c07c80330c2e1eba89ace9b226a01bc422513788c202b267fccfd19fe159a7dac3b31f6944d674d8415108944b604d911780661ebe02f91170f5e398c16f8e86a22f017c3d788e785ae0b6473647af836a239c0f287af1009442623683e4a1e3017c88b50d98c22078a865d0cb21a5415623690549ebb38dc71c8e7f0c3a095c403c8071eb942ee30083fca1730ecc17e50b7a266187412b8806a1173f0482b50699f864472827cf8310cd412630f90089c7712a42538e3a908b3a3c2128e9c900f211440381e2a08f3a3c20f8e8a9d231ab47484f958faa0022770c631083122ee3118418915f18bc84548a980b242ca453c429216d045e0dd8116914b184483447db80ce1f6a44fc3d72259225e02a9116911f016486845b980c616e2442c3d72175220e03390f090f70f4485c487980ce4422437c7311dc114160d9850490db1d74823486b8eca413a434c589209111d62618474831f05c40c7419382e2064a0e3c1b3038d07160d981c4839706cc0e5418582de06120bfc16f02fd06060b7818087c70f3c1f143e9879e0fa20c8c1710321077e0da81de88130f4420441e3836a078a0f0c1b503c11e263af87888f1f1d7c3c7478b8ebe1e2a3c3c75f0f0d219e3ae8f948ee31d743b8440b87a2102a3b9c75d0ee51e363af878c906b1d0486c47f3906a1fca3f3c8350fcd203643d880c90a321ec43c482990f621423e2c8290f891ebe43787ae908721bc42147d190de1f42427c897109d212644b8848908f22944234815914a2052326c8af0c99202e457880a869322bc1a4484d915e2132408c8bb1021205e45d88168f5b227c3d6428991520a223e4c8a90f911e8e45387a28c9b223c32645bf910a16fa411c8830b7d152643585489023219c2a4480d90da1522405c8690a910d26411834885132044144421d901a08723d6c80b043900263d680088f571eac00447a38f4600223d7c7af0011430e3ba85ff218544ce30e80670952101a898c6290825442e030910aa1a7019c869430387b20c0a166c3d90599429e0dd90a6a10b1d9c84241c98bde07227aec0671eb903660bb80d88f071d943c1504b8b1e412a3d4c3d70f5140e61eb9038a06301cc818410182f20402360c7670d8108ae0df822a88cb0f6c232418b82ea062a0edc1bb03b50fee1eb83fa88030f5c20046598ed219623c0c7650f011dfe3b2877e8efb1d943be441987b2106214bc1c1052d13ce1ee84f2833b05dc0ce47858eca1e12897c37f1f510ff61eb83fc87f30f5c1fc48a18c5a22827f9c07b1fe540661eb90189f5715dc7d54e3780c2019c71b512d89160ff2895c35d06ae0bf2894c4e70a69449e09f8026a24b1e84373879e84a31f4c087424b84960d3c1285123887a402a890c06f2015447e314900aa1d7193c33a4f938c0243aa412c3b31f251f963f2834910f62092403c829100d44763138724a0d31cd404590690c7113f627e885990e622bc42c511b8062021a852c18d036103fe07f85668a0f141c8525119836a098c0f143e7879e0f9a0f2c1b503c943662ff90d8a18b06d486251178c22434288ac0751ff143a632885669feb01ec7fa50ada0ea020281ec52d21d1221e40385bf1052221a20bc62307b2105a450c3d900f214cc20c489d80c642b2448c5710a1d22065de81b0882f107420b46138b0640f2003c613000d208616c905101151f3645387cc8fb70b7c28e889121a51c5645d88210691001e3258715113a2284454882911021f6c2df80070279444e32185dea1c3188c87050d1836a4342888c6b50e49443e0168086a21b17dc044510b8c2a12cc203510985ae434a883c3d90c46110420b50e58e2a439440345158e3e0c02288c5110a9a1452882c383048d440e38f853a87ff0f5c1ff5101880e43fe07388418f9e210287ec5c30d2543ee2ae85570a6943e685083b321ef0d7413750f5869e09ba2dcc5b90b6a0b5c0f250eb87ae0124875408b836a022a879c5cf0ba2009a878c3d105be42e486990cba196210a877c059010d20de41b88a921c543b61ec85f7009210ec875c49507f9124e24984830acd43862fd90e0a1d3149c2b350e7830e011406842f78d720da2179c2f305ee0da2872c8291141438e3de8082a0ff06d402c808b8c3641fa044c64f0cf1000604480010115438621d8648a1bf0f3c01883e6a1bb193c34950db8c3e1a4a860d0c10ce9436635a87750df1435e1138368a0d741ac41b50d5836a186c16f81e4a1a706d430e81e4a17f21cc2cf47ff836a0b5c0f290bf0ffd)) (q (ReplayFast.packedGroup 6 0x4a5605c8184a527079c948c32704294a3e092928d866605aa945c3dd07b214da944c6010bfe142a943cfa50ee54a162cb871f02ae14e2170c39905c20ef4417c819105d4a0e3b486550acd4a062c1875f02de202a93fc4e70a1949f61128274a4f70f5c1ed84968de71b8437985dea4f3160c8e59277a076168293ac5cd0b821bfa8e5c3a5239549ce206844aa4e3181473483ff24df03240c5526d8aba155c29c526b832649a63f485a09e2b137c24d4efd9dfa38142118f14a4cf07b418052658ca21192931c3930f01491e2bd9246a4c30474164525f83d2083213bc32703da0832139c27706ae09ca608c1e70601302e92f8c11061a302a92fc30f0612308292ec11f0a19496e0f39259a25609c28eac78b23aa1cee187873aa4af1c247cd524d8ada493292ac4ef0201494e2a6853890b7216c45852518d0e493e1d585910f1947f608191fca49b1e547f4524b8ebe1c2c143908f0f1503f635e80fc9f13036c7c447898d0e1e22924c28706160aa28e5c5832395491e1c98fe8a48b3de49054347868e08bc1544fcd8d9e3f32921c45908ed49063c8923f8dd21e0242dc85b09fd48f60f990a0a47719fc7af5239873e48262c49208a46f0e7c3c5520b8b1a482a91ac3790d9e3ea2919c58f0756482a918c1cd058548be3128648a45b1a1c3c6522b85160b1a914c6e72439489e2ab849ca44b18041ff52238e0a04c418052218b22473290fc55d093948761c88791243715b43c051c1a38211ca90cc45908e5485e092850e917322e4357521583ba0b8a7e6c3791f9a3ea2909c8190fd9484630283fca41f3de43c6520d89d6040242ec7e710b9482e342878ca4131c243c5520786fe196c3b95205823a0b1a901c775049148060e682c4a3ff139c29b473b8d9a1cea8fec6c3058d47ee22c84baa3f301cc01351f7811a085a8fac8510b3947ce3f784ba9d2b189c74a51f187561e2c8f7cf7b032547b6316841290af215c25a51eb8b1a11648f151e9815e196c12651e78d1a1e327e6cfcd0555479645e8f830ee1478e3c68857097547861ae8248a3bf139c28551dd815e05fa8edc6c91f514766364912ea3af3ee47d451d58f6622fa414c8291185474e40688c288f302e423c51d1875e09d28e7c7130f1547361d291cb8e161e2a14ec29d0e294726143871488f30f848e391c508f1471e1ba80b9021a05fa8e2c84f0fc5218e43188c2a38718b489051c1905222d28dfc4650acd46f6459884f08ed46ee1118674a373142c8dbc04d217546d62ff86fb2367174c33a4e6f82621c1417f4df183ce09ba6f6c079082937ae7378ded00ce01946f54ded9cde37c40318dec9cdf015c02c805b1cdd46c62fa91529c37110470d5025a2d20a8c81251af80aa02028bfd17f22a10626022812f02ea06242b351ad8f761a5443c51ab8c3a078a07ec0fd052d46a62149180a27f01cc89f51a7805e41b48c8517fa2fe1ff28d2c0a101e1468e03a911e9c3f13ec70f51a18136077c8cfc0e5233b04cc3d3519b8f76466634a8896a18f173486341c5854207128c3c609230d465e2f982a701021fdc0e551958d720a5a8c9c52f1ff146462f49152a31f18240278400a31b20b41de518b8ba6170c37f5189805601540425187809e0ffa8c2c0870f7a405c8a944a18942072a8c1c439113d4606446917f8f8600028bec5fb0886227a734c04d1cd1227e024889e8a930f9c1f284e508ee213c2a4517b8bf64572862c617218945e63dd8080a2ef01ec80e51758c2e223a8b4c2a322d145ce2fc874b0c9145c63e18080a2df01e4808516d88ce45ae2fa83e4a2bf188c8af51698be6072a884c5f52211459e30a802b094e419a8b2c125058d458e22f8658a2c30a2c17f5025a04a0c4a250c4a1021d457e21f82cca2bb10ec1fe515b8056456602a883f2215455e3d187c70175455620f8e6ca2a700d411b905aa2a300ec15081caa29f018c16b81e4a03700f421081cb203642a28a6c28b07660bfa8a5c54b0a7145261c48faea28f04947c25145828604028a1c0670c3a43128a0c35704991eae3e587aaa20f01bc88344a18faa1fea24dc49b0a9e128289fc26d0c56401289ec3b505fd44ee39684f10d7a040289cc8710b4144d61d683caa25b16844058872a1ff0184885825b21fd44763568e9aa22f0a2c16150f9844e177a85bc5090801415612d8aa09ebb172c33a48398bda026c01b823b017620e41f24e9d8e96430a74acfc30e593a4e2b6877c9d231f7c7b64e838c523fe2181c097060539f62b4850c9cdb017c85b4e6b8ad6125a733c64f1109046608c81009cab179439b86389c7300dc82a4e1f8be20f9a3d7c7af01cd239e02188bb8bf60ff2181ce391176395c18181611d3605a410188e709523d72473ce831cce39f416b8257158e43e454e48bb9d361ab474e4845814a0342181ce9b117638e4181803f02c23a6c72b88450bf60ffc1fe857104063a6c42281691d0a05944738e6b0592143c70f855509d206bc2d98e550e8e4472735ce6510893956742884511ce3a4c3a38e609c3f387c26384a9157a39541528e949ccb18843a191109cc32adc586830f15b91f3e14881008f5f1f3c3d543039c723a6c3d788bb0606386c7304e638a1a157424c43039d361ebc45d83031cc3445c74743039d361ebc45d816100de0c0c77081691cc201747458e9d1d4a) (q (ReplayFast.packedGroup 6 0x4a86001864f10aa07fc8098d372546316495052a3805e00ac63c52a182f605dc00185f70112193c42a80ef03fe119c69b92a100b64a8c67d8c81046e021465487bd0f9220e2951d2a100b6000c32785f7011221540ff8467010a1ef47f383e50bea3402950d0131b094a7e26b8daca1ff135c6d6800306a20d8c12381ff0c9e215630f88549c3b317c62ccd670846361226bc00306c605e41a8817b09ae43fc70e8c592042091c69b4c59883a447c62c9299885e359a62ccc590842315270ecc5f02f605e426b9299204243fc20e84310852321470e8e9b1b0246448d187fd195a4a6e3e191aea5334a6421784311ac54a6662e842b18a94a5e3518d70a2e31ef404044d789ae43fe3518db4a1e71a8c6c844d78006135c3278d85213f18a434744d7a13e05ec0bc90211ace317c879909f190e00ac02d80850f7a3f9c201817b02f2408431a85e707ca119c2288dc10b62135a84fd09f190d34de3008d36a13f317c84f8d00a1e71ab46ce50cf84a632ca859c6a31b49427e8d386a300b201546da8d251ba232ba81cc09b096643fa6e2c6272011363631490089a6f12240444d139a2618ac3138d369a2737743178d309a1b193c83b4d0787ae0f6422849f782f205ec4fb89f9004d33563008bdc991b05e40bd85d9213d2f7624483fc97b705e40bd90f292fb1b9c287446988da2a1a001c0031b61112602b8080800711a41a88363049a15942a98c870476000c021849f17b62f744be844925352f7611d8d0697b7154c0218565093e321c021823b09b625f64be8a868007000c62f4839813602ea001c003190d20de02d817b02ee03dc1368c7d025b18744bb4003991a11a40148003025a20dc02d88390d5232c4659825304da34a430e81e312ee200421190171ad607240278d049073016c01486a9107235ac0278d0503922f0e8b887fc9073108c41c4837906e1aa46c448378c52402c20e8439106e3f443548cb0906f20e494d412d80061aac3548da0800732342348029025a17bc8a987fd0f862f0c5e085ef22a61ff43e187f90f9608ec0148bdb083a02040018055017611bc41b4bdb8bde454c3fe87c30ff21f2c11d91852312000c05d846f12fa32b46c0843b23452f0e096846920262f0a5ecccab1b8a347a5e1c5ef22a61ff43e180291b0a2f0602d8080968302ec0018080925f36142138d9c906f32b48d18d80825b323411d846900520d441b1824d0aca05e42a9856102f636340969021009617f40e98207093e20dc49784711a82346c02c80810f761a540458d790d6a1d0c28686fe925f05d45a08bc10aa615844978ccc906f154c2b2849f06a205d42b087850a2620dc5e08b4117ba2f64367810d19a920de2388d411aea3314152865f178504b611d807f00520d441b1824d0aa6158467b820d00b220dc3c28d0d025a119c23890b319f6191c026850f207104b630f807f0aca154c867812d093e1c0c3a88d12825b2f74689875117b61c0c36586c900a22f040968bd8906f17e43a790b3106e433e3558e9a906f187c381864919f610742f6883707c942ce30f847108de33ec3818e9a9b1b32340ff8d8d1ba305ec0bb8dc584da03da6c6c23b08d200a46518d8d013637443de87c9017611c467d84431b89374601491ae9b8b119c26b85b11a2520e623888389b1b0d441b1824d0aca154c24e8e9b08de2a1a696c0ef04e9341e2388a86991b1a7c6da496b8b0a49aa4a4c0f7197124be086850d17b111a60bc817b08d225240dd9021004e25ac497823b216524be2a98565093e0d8c0ba8359191a374468382711a5a09644d280b9125d341e0ff86a31b8925ae1a88363049a25240bd8179037636324a4c46906a20d8c126817906b205ec4b5894904e206f46838026a1671a7c6484d079a0e23624a4cd0702f205ec94c89491ba2096469681bd1b1b23640134949a53205ec0bb80f702f205ec6b681bd004e0f5c4a44d079a0e4a5c646496b88d20d441b1824d0aca05e41ac855302f6127c1eb8027037a09c46598d6d2532341c4b58c8c9a0f08dc11d8d069adb35b412d82571a6135b62b2855b0aa615846528259197132ce0bd817701ed319e68d8257195125ae63e8c7118f2095c11c929888d311a494f817902f625ac11c823b18f206ec0138fd10baa173c1b1835920b125de0bd817701ee094c859496b86a20d8c126929f08d225ac2a98565093e3f444bb4c49873a0ef24bec97d08de11ac640497d990a11c46b1497786c605e41ac817b02ee09bc94c8949004e25ec4a38c4912ed25260bb897d12f22524624c0e3195211c4638496ba53e05ec0bc83d7004e175c2e8885586c60d6434984bb9fa209ba234c17902f6323423480270376341c11b835106c6093446a446986a20d8c126929f1a5a3234340817b02ee0f5c1ec8d6d1b1a00dc30e806708d2341c11b85f520b612ec3fa44699a5a0f646c680670c3a0f5c6b6803702f605dc2348dc50412319c21180850f7612ee34a90d1196511a669683d91b1a019c30e83d71ada00dc624836302da05d41ac84210bce433c41d884307ce0f9471c8407081211a427285871016215425d80db04ae09bc49780b912d5433e033861d02f605dc40290f11967078c8678cb2a53f05e40bd81bd0c56009c94ec5d50d1d4a6e3548d6aa53305e40bd896b12d2009a94bc23918f121ae2b9838d10d5) (ReplayFast.packedGroup 6 0x6f483b802707de32543244bd5a2ce3f9c116802b0aca05e42ad85530ac205ec8108499221a35c41f285b520ce12a465c897703fe34c25b3c237045a15940bc855302f633f48108499221a27be6c890c503fe347a42ac2ef09ae1eac227805b00b2347c0ff8cfc810700ac041444f8aca05e40ba855302f6322c6318da11b1200ac21383d100b621545ea82371a0a06ec8108499089e35ac5b389ef13e202c4013804b19a2438c7f387a7020e0f8a5eacc8b18c636846c4885500b6109c015856502f205d42a9817b17f634140dd90210932113c6b58b6717aa27c4013804b03ae3344607810d010641ac1f14bfb90aa016c213802b02f605dc8b38085230a37243de85b50f9220e4658897701ee09b4694485580b6109c015817902f611b46b590211a0a46142da84c520cd1eae17784d7197636843d586a51b911eae17784d71976318c6d08c8b02f605e41ec8855037a009c01480030aca154c3d584991ad6235c682864f0c06377246bc42d17f51eae001864f09ae32ec645817b02f20f6442a81bd004e0d8c1a886012042091c68281b3046e19e40268cd118c6322c014817508ce0fbc1fb91a319622a2c52288d700aa026c41c81070f5532ee0bd817907b221540de802705de000c1b1835106be15842fb8cbb0c9e41dc0ff82470cf219dc82e83ef21c23b8438b90cf8db21b0265dc417197540766b3842d1b3932ee6438cbb203a215417790cf1ac600043de9017236207fc74d50cf8d4a36d25dbc5b3079606c25dac14f02d5215642a841705de215400185f707b215940bc855302f62edc3278bb50376408401384991bbb073c33c4bb5800621545db864f05de17dc2b2836306a2154c1238bb51bb3126433c4bb7976e32ee1778c5d18d31a946344bb785de215400185f707b215941b1817906a2154c0bd8bb718fa01646ee8dd909320c4404287bb0d2a431465d8c909bb337745db8c7d00b221540bc817b204210ec6ec92a319223ffe0429075218937765db8c7d05de32140bc817b083a10b464090211bb24a8c5ff8c90976f215420b8bb69bb30d441b1817b02f24084123885506b2468c870826f041a0cec23c4cf9809a332a5ffc059215a43125dbc2ef10aa000c2fb83d90aca0d8c0bc83510aa605ec5db849917fe32ee3278679048e06ec8014c958db21b043a3878097ff00ac6928059010a1eec34a90c51b692eee0158bbb1a46346c67b8bfba3623f8c8844bbb8056016404287bd0f76405c34a90c51a1646c46b84bb7a03a21525dac43b21c2083419d8ddc90ab0bbc26b817902f6322c6318da11a5221546b590210421215602c802b08da10b404287bd0f763f9c34a83e50b6a223c0f190cf19610bbe26b82ef1b591e5e63e8d311a3e40e465242ef90aa3f441b1835904ea05ec0bc835105de091c0dd81cf03fe009c6b688dc8e0709c46594311805600c464042ef90aa0d8c1ac82ef1fa209d2177c85500061c0c62f82ef062217dc6598bb50f2e35b45db479786a20d6431282010c920f2c3cb84de976f2a748088c58976b0bbc659885500061c0c62f831120262edc62c8bb4976f09fc0bb827d179a2dcc34480e3196d0c4600187030aca0d8c1ac8ff11fa209d4188847988f209fc13e8a8288f311e453e431186c60d6413a843f083a000c38185f706a20eec5db8d6d0c4a0804802864703fe0f2c16792a319f200043e0881f06220a645dd877517cf3ffc33b4bbb883a4a8c94f4bb782ee2a9c5d7ca6316972a847b788711ef248cc55642ef80061c0c2fb817902f619e42ea85d7004e4a84177447985022a6a177c0030cf6154c1a882ef0f0205ec0bc85f70cf217542eb80270052172c3818c5f10aa12fc32d836302ea0d641af8561236e07fc02581d304e2144c64a86490e8e1e4c87f82fd1ada2ed45d78bb317fa2f9c5ff847916952ebe1408bb717622ebc5dd830907c235025dacbb505022fea64ac41d087e32cc00087bd1fce32ec64092a5192932ee65d92a51ae2357c8ad8ca8997736546ec915b19754a9670f8ccca36f000c177817b02f217dc33c85d50bae009c014870318be46dc20e929fa53e34028dbc35105de000c381817b02f217dc33c85d50bae009c33d85530f02172c62f885506c60d64324820d0e8e1e4c87f8275236d4a7e21f8cf900021ef480b91691aea46c464a42ef82f605dc07782ee99f331fc6a28d4119f2016c4bec5f523090bbe4be843f0ab6000c0bd81790bee19e42ea85d7004e172c2e987030aa61584323929f0e4e3994457853705de083402581d324fe1bfa94fc36310aa0d6413a897d087e000c0bd81790bee19e42ea85d7004e172c381855b06be15840bb8535253e4a86103816700a14a7e8db82fd041a056c025816aa36f0d641af81ff200a46dc028497d800619ec3ba817b02f217dc33c85d50bae009c01485cb0e06317c42a836306a20d641af86490e861d3c1e5897d03fe014487f8275200a46de0ae82fea1ff457c62c8ddd9f1e2b624bec0030e06317c42a836306b205ec0bb827101da43fc6ee8d31196e186c4be50ff9a7a185c65e897d80aa223c40287c32026316404247038bee154c2b08489088646dc1fc86790cf6172c4be870298a323740134c4f863e0b1a42ac0030c9e43fc69b929f0bee0224233885503fe4a846268c5118aa08dc8d880350ff21f2c41c8dd1189d)))) (q (q (ReplayFast.packedGroup 6 0x4b404a817902f600dc0dd80410412009c1ec81c502f205ec2228f9c806f000c0968095038a05e40bd80370982235446c8836806f321c01b82831a02119c8d882370ff21f2c41c8fd1195d215629c8e56850704b40488282888b359c6d684211b090a0e0bc817b0506171c2e480268507000c096836302f20d440bd8445004e175442a8209050521560bd8179088a009c2ea80030cf205ec0bc8445004e0f645ed8003025a02540e2836306a20d6412381fd10aa26846af8d1b11ae09c46b88cb304b2269c654485586c60d6442a83d91b1234a41b1835904e2372465982591962269e25989a893430f641b18359134e09c46598d6d1342108487949a797b6235e1b1835910ab3f4413790dc888b000c1b183510376175c14141c58c02010c2228bdc812b04b40e281bd1292000c04a864f0aca154c24c836302f20d440bd81fd048e024401385c70cf120de0488026812b215404a8c8b08d31a8c6484095825a071442a81fd106e235c2b2812d038a154c0de8949093221541a8836303fa091c41b809508d22a2204ac1bd02f205ec1ec8631004e025480548379b4a1a8c6d04469906e11a46af84a71ae126962e385d50cf1235e11b86a51a15215609682030389130642a8c80889f0cac0a7871f05fd07167e881c485df15942ad85530ac2320c11b8cfe838b0d441b1844f048e0714096800306b209bc46b82ef1ada130426b823712fa46443fe883b134a38e463349a591aa25224beccb104ae34a226bccf704ae328a260c64f21b50bbe46b835906c609bc26b8351089e091c096817505de17444b4892d046e02e467e89a322464172177c1c506b20d8c13784d7025a15940bc855302f6252424c82ef0982009a4a4c17902f60f5c021802691af0d641b1826f09ae07140968c8318fa31c412b83d902f205ec26088db004d13062b285530086126454f8aa10982025454e44d7838a0d8c1ac8fd104de135c63e8c71095241c226bc35906c63f44137856509ae0d442278247038a04b42a9894912fa126446b89a5046e11a24d2ccf71c6e328c30e84a90136095c880497d86b20d8c137817902f6010c5ed80270bae236c3498d6c929305e40bd841f11ae010c5ed80270bae1a4c6b68969134e08dc71d48d799f632a468d82370952095c5dc470386c60d643814855846e33ea26bc5d506a20d8c22782470006171c2b2855307ae3762227c1c5025a000c2b2836302f20d642a9817b03764084020849917b6009c1778fd104de113c26b87aba1ba35b226bc9a5135211b42548ca8889f31f463884a904ae26a2177c3d91906357c23688fa8507091c33c41c59fa2348c642812d06c605e41a8835902f609bc656825711ba236c0138041048e3a6c11b8a7c825b0d8c1ac817b02ee0bbc3d582831b0204b46d281c504e2348c07b8259195a12cc55041c585de0a0c62e87ab1b02016c46b8c8509ae113c0bc817b037a215474d8237040235240e28949004e0f5c6b1842312f9252602d8949009a108c6b141c59a92332c5e181c4929308dc04291850f7a17d480b8d63038a33e242ac2ef09ae1eac0ff844e825b2154001864f09ae0bbc3d5844f0c3e1a4c1418c5d1b02016c46b836306b22524137812d1a45252600184d705de1eac227836306a225240ff82469293193c2fb910d0cee2fec82e485585de1eac141892f18b920fe6af805b094e12a46b88ca90c9e187c349826d025a346a141c283107e235c2628854906f20dc64148d782f205ec95190210621215641f87ab10aa320c213800320ce182c30a90091921215626b82ef0f56113c141846d10aa000c35290491ae1215641f802b05de0a0c23384d70f56113c001836302f20d440bd9021048e443435284cf1a16364402d90670b6a461241fc28308ce135c17787ab089e000c1b1817906a205ec626846d18aa4084123910d18d10a0e1418c5e901f0ccc106428385de1eac49782ef09ae1eac2278283101e320a41bc4a71921203e02d817902f6203c63c90210622320404287bd1fce0f9435285b51922419c254883718e1203e02d80030bee0d8c1a881c3005e091c04287bd0f763f9c82f916b19021a94648864f221a19dc5fd8c7d226618744bb8c708507135c17787ab089e000c2b2836306a2154c01582830386235c123880f0932357c88691671ae1203e42a828306a20d8c0e18247150e0f5c1a883630386091c0bc817b101e2354013480f86a20d8c0e1824707de2a12141c2ef09ae1eac22780030aca0d8c1a8855b0aa61584141824719fe016c01585f722ce021468587bb0c9e443482f867720ba2fec5b3428390aa00ac177800309ae1eac227856502f2154c0bd9021093220fc0ff82071a3e351402c80850f7a1eec3df87c90d2a203c41c90c5050520fe015805b107e016c2b282ef0aa605ec0bc90210932215401584d70f56113c0018bd5010a459c3de87bf0f92203c41c828383fe06ec0bc817b1292193c30f910d0d26073c0e68253004e270c14189f1061e191c5084bd580562f524a4c56506c6156c1ac85530ac205ec0bb827112912f5602d81ff040e345c899861d12ee329a5b3c05b181d215600087bb20be1a543de8237045a00ac177800309ae1eac22785f710aa2d9c8b38bd51a16193c886867720ba2fec607ccf7226618744bb8ca297f70f5c30f817906a2154c1af856102f6) (ReplayFast.packedGroup 6 0x21ee01b816d0ec20f6443d8c6700924a5a43dc03702da1ab43b080951b6221ec62390b290f7346c5ec805910f60212623c601230521ee6b68c46812b36c4005805300f601d404a85bd010a346c8cd8ca88ec31ab40b680371b620d8c0ba835902f621ec3b0800b00a601d41378095091e04b406b822d048a021463184d7188d025604a8d228ec321ec0b68db10ec212ee1b18359097604b204ac09519591d8643d8bd91ada1d8402a8085188f1eec34a90d9196521ee01b816d07b2319c0228ccd02da0f646338037008e1ab46d880010f7a3f9c80b887b1c3e311c6d88d011b72141628285ff045a0222623c07b07b2319c023807f06c60d645ec82751fe60c9c10b4bd981b61d8635185650ab6154c2b08fd1197115260bb908288d333ec6628603048a076c15b821482db00dc234816d005200c43568c8b1b6105b63568549015e36c40ba817b0ec2016c04287bd1fce21ec06b824502da322a43dc4671c72220a3b0cdb119a236022a4cdb10c9e002c43d854908ce1d847f38e390d5a220a43dc0470092002c05785650ab6154c2b0822d0ec23f9c80b850519fe05b467d4761a1c605ec0bb805b00b201545ec4549808e011402480af0a921ef400045499b62405c2a48cc519f617a40e58679054e17fc6ba45499fce36c40b68cc91c3e36542ff867882db179c1e7816d00b6183c04290670f76417c20485490ec21d8c62381b310fd11a601b887b21e602bc6d8816d02ea05ec02d860f20ce02143de87bb1fce405c82f84090d46312c64a85491ae211a424a8505045a035a2a4c5870bce1ab42a483e4992b312c2c380af02da01240238d711a16179c8b586ad0a9311642a44c8ba10e220e24784951ac521ee6d88029006200bc351846982ea05ec6b88d0b092a0bbe12280d6812b466c042403780060bbc03980371966000c1778073006e36c404a887b1106322c01584689917000c02980850f761a5486c82591b69220e0018053191634a46e4802b1ffd00de04a8db1006e21ee6ee8cf91a2e362201bc2ef1b62193c001807100e602540298883006e320c68f8ce1005602143dd869521b242bc1298cbb1b2d00de0018053012a0bbc03980711b62193c4418c8702ee00ac04287bb0d2a417c43d8cd7006e436243dcdb10c9e21ec64a90d904a632ec6de4c958d0236c46899008910736246458d2919d200ac30e8883010a373c3dd8c9519750bbe04a82ef196236246558c831b62345c8c487bb0d2a43c468f80031bb243ca68bc4311b0210742178d171abd32c60018053196210a43078e3b190e00ac04290670f76417c7708e670d4632da733c07719421a047334ee1800601dc6d884b31cce37646764e6780a607746d8887b1a2640246da4e3b9c7600ac6434e3b995e10a40018053010a1eec34a90f11a4938e62f383e49963000c0298c8b196200ac67c80850f761a5471c8ce900ee34a430e888e9c7332c46458003012a01fc098807d1b6233e481c8dc91bb318ac3278dcd83d21a4a177c0950006014c6d8836306b24a8c6ee80850f7a405c1778dcd03d209ba177cd8905de141467e4dcd800601fc10881f100a64a8c6d880951bba02143dd905f1b9a376464091a708d13736001807f042207c403b8053254636c404a8ddd010a1eec82f87bd202e00646828c8b196233a48d89185207221ec6b585f31b92373c7338dcc9bbb41e467c8d89086210bc6c08d5f1a6e43ca67cc4291b593206651910b1a15225e2599066812b000c03f807b012a08422dec43919a902561ac800300ea0d8c03d826f00f2014c03f8db1042a320409685bd012a32dc3518cb0812b02543dd86951966225c8ba8dc8996734a43518d3092fb10e468b45bd9b62107468b8311196616f42178d1b19ba225c40287c3089116f66598311191633a4694897d0b7932ce658842f1951320603f800300f608541ac807506c609bc03c8053190232cc6588431195932ce67c843119c63214691802b196533e66458ce91a5225f401585bd813616f2640c07500f201ec0298cf9191633a46588d2912fa320267cc05300f601e403a8c4d19f235b45508ddd194a32dc6388e3780562ffa6eec09509561eec8cc8d30989b32b46718c851a460254015809b1899376686e8db0812b02148c480949b433fdc3b94d178912406267cc12d1b6133c6005803f000533462479086998305e40bd85d50bae009a65dc6270d2532561298c94894317cc15384a09967026c12b85bd8b7a45e264ac69503c532060159189013616f43dd4c7984ae0b5c8d7907503bd1efe3e587be98e70d8c1a8817502f6034406a8047049131a602280ce98cf05e40bd81bd00f6009a631c5f5007a41b482d4c5d8a3a286262ac07508a531363dd82570b7b06d43e6869503c6077c07285bd02661e8a607c257153d2fee2c8819297bb36948628d2297ab0dfc3b94bb982761c4c6784b679f020ef2508c9a1095612a46c849f7895632424d0c5650ab6154c2b08cad1972129c65548d782ea05dc0d84837877606c2260cf95021d0a0e2558aa0825b18a486e4095805a059c639403784a603ca001c12d012e000c0968095038a0d441b18037048e073c5ed81d103763234141866b0bbe0f64102820903fa07340ba855b06b20d7c2b0817702c205947fd844505f614dc4fa893712a626fc4ec89f7021a04ec66040378006)) (q (ReplayFast.packedGroup 6 0x328416b8ca68623000c029820725460202177cd23194a12ac698416d87b200046338d25006e01fc1ec800118ce04b4001807900ea36c41ac836304de12a417785f70c461074324816d00a6156c2b083110e9214e4209431199ca31e46a6416d994a2ffc65b412d80fe10746d88f93203a36c40008cd080ff00046d880370bee0d8c0bc835902f605b4177807f07b2188c633843f22be09bc324812d1ada2674013805300f233441ac836304de35b44cd899f06be02143de87bb0d2a1f3418890c518fa329466b8d3d0f2e1d4417d8bea862315942ad85530ac232446988cb9234233b203fcdb1006e00040b682ef00fe0c440018053010a1eec34a88070ab601fc2a985650ac236c401b800102da021c6af831119060bbc0018053010a1ef480b91b119fe1eec34a870313dd0c466688db082db01fc188816d1b010c4618883e30a920f640008c6707ca016402a8ca487cb0d641ec800118ce0d8c137817b02f20f8c01381bb19820c4401b8db121da188c349844287c70c4401b8db121da0f640008c6706c605d41ac817b00a601e403a826f095235b42218245040e035c23387ff006202143de87bb1fce1a541f183e50f5613d42da8e9d03c634f23ffccdd1a3635c46a086170ffd1eae01883e50b6a17c40f18d348953188c86e444388861a946b18bdd006242c2221c17502f6342c6b8802f18c6021411687bd01ae3f9c8b6431180fe00046d880370bee0d8c1ac8003003612a422187ab18ce01d48ae831104de41e48868d6d17762a844fb8c708f57000403f80030952014c6d88037190600ac04287bb0d2a1eac403c0731a3e43148248d908f570d8c1ac8cab0e063644508827520a90c46000807f000612a42218053003636c401b85f706c60d64633807900ea45741378311010a1ef410387ab18fa31dc6388c7918fd1eae1af835905f605dc3d58d1b19ae32941e7846d013623dc536919d15911eae41f87ab19ba201c650483f9a82329c403c46d181d1eae1ac835f060e0b5c63c82fb195211b456444a980a6006c6c08c8518ce01e403a802b1a46338c6268cad18f23522221c003003600046d8803706c60d6422184a90c46319c03a826f0f562a72254c07f02db00dc0b68db08887417403f80371b6210ec0b6d0490d4a364203fc07f0056321c6d8800100fe00bc018844302da33ea221cdb10002101e0ba817b048a033a177c02f006205d40bd8087062233ec24782ee80ff00046d8844319a212a4221805b0806000401b807f03fe201c04287bb20be320420389a11422442c6d2440780b602143de8fe71b6205d40bd9067080e185411680d708ce12548b58d70900f05dc282c073210501fe1b1835902ee09c407985050806419c4d08a1100fe348a254c4431b6200dc2fb864f0c3e201c33a867708ce123c24a822d048a12a46d88495091e187c327869304a621ec0f4883e90f736c424a805b010a318c3dd8d1b0d2a46aa254c05b1d3633ec04287bd0f763f9c34a83e50b6a419c25486931946094c13691ab19ed201e6d88001100e110a41fc05b010a1ef480b84031b62416c63185b51ac620fc833480782ea05ec0688673019d110e6d880372092110a381c61f0c9e0d8c1ac870320b11e5e04d919e8e07187c3278dcd0005110e02d80850f76417c34a80370e06110c3cb85b50c2a32448c281ff19011e5e8338db5096632ba381c05b010a1eec34a800300e636d48628d248a0b185430e8d308887100c3cb8d6d2355105e1f28fe320b5021e2218cd48003002c0018047008a012401480370002105c381880710f60804282805b1106223c44b808709761eec82f8c80912f35c48ac8ca8911f002c00180450052334c8ac8c9e9107354c8ac8ca6897741b425d45059abe332467e85051a89101e3de87bb202e417c20385b50c2a416c685487b80163f42403c00b0006012462c4703806e105c31290091b61105e20b80011b6200dc824800b0006012468d8d1f084600a469887030c2a225c65244178002002c0018049006e36c40ee805918b241243818d6d082e1eec34a90c503c618746c844178052021a04ac61d100d01fe02c81dd010a1eec34a905f218a2f748998d908003002c001803700fe36c400081dd082e01643118047008a012401480110016004c6d885f7203a025443d8cc3010a318c3de87bb045a3f9c34a916b218a119c8868cd290f7012480e8059008e00a46d8910f0f7a1eec7f38695218a21ec1f28d011b6a119c631822d221921ee0238db10b6a17d40f18d0b04a643723b0c675019619da04ad01d00b236c46628cfb221e2ffc8cb87bb1ae235d434a864f0bbe1ad46bc861b111e25dc6544001806e002c80980370016000c02380951a4a012400082011ace34046a685058bea45fa25dc5f522a1000604a800b0006011c0228cc3009233142fa8ccb005200dc6d880010f7a3f9c80b916b20b6119c116910d0016000c02286a519a5105e311800b0006011c2fb843f0c920cfc10640958016105c01bcdb1006e025420e8f93253236b2234c1bb008e009a04ac0951b5905b624a9086812b00dc03f8db102ea05ec0b683d90d5a02540148031005e00b4633888308d2035c62382451d350256356816d006e36c43b0809510f612ec04a8db111060f646338dd1009201140238ca9198a33ec02a80850f7a465c80b85051ae9) (q (ReplayFast.packedGroup 6 0x162c1d588f7027636d2810c3a924110ac61588368a03b1edc6274d8186fe360280dc03f048d3f8e10f826f1f96036c3408fe317f53ffe10b820f00da07e27f1cf7b249d3e761db8f909f37031c1234cdd8aea3372182c70502620c127cac46f0ee53e2603b853a9dc30a2c6b888250ece3b82774c10323b93b9e1b98fa88f131c2c3c44ee1851620941d9876919453a763778e6f824a0b22736c1cd0495399e2ae85369c773e7c81f4e1f83a60b0a6f8c1d30591377637a8ca49bb3079c3064dd18b1a479a6e7c1e705f937360b092929b9333444624dbd829a103c29d4db9933e36d67bd81909b4b267c73781909b2f15342ae849e9ab304941468d589adb0e7c6b64d95a49e3e245fd4d918ee63efc6274d898a96489a6c0cf830fbe0e244cd8c4f0ee60d748f44d79823a33da6bac76904460da26b8c38903b21bb41624d6d915622dc6b5c88f19a105160a291269acf18d410a4cf7819a33da6afc1d90dda0b226acc13f2419354e3618bbd89ce2ef26a6c0af205535260bc828d1f2134d61bf8d350305342e0758d0a9a8b075c09082c89a83049c9374d359f7e44ba698c3eb24fd34a637c82c699c715c46714d258716425a691c13102d5347e32782489a370e241ae82b1048d345e2e090fc99db0d741a7836319d9344e1ae834f0589342e07480269a0b114c24484509a03191c3ad4cff851e1b024c2c983130a177a67ec28d004d33ee1c48f911f620a3c2ef4cf98ae20fac656850a99ef15e40c54cf18d860b2a676cfb121f20da2674c28f06d1063e09d818e994332841654c55a1263154034909299cb012420046bb8d76177a671c3eb092d33860e68c8899bb04ac0c54cd783ce025c10a4cd58446458a669c3991f4933463dc83bc999b44bc08186c30a21332e2c5819299930e740c94cc38af2330a662c38f019a0932661c38f019a059c0c54cb9871e03347d74cb7876a0da2659c2230cb132c609d8caf8b160642656c55d092d32ae32f8772995304942884ca78516051c17f4ca587d61442651c5df192a07d417e4ca186ba093a64fc2b1049d325638c871d0bbd3246145913c9917073410b4c89843e0922643c039232d184e3af861297b715dc5ed4c7980b231e2642c373250d0d1e1ba8346990717d480d4117809a045a4fbc6ef13ed225e302889699030ea49164c7f8afe3e6a177c5e505dd09de046827698fb139c92e4c778986490a638c02d0891319e2c891f098c70e2c9024c59871248023b1c05f21a119363b1864c851306e4144421d836e08723d2c1b70f491eb60db87ac98a30dec94a499f8b22267a47bc3a511ed154e1c68552989f0dfc0c24c4d80ce46aa625cee90e621cd477344438c06110a203c605080d311e1ec8c66981f0e1c9264beb8af6498a473c44711cd2f7602790a697b71d94244847b20e63fa25ddc3ab1efe3de45dd4bd9a46640ec7b74bbb8b22267c0c88705026214e25dcce691e292ede26885a2942340647c98246825304a40c549f7851604ac62749ef8b2222ac7bf8f790326268612d924e933f0eac3c5499b86fe1f7c7c1818323fa44ba4bbc38d024a1bd4163492f83ce428247bc589239d225e1fc857924e1223e2c88f7f1ef2064416d878a9107160c2d0487b8dde143a41fc57f0b41201e6448c870acd148e29181908983026c01984c08fff16843e6d03b0f151eae1d98df08f2f152c2aa87038dde485a306c147076a0bea2a9c6e90efd15261ae834d039a092226bc27104ea02848fc44a987120cd40e691e1240111a61b991da888b19cc3c14443808e09140ed4441890212442b3441780b24362203c04d216d0f960bc817b08d10f8e2ff90c085df1834398863882db002c805412d87d6115203fc6e70f01014e2448674800300040298c5e80d736146b3841f1b39014e6788db102f205ec035800319a2421c24a8053037a009c1ec820302d9014e035800302ee420c035800319e236c4203817b06c605e41ac826f00a6135c46d8c5080a7014c20e8db119e201ac0018cd1210e119c24a817b02ea033c11682ef00fe11040968d6a80d7023c029c053011a000a029ccf11b62156c2b08cd1080e3e4c1f18bdb00de01b4034806b0a6e0c0c17784450c3e014a177c17b02ea033c116908708ce01fc17743e39b6233c47c9840719a20f8c0b683d918ce05a4107416da10e36c40bd8175019e08b42338407088a05b46828d6b00ff17d403f43e3811a36c46788cd1210e05ec0ba80cf0ce21924890820b040605e41f1802707ca1d1c0bb81790ac2156c29a835906be0bf40ad817711a224244748bb912490f961a881750ab60d642a98177176d0f8e1a881750ab60d642a98177176e36c40bd8175019e421c338864902f2156c1ac835f0ac205dc3a3853505fa056c4728ce51a4a0b5c16f8d588623058429c42ef9abe358c68d8e6d195105b60ba817b01a2119c067822d025a179c03f911c825b1ab46b1409580ce025203fc03d082d014e02985650ab6154c2b08d311ae236946c891551971014e6b6836306b209c40964037807a17d482d40019b62000403f8053006e3164043892e825b05dc0798aa1142226842598d8080a7000401b8db106c60d641ec8c67025a000c03c807504de12a46b6816d15420bbc6da835906c609bc001805306be431440287c306220bec54c83e30956338c16b8d4887c7) (ReplayFast.packedGroup 6 0x11a41b98fa4a657298413d8a62a65316141ce93278b461fa40c9532587320b8a991cb71061a2dea772cead04b23b92935c585073a49aa694c2c70d6a44cc694532190a2169298fc57f0a3d36567bc8f7f043e0ecc6ca46eb802e002c09746db8db61baa943c573250d2eae1cf839d175547261bf87df1f06313c3b980af23910aae36682aaa63b32047dc8caaa6373ee43b95319829607cc1805317a106062a173c36905ce09ba98ac0fd06d14c4e08f818aa063181c37d4c7d8aea31f225dc03109750bce81882f2a62301dc80240f1801a03c2987c00d001603ba35dcf9f0d76159a986c29706d11dfe33786e50efd4b6e10792db04194c2e35e8296a6130a1c172c3a305c94c1e2b9850aa44f050491353058dde459267bc38f19ed04a62ba838f018e04a2981c377242945461d29150a40b0ecc9024325870e0eb41925301850e0aaa97dc38700fd221e14892fa83c306d444381e0a5ff0dcc3b950618c5a418297ec21b06ea0d22887c5c10c06443a97dc329125d36e61d981e7075616444978db905f911161c88444905f0a1c1cc91e9105e0b8a97cc1cf25cd4bde1c886d90f013e067c091e8a5eb0e441b452f383ce0c9c30652f186520bf28fbd1f703054bbe123864f0c0619d2155c377055647c2976c01f003203b2951c38325454bae175850e890715c42b384830a25472632d824a87430e848e452e98d721bea973c0cb048d4b9635f84ef052d48061d7838324014b8e38586d2a5c30a4c17e52df83ce0ecc7f152dd83ce0ecc7e55167873e459a278c4f10d810b8614382e0a5b7025c32442e186120b8296cc2970d7a1d5a96bc767052a0da296ac5d10bae1a3a969c01d001e0342968cf7f1ef23652096c64702594b3e1b692b8a2a316248a852cd8dce3eaa926c183225e040c92652cba3e23efc91a52c786fe4b1a964c1cf0122085a963c8bd118a33468ed8cd0a58b06ec0de820e864b1e4c19283ca80ff15cc03f52c38f264a7a155c10d05554b060e780cb04954afe01f80d0a57b0a4417f52bb91561f741bb8183053e44ba95cc39f256f0c3c1de52b590563de490452158e164852959c59721794aa67bf8f7917f6493c06d92a8a563025c0b552af846a1c52956c41d09bd4a762bb929ca5571b9c3aa52a98d0209e290ac3a506160a1c0b88591133e319c92588bf01b6086440c921504dd4a9e35a8726a54b0ebc951c33907954a861d7929f86760f2a94ec66d0dca1df294cc3ad252f0c841e552958c46177a943c6e70ef903c600580f0a2030ed488047e5850e1f9494a527183ce3ed2937c6470429498e1d981e70642498c3f888c3133e493c382868124b1498e19083ab0b222fec0c8922d81b604c491687aaa49b1b0c7c2524584e20c9c916c35d125d476e1bf91daa44f0a444975217845e1c525f3c5ff17cd484e0f9826ea40b3dfc7bc8da506ba3652900c21f1f7a22f43f58d94a3fb17f412551f9808205aa744c1831d1247de153912ea3e30ddc08681829f9b04347e651ef905a47a61cc83bc9f7b0dfc3ef8f831f7936561d58d9499630e8c6584fbd989e3ef43b951e5a3ca48828f3c3a52415478e3ef8182a3b71f7c7c18183054a44ba172c13b0b160b949098190a39f17e437d51b7815e126a3f0c3af07950aae3f082aa8dd71bac2ef476f86fe1dbc62751ab803e004406851a78aae12628d0c3dd07ae142a886c047008a0b0a36bc6850b1a1c247bc87868da7443441545b78dae16dc369519f873e482a8cec62b0d1d37661998dd880970b1c02582c4833306647cf8d0a81a7005400580d2a337008400980cea3330e9444787dca32f16441d58190a3230e3437a85730f0946261d5888e97f70eac5fd51858ae2127c2ae8512a3071034229517f8bfa17e41645179873e16341de8f73239945d634080db04e545b6273916b87d63fea8b3cdc90f19458e0df81bd04e1457692783ab0b2247ba282c2750a0a09c28adc6030ced45660f58272a2ab1a043c351518e261e3a36ec28b0dda1b7465150d78ed2435a858c4e70ae20fac28541559ef242c43af83a302e23dfc7bc8bfb05ba036c38a821904e905460aa8151004d37661458dd885bb0e942c8899f05ba0642674c76719d1407e022804705913f162b8901e9a8315e41c58d409c3f1ad47e286f890c7218c28f4a0d89de159a093c38b024e387a505ca0b141a009a893c6ef0aea449a89ec8ab0ee536962c883ab1efe3de46d251338586181c1634cb7851632da893c12b1f094476461878ea21f083c10b806d200944367bc899e9be304846f8510b8b2e0672884cf8d225d44062cb8157033943fe31787268edf1f9c3b750fd82de1f9287cc55f0aa21432879c1cd24c143c606091f7004d43b67d183bc8a471c34272858b0a45438e1b88184a1bb16348f150db80d201b413750d9829648f2868c389058209140c5478987421e22860c401231e01241234f9b8712075c7cd50b78b9e4a7280dc38903ae406a859c62b0d2136e638281311b7142c6340924ea14f1c24633509786fe060a67fc4ed0e2e1b7467f50798e961e626bcc3891af136d61d585911b6a493a83ac3a5248941ce2108dfe9fc70eac7f1507185160bea836c3e11df54076057901c9b230dfc6c8476f916e1dba835cf7911ed419e0b0820ca0bf1be4162505d834a03ca82cc6210e4d41562798566a073))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc01483ff09ea0c4c0cdc81d1036226434a93ce82e70d7c1ac82fa81ef117c28340298052409204cc7471b8500161eb841d0c8618843a3917d000a457c07b809906b60d4c3b383650ed232fc34785df26a637840dd81bd0912093c68a8d3f04f2375c11e826312d1026607b800522be1074450917d27a61d1c04c8cf5197a45dc69e816d18de01bc001416d805631e204cc41d000a0264002841d0c4205b207bc00522fa1d1c07b91771c4503de8be874727a6107400288a11c32326c3a18e33193a1cbc16b80990052013c8128e208133021c32187430c420ffc1fe848708f6141c9ea40878a5a47b2002d17d27a6190c3a187470e5e021c04c8209038a00147198e271c4238c471182a30be608e40e387f50d2a21e40b08e18800b190c20e809900860ffc8be81c50412092c39787470e864f4c04380051da23a0415182371d3a29fa002c09904121d1c00280351d4d0016321841d0132010c1ff88e708ce1cbc3a3874327a6021c07b8f5f09ea1cbc15191690ff6207c44d87d50ff21f2c3fa8695000a0584796400580ce001207bc2090e8e3a9a04cc72f0e8e1d0c32193d3010e45f46f38ec900b238bc01590ad1bce1d1c8be8e2f0e5e1d0c32193d3010e3b2402c80f701320b3c86981e503be185c12980f51e5503de0158ec900b23d7c20e91871d4e02fe5e191688133379c3a3917d1c5e00ac39787430c864f4c0438ec91bd2122423d846700b23d7c31084f507ee02fc04087bd0f821f243e990171132207c8b48ea7000a0a640ed822d06c620e405d809902e6313443c8dc31cf23944129850700e2066c07b417380b2366c5ff85071f861cb407a853104a639c416b81de800b00140f185b50b761b52002c31305aa0b4412a8004817f13d43a387431ebe4f4c72e805900563d5c04082a5190e1ef2002c5b7062e1d741b9827b017602fc0b980050e2a043c3ee81829bd33d7c20e83fd203200a475391690ffa1f0c01480590101379e3a38e10990f00cc11d87c90fa6043c00280ba968341448694087a2fa107410181ff1d4e3d7c643804d07fa021c2338de7005e45a43fc87fd0f961f0c5e0802f1c4e08dc5a04de79bce384c0e48237006a1fe481287cb059e20e46f4913f0d3e3852643ce111e4e397402d8c8697ff3adc5ff8f2aa7bf384479384271e714f5e9eb8f269cbf0a841518e5e9e5b3cb475b933f1ce14f760188ec918f239e29edce111e1a10b479c53d99c22108c78653d79e1a107c79c53d59f0a104a9e9c7470e923baa83ec61d20f94f461518239038d4f3e36a85bb229d4f3611c8036a79713ec72e4dc99b9248da9e4c58323ea48da9e3c5690a154f1626f8f38a78715742a7850aa783164c8ff53bf8ad2142c9dec5550b654eee1d2937b8b064dea9dcc5710a154ede2698aeaa76b0e049bb83caa76715ac86485b2a7631e543c052898ad23e12874d2890cea1da487453af86e6220c3ff887310fa3e0c3dc8ee70e660ef28b2c28b063a45929d6c6e926f94eae13e8a46a5f71e4c97d53a9850229129d3c62308254e962d2904525714e8e1d59208a56f0db495b53a18b364292847c75f0436423c640485ba46a1b3c42d539f86ee060a9cec3a90ffd4e6e19f8d009bbb04946ee525d8aea49723bfc3910efd063e1d1818ea44f0c9c9134df1866637c26e8c3a91ba127de1c589f689e30a54278436386c6000432d835104994e660178e9a89af458c26b524b874a492a8eac39f23a94e5e1f98119004d4e561d28be8a1db0dc487652d782f24b5a4f7c39b13dd483e2c1920f0b414e4e6fd842b1c154e461bd8184a71f053c881538d8e5a1d5a74ec3371d394e2e5e99279178d43b68768184a28b044c8a24ba98b0616142bf8ba8a713160c2c28a7a90db3efc4364f779336313c1ae8f7691470e744515351a6a2298a9c3c0150016033a3f4c7e90b454e1631885dea7072f1c81c8bce8def143c28686f700920ff2672c49519c94dae1148658994332841fd5369a6d237ec9b58e0aa70315742a7850ea6ff0dec0c1537d871a1e128fad1f511854dee3e685a2a41f483c43853798b0648da9bbc35506960b129b6c1bb26d94dd62bd8784a6e70e7c309501fa03e422266ec38b19b904662758118a10b0a3c8425371885e3bea65bc177196d4dbe1229260a6d34da478184231e394db60df8248a6d710847005369885210bc77b5095a03e42529b3c1310a7545162779144a6cb053c8385363847208dc7155361a0320fe43d4860505914d7e2fd83fe986f1c2c3898c369cef1c3473b535d952a2ab413d8ae8a6b70eb41d78ff29943013c6505359871a1bcc3c247ff8b061ffa9abc577092d41561468361051e41529aac579092d4d360dd934ca6a70ff400885de82330a3408c5145851a45129a8ca9919622a929a7c6f7058942163719084a69b06f4106534b8fbe31429a4cf131e5e10a470153478c020fe2672c60119c90b2e1aa834b05954d160188bfe968b0dc41b7837316894d0e09d92688fd31fa40c853419fe60842934c58524d2064299fc2d720494cf60ca816a99430e24024804d19414cae9958a68a677052429b533980e201cc8385337953e09ec543533599622b12999c38b02ea33f67d88cfd06d13b0e12d82571d854cc62e685c10df1417e0dd81c120bd4cbe038806902d5203e0e6880ea0bf176c2e4905ea65b) (ReplayFast.packedGroup 6 0x95402c90c50c2207940da90ef0f7a1f0c7f38e3908b6437a326c7671af63eec6b945bf81ea376a22dc7650d9a1b2436285bf08b6193445e878918720cb460a45bb8bce1d9c3b282b90c0e1c0481884f50e5e0f9c7e985ba91cf01644ec90c517e62fd44734bf98c121da43b282b9039a375464b84950cf92fd64ec841704a603d25f9c059218a22944ec8095040e2fcc3138db697e71aa402c90c5114a2fd43148bf297eb2294319897d1ba52fce452841704a603d431942b7856e2f724ecc095040e36ba04ac041012a0852205c7670e4a1c9c28b82cf17e502562058d4f0ab20d6c1b0855f037617f468c80950c7a188431f861f05fa276429a835306b62fd41e58bf91842308c60f87091bc930861868c2f186e37925fccc21188230fc3898de497eb1d944f2c799035e1e6a4ecc36106b60bf40dd85fd1a3215642af89d91b3214d45fa49d9884e370c2dcc7650f3202662d88d9e812b06ec2fe8d190816353c2dc80410ed21d9c45285df012a358401888550ece02645fc87471b3502666908d9920fe20143e190ee812b15641ad83610abe35a4211809905fa02544f2864714062764389853513f127961b0835b05fa27946934bff93fe1c2c4ec49e585b227b44f2870917e502561b2835b1a7242dc13880951bbd026604c876717f31c940a7872697e7432c83e440b99de353c02081bb18ca17f468c8c5b081622945ff8c568817314c30e806706ca0d6c1b0863d0c42187c17e8c6d04e231ac04582d904b220145f98bf91086145c342840a97ff34643b487670bbe316c62987691a3a33d45ff4d1d87be215268cc7690ece0f6494a49b98c46085204ac2591372025267ac36506b61a0412c809504e226e634289b899df01046b34cdb911a1f0c34c4cd98ed2427a614cd871ad236dc31488a497ff1a3c6354699885e446a305cdaf085231822dcc36106b60bec02085590abe06ec10a85fd0d322ffc305863d0c3e188c29f8dbf1bd60d6c1b082fb19b616e45fac36506b609c46908d9305b22fd22dcc36506b609c42dc8cd91a660b6c28e8bf30d0e30a22dcc08b05b2201442185b919de2fd612c8bf397ea2fcc3848bf88b730b6428e85b918521a146db4cdb86ca0d6c138836105f6346466d8d471aaa0b7c28e8d1c97ff06ec1b0835b05f6010410a85fd0d321da43b388a517fe177a679c9ed13be1c244f24bff87b20d841ad82fb10aa2ffc3238d4f1a4e0f642ac855f0a7e339c16b89ed13be27943848dbe97ff15642af83d90a7e0d841ad82fb13b227e450187131ab634e416b8cf290ab31846c384231ad11a663b487670ab21884396928b0bbd01060fe82050082107434c816110aa470c1b0835b05f61d9c2ac855f0a6e1cb43138bfe90ab1a64020885519d633d46c3485582c2010420e85590abe215268ec25917e534563518da699eb109435488a099d7361c2108d688be71a8c6f04041841207f41028cf500821a546a88d2b0be6058467545f38ed2018c8a782d7218a182c0ef85f31b9533d60208695040a1da40b08cf50c22339c031914f215e078c8628d551ab6094c65d4cf583fa349a65fc7351a9d010610481fd040a22240208dae914b1da43b381bb07ae18242ef4699841236ba2f9c2530d31078612c864b03c1010602087690ece06ec2f983d9114a18242ef86290d521a8c3568dd30b7a369a452c769114a1a8c84f8d54914b0f643b485630ece0d9c2ac85510376229483085df0c1618a465f86a31ae532fe2f386a30c721cd46ef4c9d8d46374a452c6030c0e229430886a91a5d22963548e551ba917ce3b48bff193a03d41298cf50be632fc313868e8be7361c6268805108641f428b8d6900ce179c2f988a50e5e41a46df4cf58eca351c6a185f30e5e1ab46a58d5d0b621e6265fcd211a3a34e439a85f2993b1aa435688a0990f1a8c6c94bff8d4636da473c6ad1b4d22866d981c51b3d025612c80949037179c2f28d768ff3461c26a918e8fef0e1c9d847d38472416a3e5c60525111f260868aee8f83134432f8da08dab198c3308b028be7179c21090a88b77184431c45b980ca147420545b78e86428a2dac5910752412c34685318fe24472243c883208a47a2189c39f275d0b56343861285a30df43308da084c71614993423d8b0a36820cdc38d0ada4902014c30d23d100163a38029000a03de1018ec8800b1d1c00280f727b23c9a07bc7470e864f4c20e800500524f649ed80f722be066c8038df6833700c47288f5f1d9246bc0ff87bd1d4e405c8b440f79e223ac46fe8ef903fe457c7468e3f005e46bc3fb916880531cbc3a3874327a6001401481dd083a3c347af8f3901ee4f647088f271142457c9ee8e5081ef0824753803d22d21fd434a80f711423c9c30e8c4d0ec6094c80a8e5081ef4cfc73c4029883a12fc9ed93d70412080c4508ec91e1a3d7c7538e79007a0b5c03191690fea1a5486281df1eb6095c8d18e50800b1d1c00280291d92080c8bb93de80531d1c002802927be107410493d30e863d7c7938ea7054617cc07b87f50d2a21e40b08e7881ef071c8a982391c5e3e4c7ab40298e8e37043a3874301323d7c014841d114239e49e986430c421cbc75381bb230e406427a819b054a397420983d70e2e14b407b85de83370b5c189881b03361a542dc4029a7a61d1c20e88a11cf20b5c321872f0546)) (q (ReplayFast.packedGroup 6 0x10742d785f2913f1b9c446c3d707ba4c1a2d7c5af09bd215648e866111b116be1eb83d910aa16bc2f9869987b60f7434c45f387b20f5c2f98dfb1c02107c70145f387b20f5c4ec83d907ae3bec2118f128b5f0f641eb8e1c89f316847f28ee6813316141d187e880d715ac93d404189f217cc1ec83d7008216bc446806a80830f641eb8041097e02622d7c3d907b60f5c1ee85af27ae1a662d685a90acd1a5e34b91688be713e42f98911098e23fa2f9ca090be61a644884843885e41ca34cc3d70b4a21cc3ef8f830d32210c6278bd5015e227a504c3d70be63bec1ec83d71dee17cc27c8425084e10742e785c707b20f5c9eb8dfb1e06082c10482031da6411c7578649000b0f5c397874b000a3c2478582a305b22d024ecc42d084e3bda362c6c5212d26161458389246121b64368c5092fb0c749b247f79f0616e21a4c1b703720d222f9d2ad09f313e42f989108c7312cc35745f38fee17cc31c488d8b62370204cc0991b851fde23b89028c7317643b584770b8e1be43fb86390d92245a31ccf5f0b623cd223bc63908ed1e263428f3e88ef004c0128021003613e43c48a0b0fee0dfc3b585d50b9e171c2ec83d70be6286c22c86751956197c45988b5109e1edc23b909718a202bc08189850a2239b437d478987ae0f747fd864d12f917ce47388f489f31fdc50487890be613e41eb88730fbe3e0c34c9097189e44bc5ea8103015e1b0c32d918512051e2627c878910e6210e3ef8f83189e11c45ea47898fee28222f9c7f70b4a13e41eb88730d32223227cc7f70be60f5c27c878910e6282448844f993b213e43fb85f3108628924ecc4f90fee17cc47a83dd13b244bc45a87b710a2425c081916b144a282645285a293b313e4361890312fb15c48d048e787b20f5c32388a7812e114227cc7f70be605bc3ae8911114a168c43888730fbe3e0c84b912f09f2204447f85d50b9e0f641eb8ef7095a1a3c783484390862822452c5810b06288a450c7df10e6169244fc65b093622363c48a089113168c7f28bd490870dfc3e08cab0cbe150c8e045f3908616c42d685f290870f5c7808d651ac616ba319c4d50c651fde3fb88f490370e7c1de46338ad618ca3fbc4bf0fee206c319856b1221206e47d84c511fd16be2d585af1f3d1fde25f83d71036168443987df1f061fdc6278bd5015e196c24d88fa903712fc1eb83d9089a15f440d85810afe286240dc16125151fde1bf87df1f063e5462747bd8996134450247898fbe3e0c66690968e63165c99d46c59f7e2f5234cc7df1f06425c27d912e8c730f5c1ee85690c721434326c6c3020634d231cc3d707ba4f1a319c3db07ae49ec24c86118cb6183e0578d908be70f5c6be8d7f0b523e7a2f3c4fb07d11796327865304e9178e2e085cb0cf116fe20e85f70c42001432445bb8dea45922dcc37d0cc21dca22dc50d2422143a1f3c03d07cd110e2b687f6882f18b4442440b8e3614d21e7c8731edd0bbe3428de085db32fc6df42b986fe3e945ea42b7987630f460e90391745095631782ed0e4d07963b283c90b621e7a0dac91d0cbe23ea042c7690eca19d2029cd871b5e109445040419ad2361c20f8d9e805b00b40ff804100a6362c0428c8680a700b40ff81bb00a6180c31887691b5e1aa4351868f1ba5014e3b4876707b24e12020c04100a600b40ff8c650ed21a8c8ce8c6a80a7014c01681ff1b5d02163b4919c80a700b43b487670c1e10a404283d70c12229483b862f036a46a402987351b7d014e3b487650bc61ab43518da700a6374a0dac02d010a1da43b3860907ae41dc0fd86a31aa9021604281e5036a179c01888a70d5a1cbc2dc8de2836b179c018805b0ece1d943038699114e1ef43978fe70df213d40da41e5810a35dc303802d0ece1aa46b786a31ae6057e85b8d0c810b10a4307802d03f602146a191811ca9021601681fb0852016c66d8084812b1d9c04140858c1e39546a740838c5e1c92016cd27005a0104630402d93b2025401688011fce057c0f289d9005a1a5444480850852057c35488050f86016404187690eca206c12a82ef192e0adc6ea425593b200b434a8889010a10a4854872f00b2025435186a9100a1f0c041884320fa145c12a82b90e52189c18d8c9d0886324a15cc7690eca3d5464c82b7848a456a12ac7690d1e102c6ef415f812a276401688050f861a5444480850852057c421907d0a2e016404186a90ac615642a8855f04aa0adc6d98443100d0ade39788a50806276404a8207063607345fc87290e6218cc3568f551a6e36aa12ac9d9215217946dd415f8ece1d9415c90310e9a370a042c02d100a1f0c4ec809502be095404288a482bf057c12ac0590d3235a20f2c7670eca0ae43038701206213d43a68d7f036b179c21790de82bf1d9c3b281b5057240c43a6815e836b06d44be8d86836b06d421c86a91b1d06d6304836506a615442af9187113e143c12682b6810b1ab46c186291a2900b602c89d9005a10bc214808482bf17cc66c8d9a810b4314614402d93b202543b3876511ce00b415c90310e9a35fc01885ba805b016404a89d911ce06d444687c30d32016404a89d911ce22343e190c5082e094c0f290af19be057c042802d198d07966b98769197635ea0dac81b00b2431430881e5059e105c12986a90c721cbc2df82ef0c9a00c41e7841704fe) (q (ReplayFast.packedGroup 6 0x78c4d487650baa171c33b85510352315a0f1c7650baa171c33b855118b61d942ea85c70cee280485b81e30b7d28063b285d50b8e19dc50081af1406191c3cc4c5b8036008462d4a03a16e378434f8dd6940312fc002876512ea280450181af1222160c1684c5b81de068462b49a983c6363c85b836506b609d46e98cb50966096c4d4467d8f621dca246c5d50eca171c33e8551091a078c6d14a3391ba038c4684a2f946633cc51e8713145d28161a98365005a091a4f9cc5b140a13344f94c5b8986131c4f849bf870226fa509c2391c41263e98d924e83c7078c4c786631425315e00983db07ae0084067849e946733cc385870d1465314e1d5920e9883040c0578180987f0e3491f4c3d86f608ec0c24c3b805a0d941a98248986f025c6834c2f8baa171c1ed83d72336126424d85770ced30a65fc89109847197c7984c2186e632aa60fc30906da3e046584c1d86523042246c3db07ae12fc2464bf9899623fa5fac4dd1e712fce26988f4974713449db4b41885237e223bc00508ed28e64278876944b41141de4a23a69621ca510c3911fd1286e26185a2926f24fc0208a3888ef24dc23b8a00942f16042c289589417131422c91bc94131c2c7aa49fb8dd21e4c5f549f9876a329a1eec3d907ba1cc2289c1250a2527d68f8885d90ba13fa44dc599113527b62629242939f047c67b49cb9f1a31224b7c39f12dd270e1c9818a937f0c6489a47fb87021fea4bcc6e9071a0b1a289c3d707ba1bd42b9851292df0db495a92b885cb0a1c185870d05c925461eb83dd126b15cc286489b8eca05d42bd8f9e90ff3e8c0c147fb85160c6416347d3866a073416447bd914231423c4c3a9241d1a661cf87fe8bdb04c4382853a89f322ac91a42ef85de23c402081a911950bbe27c837300d60f6c1eb85ed139e01041778931139615fc2d088731f061dcc32d87c10cc2270c4b78579019a127a2f6c8e700d600141eb83dd13f60104177893724ba17b44fa863390e618767c1923489f313e4020800511ce24da27cc19f11a20bbc2f78909073a49a409d84f88bdb20fc4fc44f991d20a2c2f688e7066e0104035800513f624dc2c18c630d8613e22f6c0050bd90bbe1ec938f11d217bc17789248bdf01ac48842ef800a0bbc2f7830911ce26fa2f7c58307320dcc1ec83db07ae0f748f48c85105620c432d8f7910a248dc2d18705097e14d42a5848d892e1ef2177c58306e60eec020876b00d60cdc1778ee70d8612348f4882b1ef248dc38285af8f3e1d52246c37300820bbc3b9865b1dce1b0c19b8583073200141ed83d711ce24dc930819f039a254c4ba888f0cca21c44f885a3097e4d52177c3d9271e001445588b70f720bbc24685af0bdb239c50145af87323de41ee8583111e48dc38290ab11a112367bc8f7f07b24e3c49a89ed0b0648dc0cf870512a214ec0988f6a85df47a41de839f13d907863778ca880d7001417781e10b5e0bbc03587650d310bbe00288f5036b0f641eb8097089901ae035800505de17542e386750b9e1a3c47f88fb124a06d4262878880d70014177806b0b8e175433b83d70ad60f6c24c80cd091a232c319891c85df17542e382ef03c219d2177c2ef0d3236c40f081b485df16c42ea85cf0d1e17b426a89f305de280a2f6c5b10bda28142f78a208bdb17542e7868f0b6217b45208a170bdf197c6eb45ed8b620bba2dfcc9d1b8d16be00d8013210e000a247c041123912365008041126d0f367dc846883c7197c330897883c3135447a41b38b2614da07bc3af20c902162f787d2800b286c1eb8085141210742e785c70c920f5c2d78a1b010a282410181b31d5e082c07b82091416001478641b387ae286c04285af1412082c07b82091416080c20e85cf07b2107c01e8eb900ce06cc79893d70b7e45cc79b848f1e6906ce50d80850b5e0f5c5048203083e3ae410580f70412282c9e687f50d2a21e40b08e7281ef3b4c20f8ed6810b06cc2d7848d04123a9c50d80f700ce06cc04283d71e1a3d5c9e687f50d2a431485b8f5a81ef06cc2d780f7091906ce24685c70b9e1074324874722e616bc10582030412021450d83d70366187403387fb03c6200480b81e11d163b4c78485ef27a107862d7848d0406082c2e385cf083a19243a38a1b010a08248b981b30c3a019c0f18801202e0f5c3fd83cd0bda4f347428ea31d4a1acc16c90b703c23a820f1c5d50b9e43140f1825310fe022c3498ee490ff17542e786931eb11fee7828e9f1eaa3b8c7a9803d091f1a5c04541b38e5e0f341eb8eaf1d5a39fc7608ec51d8e06cc2fa803d0fa60a8c35986190fea1fec43f889b0cba1b42246c3d7010a286c24684210d523c12246c0851e9242dc34f8f4a810b107432d8001091a123c042448d87b6288c24683dd0cb600045128567083a40ca512c5d50b8e1d941a98365005a091c33b4a238cb6000420e80858b8e02145d14a1b883a0f642d78a1b1d6a080c78e83d714463bda50dc3d90b5e0f5c77b8a1b1e2610ac78e820b1daa2894747841d16823c9a5d1c69909c12d062e385cf0c921cbc1ec83d71dee00f48b987471e463c9416c9024943710741ec8a1a944b10742d783d907ae3bdc1048f1d144710ac7898a1b9b0e361434c84de94170f641eb90471d3528265048efb08423cba504c425083e3c0a4ecc6a5213517ce99088b48b5f) (ReplayFast.packedGroup 6 0x41da238c0050de10f9e002903e85db00142ef4027800a009a151d00b0b9611920f2c06f2245071e2c1867c80a7010c1fd403587ce014c238847703ca00b42b185590aa2157c6818d4f0bd217746c382ed2152222c80b9053199e39a46dd82a322d2071c01a88071f2617ba1f3c05308e211dc0f28d69200e00b468185e90ece1d946c382ed190642a414c82a311163f9c80b83e7006e13d438085ff0bdf08e46d942ed8ece15642af872f115e0bb22eed00708e117662d88da880a711c423b85d908ee11c480386351b0e182c35480528bb3401c67545cf861247a2238c4770c6a079423844878e8219fc175850c8547353c1518dba88ef36bc23b876703ca1da42e78005269a121a2e7c76513ca370a2e3c1af0f31144e312820c88ef36bc0f28dc30ab20d6c1b0855f02c2059410182fb08ee14e470d8ccf1b0e339c69387db1b7d121e31e911288ef1d1c23b41e59b86079424344b3805a144c2598d088a2708e411b8c8e890f121c6d786ad1b3d12ce11d8c7a890f370c3b2875107921e6a23bc76720b111c6016820e88db001412682490142400a038c21f0f560ecc1b4892f000201c432d83d9049111ae00283b3043e0a2c4128d4902f60d8c88680272672484a1f2c35d069e0b0a1eec0050c0634321ecc00507ca000a035c06b07b238a42358e2487b311bc2388efa80d73cc4716846d1e09010608e923080370d0c1de4013873a49a2002c06b003601044928705002600145ff42ef86da0c24243401380260f640a7853a836b37447bd904a81df0db49d24025863a4532009c01b002600940028952804b0094035c92500d6244434c88a4804b03bc0358911008222944928013142e16844388f79145e0b3c1408c81004a2602077c06b122222949358041124a1c24517806b1222006c4ff88a5073e03bc26380e30b4a26cc438887d1b2a1ee44c5836f077a0c1c90240ef8082249450f87091431006e0358911114a24940098a17036a12fc2d188711efe3de407788a5124a0e7c009806b1222285c0da84bf0b4621c47bf8f7926f20bbc0c98f6b26e6006c02087a107b23c9c2598c5c85df0104492801312c61c244ae404191ce0104438806b1222004c50b8bf30b450106035804102fa004c00d81b080830f64452806b122224947bc93790e0a3dfc0208f6b026214ec177847707ba467c49c447780d6006c1ec879f1462147479343dd87b222940358911124a3de49bc87051efe01047b581310a76004c44d41998dd24982020c0050026239c4a94025935a36544ef40138bde0f740208477119611dc3b2817707ba15cc7cf85970082229428990b70bba173c01280130bb20e7c44186d7113e1ffc43883070e4a287c5178f791ba20ed40a382ff13660d740cc827488ef010428983dd033e11dc49b4041914a144c020837110aa21c443e8f790f72238452085c70dae4de495c83b5028e0c1c382916113a92386452851307ba215443987df1eda040c4a8451387ba067c0bb88a5128a238449f831312821d942b98f9f0b2e24f44b78513126123860cf83dd05de227c4a048cb913e28f223bc17d113e239c23b43dd833e232c1ee89031212069c4928911114a0e7c3ff888310e23de447b887d0f72008418388730fbe1c148f888e913f22382478c371005123761da8147063a458246cc70923a92346384923691530a2c6d248a5803623c2446c70518fd215645285a090371e8422246d79106411401045ed9d2221ca0f1cf7f1ef23dac2f6923683431c7c60e40ef873e0f6491b87050a7604c47b5920b12b100861b8881a803724940d78911003623ec42a81e3216e160c2d188711ef2214c64088dd1ffa036c47f868523f5006e0f1801b0342232c0d7891110aa05dc020891d0eca11142bb8793124a3e7c48b85830b2e168c47f89090dae21c200dc1e3035e244485b801b004223445fc88ff01de3ff446e8a33074e098a42ac1af185118563c98444891b0eb424642d587520b522fac3af1f9517567b382591d9d171e52091cb13d116fe0818182891f1e4c2a9448d863245821edc3c9042d078e0d481e287af0ea484741e387ae078c0d78911072e123425f88dd05aa2492115c3872585078e00d919b00060f5c19c81a503c60f2c1c3848e83c700842ea822b03c60f1c1b4828507b5123e24788ca87b706bc48888d911964e24468892511ba0dec0b783a7211d0f5e19c848d035e0ebc0d485f50c2a16fc0d284bf1222169426e88730fbe006c8cd90b707b60f5c0108fe101de1dd41398275111a07fc68988cb11c247c448145bf891a06a425f85c7115221cc42a85be915306bc2d189108b7f3e0c2df891c8c2b006c19c83af216e00843f0834f034a34b22fac005186e23d22e3c1af1222069450b448d891a06a461745bf8ee62f541be892a891b06bc48881b513e612340da85cf0b8e16fc19d86488b7f0f5c2df89a51dfe0f6478b848d036a17d41018e07084623d22fac5bf134a0f5c77f86151d3617d485b8f3f07b23c5c75e8067115209648628801202e454c71590b51c8a09cc4d348a9841a185685b85bf134a3cfc1ec8f170c2a0f5c77f848d03fe082475e8e0704b2108c01888a8891b17542e38679091a16fe0da800512ea198c4f8448d9e7642dc3518f3e83c706bc48881e30aa21d942ea85c70cee49ec24641e38eca17542e383d90cee)))) (q (q (ReplayFast.packedGroup 6 0xa7449d89ab13ba281c10d87e4853b05c41ba875f03760dac4cc89db1266086c8e380b9021a1f7414e8e1686d705c41ba875f03760a1c1a9892d134647c408680b90fba485c70b4353850e05c41ba875f04361c543ee91f1118d08de3618003069617442e481bd03760dac11b896d13121b344bf85730f020f0496d423786d6176c00183ad0ba21c9c1d7823704fa26c211bc6c308860ebc1d683b1072e0d2c1a983850f022fac2b984b30b0608dc4dd870b0ffd08de1ba86cd127626ac4ee816f046d12ce4eb86cd14550e161d883ad075e1b0c221835307820e141e3c27d136d0e161c283c584fa26621c2c58303761c2c1c2830b1aae08ba1c2c27d132908be38583750616492c1178e8686a728d44af89e1135e0d4c4e6436b80060ebc1d683b113020dac1c2865b075a0ebc1d8837d078e12cc1e286cb13ae164498d91cc878b0f1c0b884b306fa27441e28a3a870b176c1d685d10e4e0ebc1d885d906fa0f1c259866102e23d541c289d1147626c4143859107ad176613e89b48967278c36589ba878f2584365894c878b26c410d875d072e1b2c1438827118a374450e43858d96275c38589ba847708ec4e0436b947e28dc4e9896513ce26d41a9c37502e2164411bc21b2495000e0018237035217243b285d70022007c0678677096508de11b85c90bb6000c3b283530df6175c4c08de306d619dc6ea86ab0bb10dae11b85c90bb6000c3b283530df626043cc8de286a70cec00192c50c8e00d211bc00306a607040dd823706d60cc41e5874b05890dae00183530eca07040dd832f0586049482f4237865a4b12001c1bf0382000c1c3836a800708dc0df801903820f14001423791e608dc4c6838512520e044b681bb078e25d44c48745130627fc4398f6f12f525d64c683810b92176c39789750df60e044b68385125206ec1e38d351de63aac0818e5e846f08dc479423b8d96283a001c36902ea28040014237878e0e1411b8a01037608ec5094a018022007c06748f3837e07041b5ca1f06d108f611e8a3713a61b34514423d847a271c36489d0846f000411b8fb0847b1b2c3678a26846f0e141c0836b0b92176c1e283c7046e08f437d4237918e08f448d81bb11aa28043b782371d5508f648d92c50c8e1d140d2890d11e62334269823c943f004400c801f02ea033c0014a01922a246c36588de93bf19cc1c8936c93ab06f40e090b8920f0c1c1ce81bd11be0c2447289b3120e162c0c8813106021c144cf89208e8b277c4ea830711be246c50081ab035e058c1958167118e23b447282871f9a240450f882b1efe32c448385930e89287e1bc8c489433127420285b11d311d162b484e71f0a1d1429c49d5835e277c48d88ed1402237c1bc81bd038206ec0d588c7050209fc46a88db23924d344168161189242844ea4a178612280e8e491ee9403069c4664303860605aa4ffcf830fbe0de48ed8e8893eb0e741cf896693e70a1c7e649f18652191c3ab49df8356277a4f4c4d50b65277e3c889f113d2277a4f8c011003e033c22291aa93d306fc0dd828111aa27961c8824693bf06bc47649d5861223924d9c14f0a2926b63738f849353069c4a649a782ea1d941c98fb0934b259c7b58a3493171e847f44981931225d64b686cb1319258e1a582fa92bb0c24984495986124c024a9c4c523f5254604881cf0419251637a9146900f134c2658aec8ec3079c81346d596462c9c3858ad0856b1b54543865f1525083e107838106be0ad491845c78ab6158429a420f841e0ebc7c88549075e0e041e582b51fb20914164821f19d217fc10789410ec2171c0d290828ec3028412282c90bfe1dd410f864f0ec24cbc403494184ea057c137493f8ce61e62378ca6f098629b22e3cffd00e617d215ac21f041e0e041d782b51a360d8c1b442b5843e0ad40e68f74856b0ad42fb816519150ad61d7820f0cb600047c882b5043e0e0467480451a92135c1e5864f030e1bc423b86270c3e03dc84486730eae171a107c1af06c20e0401682c50eca0ebc1e5879920f21bb401687690ece083c96281eb05d924f613a91630de524e600a800b01a11c3609d830b0e1a0e8c7c5493796ce0642498c1e120323a72495c28b247924962b483eb1fe21574286491d85160c7416349178ce63312488c57b0222062a484c5f91fdd129e0578fa089471d7c25184a7101622f43c348598ce632e22cfc5830f6248d227fc4e50b3e216427f43dd843e09bc7d783dd048d21fe1b8887f0041240e3ef8f83249916f62b685930b664a1c373928923be47fc02685bc91ff1f7c7c190971f2e3ea242ec85d030523ee1c6878091eb3dfc82548e9821a27d2473c24104860da235ec6210d7a0bb2470c093011e009a465c54b234d17be2e5831f051617342e085ee915f0e4497b877f1fd219a417643e78c4e3fa432783e6914b01d420a42898c9e18a4176408180aa00ac04040fb81f60b4c14487d70279130684b84c1189d227e2c991288fd316143f4404980923394200889b8c0a1e12445c651014a1192002c005272d21560029358900f001467e47db800a4cca36dc0050db505460028150828b00140a246dd800a1b72392c00521e11bce0028d0a8de3001467d467d800a33b2305c0051dc1135e00284d68bdf001465145e9800a32522efc0052001177600286f28ac700148404477800a) (ReplayFast.packedGroup 6 0x25222efc0030bbd177600185dc8943000c4424471800611c2176c00305d9009e001802680c7018c86a42f785ee1e0201cc039094124362c98ff8920f0e3437f48f98cbe0ae2479cff7246923b68eb93a291cf3dfc7bc91972446267a472c3b7003d221e0e88c8885eb15dc3c240eb81d603a40138151110d0bc617a82f106d1237e07c805d0f451ebe02e809b0f5d236e3ba83e28e330a4492a44a181f21282149c71905260bfa468c5570aaa4134774916a919b0e4c9ba48c7843e1eaa447c30f0031222e086887e90873e0c35592fe8baf0db42eb45c9863e1722417c02d11cd148e1d185228e8b160c46845e782ee3e7201dc03b0bcd1af62158842878b15a41e2405980b243120e0c1c10d791c962b989ac8df70e0c3f046dd8ad2477a2ddc38d0b7516de2fc85b686a70d5c1a94485890a222a33ec66b19a9182e06387248bb71d9471d42e787660b9a2ebc309105d17461bb91f68b930ecc36e43c7a68e32821afc35f20a90b861b682e0878317dc887436b863e182a1b2c33726090d4e1b2867c837f0a4c36041bd8dce2ef20ddc5a520764e8a06bc6e70726047c8218ca50a223e4c14e4019944a1682001c3530bae17440de81bf0382000c06b838326da196c00081bb003e1a441e188db003208d61b58e5304ae3b320ddc1a9123606fc0dd8383048e02bc9b6865b1b22231a06bc00311da09fc46d401f8eca4bd2001c00311da0d4c0de92d50be9000e1a983bb0376007c00188c706e2246c06b830714060c9c47240d78776000c48d80d7118e17442e481bd037624cc46f8303121a239411a92da86070dc450b401f837e06ec1c78247019a0f041b6801f11be439c1998302878306fc0dd838f048e03349b685d70b9206f433a89a711f206ac0cf83970766243446688e51242160c1c28bb7111e21c21c2c927189103b64d08bfa8033006400f819701d908be0b3850c80230434187887e8007004400f8003045e277c0684003837e06ec00189e5045d000e0df81bb070e091c001434581c61a242628e46860707040dd8389058508d60de823504bf0cac4d94235868a231c46f80d706e227d4963823512ce0cac12f83bd23b61fac483425f92ce2ea44fa8371037620ac41688311efe1f7c7c18851134a064c7b691f70b4604c406d8103097e0c0a11ac8df118e0d144fa92c717521d741b8816f037a06fc0e081bb26f21e343828385105620b47bf87df1f06476c7b68c4f23ee3b9c5ea829f015e1c54195823505fa0c044ea8e7b069604c4123825f1ed62dba1c2d2c70f1a0dc41de91db10e61a942d14345837a0704195860c847b1b0c1e0423ba4a616ca06bc23b118e035c1e38333060e17242ed86fb11e608f41b88745068a28a42ea839d07090d161b8892513a647c415587df068a4632492c3710baa4b2c1ce89a88e8b28dc4e892cb144d0f1e06b8744854f057429d423b81ae246c46383bb045e250c15383710ba217240df801903760f1c99685d521da0ae41de86c30d9602bc32d865f105a093c3ef8389212e27244e3823b0206329420c89bd0c92271431b84051e390f1e0d383c70ba217240de81bb064e4b6a153c2a7073a069c4b042a7945a0dc42e881bf003206ec2ea90ed05720ef436180af0cb6197c416824f141e1f7c1c4856b212e274411e8ff9143a040c1538925270228644fe4943860e1d12499c38912651d162e885c9037a06ec96d40d7918e246c3a2833712660e2406b493b89ca23a23b0c31b0ec124ce0e081bb125b0b1432682c29253040c8f1492790563dfc7bc84b2922b0c24480c37319a63ea2479c167251123561b9830f13961dc2456cee70fcb3f9441f45d98b0a16822ead1090779148e09d852289672fec8ba924e878f0e741cc894e878b164c2d943c182064a221dfc5830f190e160d3895a86a7000c117429d8af6270a11bc6d3004108be47680d785022352011c37d0f81000e0118003069607040dd832d058605949a6402380060ebc1d68023078a25ca011c0d70ed6008c00183af075a175c2e885c90bb61a4411787270df608dc1e38992846f175c2e4876b0cee08dc4b489b10cc2282211bc1bd0baa1c2c13e8988845f08bc0b880d70046000c1d783ad072e1d1419d8237258a1644323829d04fa25b41bc91d719010a7600183af12d226bc4ce823986fa19842698da0846f275c11b8992845f000c1d888cc81af000c1d888cd1242000c2c88171075a17442ed81bb01ae1c9c1df88df11ca245411788d481af035c00183ad0352237c4728003072e246c46a92fb06a6240206bc003075e236a011c0231236248400183af11b6035c14e8003075e0ec40de8239249e4bb41b5c25b04b238f211cc0d711be1d7400183ad11ca22f40b88003072e0a1c97e88d481af0a7406b875d00060ebc1d683b1072e06f40dd8947129a259c4a7894b06fa160c143821b06d622ac3b983850f1a22f497e82391a210e16346895686d73de438a878d04b234ea14ec3c3000508de1be875d13d626dc14385b9043622b206bc2370e8a2432011c6c3046e1e4c5f58011003e000c1a587810aee035c01192fb025e0ebc1d683b1072e235414e89d713d6259c4db8a15128628ac1ba828702e2086c8e380b9021a1f7463a8714853b008c008812f11be1d7c1ba829d12aa256c4a7894b124e471c143821b21f90a761ba875f02e2)) (q (ReplayFast.packedGroup 6 0x3de44cf8f7f1ed63b9c97f89650d6617ac8c48006943b1e845f54a19843e091a50bc3090d9e240250ac4e70ae21c0a2cec4cd0b39284e0a18026941f2aa453b8b01068a2c324f0c9e10e4d271e54d83a715ba038c4e34a09848e092c2fb91ba938f2a6c5748adb138e2b72020c38f0081281e1f292030591280e0e68fa104961dd46894a0183ce0c9c97049ffa50e4aac33385e893fb17a43aa49f589aa0fac22649eb872201fa4f3c3b306564c644f349e9818e009a4f3c91105fe031c148802693cb15ec08e86e9066e4eb49b7829c93c702bc7d749e18c4211423ecc13d0fb200224efc66f0cd20bb2369c6d311e127761b991db1891276e1bb818493af24e484146bf9f864c32279c5670d7e13ca4eac3f70a21208e3ef8f768f5b1eb441149d38b1a459a4e8c7672059237e1c4824c801f003c1ff43d187a2237a3d7c3d10f5d13061e884c080130f4400447a387a21e8a003c3d1000d208e1e888228f4f0f443d349cd925e058410a468b8b623c3230cc68b0f0e186425a49cb897e25224e4c3790f81266e7de887286330a2c4cd421d863208724e3c68d098647aa3f7c58f0d12038c82587ef12a524b622c904b01c61a348f9400f801e13ca48bc3371abd1f961c481cd051624b20d6c917163606b43f249c5843e4b743d5868101b6254a4e1c445224a3eaa198c331041d245e590891715c226f458448899112270634f9372937b132c4ddc68526e526de26582d0922f06b40d28a7281bb017406e86838fbe3e0c34148fd874e132c07182628f2b3f9450d41ad964206b455281b516111a0e1e8837f212e061465580f90066455a16ec3ab0ebe05c47bf8f7905ba1c5210ec3810516266c1ea41ad964223f410e8abb035a2a341ba828113762b820d6c21d15761e543418917035908763ca821d136e2a3247ecb2111fa2a343ca89b7850206a4570490585160c6c6dc48fd963e2c843ca821d15760de4341821f075e4b444558cab13862bf210ec21d0f2b1e54570890511fa2aec3ca868395c21a0c18492df159d23f63ca8ae111fa24161408a8c91fb23f452b479594ae241458f89b713821e544de8b1a9383295c55d8377075e08ac58e9215159e0e1c94b49bb875e498c11589ba936f295c4828b1f070e0ebc19783cb0f2a1e4c58d89b71639243e3ee88ab187a2f52482c9c124022a341298905121d245e1d78591043e245c9688afd10e22eda4e1c3af043e3314968865b227927060d78b1a937b2f6458449bb963a485456749b7a4c649e4567492394462eda487c3d117b20dec2dc8661115622d46c88f7f0f6e02d48cb8bfb030603e43d748fd843e4b7c7d08acf015e1f4457088ef865a083a3e8c3ab21da4664871468384a60e741408a8d25be087c56780e715763e84057868321da295a341c281151a094c96f8acf01ce2aec10ec38f039a322410f8f9b1f42047419982c905860d54146828f0bfe3f8c0af84d681cf16443af839d02e20db41439167189224dc3418685105604dc7bf871517f6027c07387d10439233e2c78b088fcb069c53941ad835a2c6a255c3d10d9601747d38d35116a03e408487b7027a313c74b87d687ab1fac45e899f232e1c14098848c87a30f4449143d38dd20e3448e43d187aa0f4c48787e5250222f41e887eb249e160c43985a317f612ac47e43d187a2069446743d191de0f4448749b58d4a1e324d9c6ef0ff526c638d871705d926be1938cd6935b0dc409d858b126d26ae1ce90ec935319447f442ab850e0c2c15549a78cde1e124cec09708a924461c9829d1222046c013494d8726267444b894d053926960a680c91347057414e40c98186032401349a18bf217dc4664475943628e423a499d809a39a491288cc929b3394466412b8af6139c37a812b0a1d23261cc80188fcb23240d487e5121f253448747e591de248c1e8c8fd09960f423b8c7e50ee101261c9857b00920a7402684070802180446649998c6e1ce24cad24f09562fea4c9c45f05d908f67c187df212e08f4897498d8b2642f24c4c5df004e0fdc28649838dea3eaa3f9c58b0fe52606820852090af1e4422243d18b1a0f441e9885692ff0ff436e497b8c5a0b324bac4c5096925ce342916692db0fcc93f417f87d634c485881030eea46dc0bf48e98d9a23a2431c70910c648224a4c3eb12921b0c67c93c30cb6183c8264969861a4cb24a6c94d034e233a4b3c4c521b9253649188fd246616440b8875f129a22f242bd19f0d0a215a4b2c373189125862b589e892bf22f491948658cbe2f523f9c13b0a4221943f98cb092b7165c8ff49578c5a07920cec6f30339255658184c3161d0e161d981e704e20e141ae83071b71253e7bf8f7901d925361e983d51015252e1d9925a929315c469a912f020622d480e8e62928f199c17649438ada1e12499d37720e1249e1d6892f1822079c1ae870522aa09c2492c68d0c2524867d5879e91730d547d94257898a467c34288b883bf095c02f81de923718843a3864881d717fc32882ec8007000c07548e180062382144c00305110f9e00183e6915f000c45745ef800617ba235c00308d511b6001846c882f000c20b40058006001242ac00310a91aee00186ba8db7000c36d4151800605420a2c0030289172600185c88c17000c30546f380061bca1b5c00306d5176e00185da8bd3000c2f448858006) (q (ReplayFast.packedGroup 6 0x29a456c8adb075613343f487ff02621c1408e83370a7611a40b5806f13c104a62668efa813f001c053838f013e15d4094912718fa067c08f8bbd03160f7c9c486c3015e0304509826106263b9c17988b5054e2c12189cb0308ea2c3a179c39f06e63b9c45588b71ef21ee49bc83bd0e0a0c1c29d843d02d509865738ab115b62b741bc87951f51027e053809f165a2c1458c819f271209845619235116a0a9e4288a1b1621098604f80a7033e29ec8a2852d1622038c50f8aac813f001c053822d033e0a9c179839f124a027c5818a7915820db413083bd06122b540a78c1d05072aac0da8b0e84c3160c41888510625027e1798925073e160c2cd809f065609842d786c31dce22ac45a89ef1efe3de4428920517f61e3414185a284c329b45378795122d027e17989251086271c1b9839f0b061f3450b8d6d05b61c3c3888ee725fe0ef48b385eb1056192c7bf82dd17f606dc130809f0f59285e5648acd155e2b2c3ca9234938f29c45338a1714c92496382871f26f223143dc88431582173c56a48438b064de446188510b46210c45e491794e248d453242f38b062b6c07e88b510a2286c56e42a78b06001c05382a705e636f44f0854d0a9611a409887cd160629e45878bbb10e2286a3e6c58306e609543e08a6c85e7047448b83370b061c144d89379044622f44618f8310a20bcc581831394362c3a179d145023a0e3c77392ff0d86196c6a2824d0182284c470816a854f001c053817514d20a9c1b589c6854f029c15387051b7a2784234813114d22b6c5628add09860262175cadb15ba28ec54d84c312490a9e2c18adb158a2b741d287cd143509561cf858306e6166c8cb89370fd60c1c0f1cf831dce1b0c2d740fd95be2b9c91a8ab0818f16045884007814e031c24c859b0f3a145c0cf9389054e1684438887310fa3dfc7c187b903c60c4c8cb805d000e0bcc07e906f247503f618e828b0081001e7bc924f15ca001c59440c7818e0e3c07e8575025231f408f8bbd0c0a062c0608a1304aa0bac9748dbd24aa27a212ac129071e15d408f818b0182284c5de914513c21b8c470840f1b7a01f412a816a81fb067c9c4859b0f3a168443888731efe3de47c181e30626267c8cb8705026236f423489e10cfe03f24f0c38f023a451451344698a9a452a189cae9165a2cac2348b1885e749e4562831315a9031e1c780c700ea0bcc2ba819f023e4c5a179c0db05e5206e55f923516291efe59486cf157d14b65748b051622130c99440fd81fa3d7a063c0db014e031c179849998fa04a49088bbc85e7067c153d3890b4221c44398f7f1f06078c9358bfb15d1078e5388a6914ee11a453c40c7871e031c0f18c7d0aea047c0948bbd03160bac0608a130a75078e0cf93890cfe166c3ce8f5f0b4241bc4388ae51656078c53b40c7814e0e3c15380c1018e061c8a28a1311c24a32153ccdd023a062c2a6854b0a6e14d40a7816102c6387c69482c9051e463c4f040fda0de2ca455f859f162902f61ae8c9e814f166c0668cf7014e02f47d580fd10361b64372885901ea046c088867d1462104417640fd9f56111467b87a10e820a9a05ec59b0f3e08b40be8467019a067c2cd8d791986273c67b816502ba03f4053811b022228c403d840f017a10442bc817505e649b43aa8e690893137c24c42f38a5a149c38b8a3305da190c3ad8607042502f62cd879d05e6384473c8e2f0056112404d87bf017903f606680a719ee166c0cf811b022228c40ae81651af214ec03e862f14ae4e3c38b866b14e62a343cf80fc951b0e3c7d740fd8c5e1c5c3358d7919ee03f466180cd071e05d41dc8d7505da190c5dc875a94e733dc0ae853b271e03f40b281e90f3e29ca335c6710cd60bb2539d38f0c5e0e3c0ba83b91aea4e6c32384a108a1295e67b859b033e057429d8705139e35e49c4879d0cfe16847af887120de3de4595899f14ed28c6518802683832a5c9678aa8814f029c0cf885901e5029e67b80cd0af205d42cd81c100ea295c0cf8cc3023604443cf802708c2029c01a903d0eaa1d64734915f0931029e03a80a7019a15e41c78175048e00b481e8fd494af35e406d819f139e0bce2cd879d0cfe3d7c8378ae524d629da0e0ccf702ba35e406d838f02ea067c66181650a7603cc10f8a73005a331433581c105e609a498a41c183a21c149c48215038220bc1cb8a57227129ce10f80cd071e091a52bcf7f1ef2064c3c58a7a94833dcc9bc4a3f8dd23eaa44bc401231e17ec3008c548897103431f844a878f0e3c44b83c6856300b41584a3d815a49b423189b08d7b3bf435e8b411de928ee1d493948c8318ec32082ec94731c5c3a087da833b0edc0ce4a3789da14e251ac40f08961d1c29d4a2fa56628bc8214a33a50619f2518c563226d28be337866913612336466866f0cd226c436082ec8fb7277c46646c189da1b02305c33300820d841aa811d039a0f94879829d0182031c3d087db248e0234334860b0bba189440741f7823a0a740609145018e009c2cd8a1d03ee28b63d0924683ef3de47bf86690bba07dc2594a1f843e3e845148f9b143d28ae0a7802494530ccc0e6808d24bd173e1b685ce85df2e4c1778b98942705345094a27831627a606089e8944b0e3c0ba821f076627443d08beb248e19bc37f4911815a2442511c291003d287e0608026800f) (ReplayFast.packedGroup 6 0x214c3ef87b91eda173c130810301b645b43988403096e17b458144b78b02116426184b68bdb0db42e88b01061e1b2c2ea839f16091366237831304aa0bac27392851ede21cc43e87b90b9e28c2237c31304aa001c2378a5b1ede21f43dc92cf14bd11be18982550b0203bc17584e7000e14f49428a5d149624542e786c3106242c44288a1b14a10c4e5068255800e166c0d8825505d6139c8558705162229041894255800e294c55b82eb01de166c237938914de0954450872515f2040c2f68bb684ab2c441ce836d161e4b1c3c6878b0d021c1412a813108d2240c3f5882d0326173c12d8acb070a2a82237c00714a62adc07782eb09ce063429e9285145a2c3c56585d107320c2457c90ed08de3212175c007136a160451282eb09b227847b744d986da296c1878019073e297a175c0070b3606c40778a25000e26d42c08a27145e28e4438887310fa214c3ef87b921c63db48f885cf015e040c56682eb09b2130c57d4a39800e3dbc4da4a2f800e26d44de894e944f26f452f4a25800e26d4506c9bd158526d655b8a53160e47c43ee87df1ef221cc58889a98b060e7c4da85a2914342c489284448be717cc8ec45db9352176a2e8d0b10c9a45b229ec391029228ba26cc71f076a44040ab92852206036c936846909da100c206844f0dca12f44ef82ed06ba1a0432c42eb82921c943398577088a3eac37287410e9a42ac29d816b0a7a365a077c0070b3603bc56c8ab1149a2b7426385810b4621cc50687df23e22b7c9cf81031f060ddc5128ae70ba23ea448186c30ae2144426c90191d3503f63d187c681df201c003859b214a0bac51380fd14ee03bc53d40fd944e001c17588a10b36165c07e8391029228e4273857312b642f44bd862d22024a9c3d08780947316944f0c87310fa1f7c3dc91f1162a4b3c58c40fd93c216042d1887310fa03f43dc84e70b9e25ec130d10104c22b5a4f0cb0d161e17cc7d348a19492296c0778a5e85d7001c4f08a271472289445085810b4621cc43e87df0f7247c42e782eb14e122864508b06947327842cd8a2d0b02168c439887d0f7206c42e787df23e20bac273928514632b548ed802115ad0bae1758acc945b29bc58792cb160e139c9428acb0b9e20c442885a30b062c42513cab70b02168c4388f79233e2b0a4f0ca491486294c2c085a310fa1ee42e78a4b05d71c7c88082eb13c12896273857307221b9c39290431f5646e250ec0cb0f59285e60a8c4523e22db2506c4df0f423ce24bdc1490b2e42ac4bd853693df19244f3c5fd0419239610f88e493c3065429d49c7808e4222450c8a123e116be83785ae929f253c58c47bf808642ea2d7c7bf162903f63ef8f8301fa16bc52e8b1723e22b024d3ca4d23e22ac24d1c59b000e06c24a7ca5f15864b2c596492586e60dc452e492196320b545514917953a0b5457b490192b22b5a479c34b228122060bc8a0c90871d04490481b89da19aa372c3910dca269a3f4c3910c761d2c4ef87848f9b290c5328a71259629e23d6ca31018a009a3cac27f153d1c4626584d115f11c3e13f8a628c971604537460b9536412c56e42d79d720b5c76b40cd819a19cc24d45eb873a4ada2d7c81b20de3b9a2cec38f004e27a408d818a8a5b134456d44cd8b022b7214ac4e117463ce20e0c223049904ae14a925481cf05340a189e91345029e0ac8153004d027e3618900800f027c0538b0515d2001c07383c709a2169443e87b9033e29ec1ce926902622794561836d189209fc1848aad183a2b5a073c59b000e027c59580a7160a2ba45888581143621f43dc819f14f60e7495b8ac3228a182a04fc00701ce06f400380e70256070404f4499a59e29920e0c88310fa1ee44de831281cf029c04f858303ee2edc04f80070382067c1e389e5073e160c1c7822d10e23de43c682ef04a6087c073814f06564e3c12f83b313ce18c414980c108eb277c12643c78af61c6c51c88ae81cf26f45378ab715960c2407342ef937a1a1c55041f7937a2be20e0c09f000e166c441887d0f72067c0fb82ef04c228940e0888310fa1ee44388f791ba20c4e55b92cf16190bbe34c8883059e1c2c1778abf06da0a9a0fbc19f013e0e7c9078699110621c4003857b0b36047450e838f062607dc145831d0586434451641f7800e299c56581f7036a2a62189c70b20c5098656992cf155d027e04f81e394d204a65ec8adc813f029c56d8583176e21c47bc8853013e2b1488080db15ba1a144a9409fa3ce2b72003c0a7013e04a40038b0515ee133424c8ac3165a2c640cf938911e5001e094809f000e029c130819f09320e7c2c181e3160629e45608af506da167400c8871054e253c1838ad5240a2aaa0f1c1e305e74e3c175d00704bd078e0f189c6854f0e7c4388d6b10f9078e1b9839f0b06220c00c81e3159a167c55742618b0604a404f80a70b362b9c56c8ab115b60de426685a310e63e0c07e8fa909ce1b0c44081290b06029c56d809f15b213342d188731f0603f427380070aea2b9c55883791f521b0c28787730cb60e3c94281871f5e0baa094c09f000e029c0948ae9165a2c1457b8373099a16944398f830ee63b9c32d86c30951078e8c488708253029c003809f224e0f1c2cd84d903c62c5c5818af507c204a20f1c00704c20cdc2cd88830d3221cc38281e284c3067c04f80a7000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c4953822321f61962479cff321c20852289c00b039e23cc28983da922b053c04889149437154c4da4a0d8016073c4e34a07829a050c4e381cf0f5927be1ae822305fe278639082ec837f13b40df49c787b6083431f9004936b0c044e382fe892f1e647d585770ce620cc24b8f690aba155c4da853f0e421c8c176917303a20f6a4e3c29103da1eb24dcc1cd140d24867f989208b9b0c0417f81ff23c1171e0d48939006a0f0c47985cd136a26e431086250b8e2544106880f0f32034411f801f003a0a5a4dcc1a907860e0c96483db1916421c068823f003a4c324dad0071241268e207807c922b023448a4957a00e470c180471993d2061c0a9c1530e3125167d5879891e740144794921937223ca48ac1650e321eb20dfc721037d240e0d492be91e727bc10a4045870606a40a7816b008a439c846801d039a04ba470c215041a17f482b4487890e143a46fcfdf138e092229ec3690a7a4c2c29c48a18ece19ac61d4897a2de14d2039c07300d2085242ac753075e087c1c1833b0c8e3f1c04b83db042a00b413681eb00e619f47e882ed13620da435c87568ea70ebc10f83831ffa03dc315833b0bca3f0c34783dd0ed2032c0628a1303d2025c38dc16b0e361eb22f2c0f71ffa18ac19d83af0662087c3c983830bca3f0c7e0868f12821da412481ff0f561d4a380c1a5000914262ab91fe889f191c19d8097042e074410a8c8b25921e4c1c180f510aa103c7f9935b0e3e053c22789f1052605ac14887010a121eb426e8fdc90ab114422984dd091619f424489b1049a14ec6de81430ac5210e2e08f5c90630f2400247e986620bcc14b91951f861d5c0ff85f48ea74b2484380d106d200748ca92d88bcb0ebc10f83831fbe1a442f286748d531a7c3548f3c8d83092c123866b06ba1b0238dc179201d1bb60e68d131f4107e67f981f90a75181e19d8fd71a02191c7ff860713611a461268603048d0ab61a082ac8d13431c348866b0381145696b866a82b307cc0ac85148be7087c8418247049a180c33a864f24b514f62af92e506d1133601389e90159102e4d8930b1ae90ba60a9856305e10abe7f987470c4a4c4429d40ef95ca29345628adf05562ac2003c37906ee2d8a002c6ed01de0abc4358005000e166c573853d149a0dfc56d84cd0f810abe15786ed000a001c2cd8a4d15be2b9456e84cb0be62b9c2228bf4855f0abc17480ee855f166c00380ef081603d433e81b10d120aba205c00515362ba456d84d105a903c63748c3f01e215342a5871b08161d4c206841120210ba6003859b05d206c239fc59702920672376c59b0f4203bc3cf86e90eca1bb44d18597076e352419b81491a8a067239cc73905b61cfa398c57312891bb62cd87a1000a2a6c077859b15d21e7c16a8a3f0a591b7e1c48f988bcf1534656455382b2054c3d644b794a6291c8258a4287db04948b641d987320e6c54c419788c640f2078c9df0aa50016003859b036203c4077821f071205248a28597033a075c973800481e300141f6859b000e03bc29e81b10292165c46b80f50cfa1a243d08445096e076429b84ed0bce1c8c335831d0e4603d433e91450dbe065c99c80f08bcf1c1470f85e68dbf052488086df21fe023c03e41d98b36001c07780050a7a0fb407a867d0d121e8425b84450e0a235c0d8862d081e03c43388fef0bcd03c68a283890dbe065c07890930ac6076467482ec8dbf03643d680cb11e51a2619b884313621bb4321875a8bcf1a647af8b1916561b2459643ed8b36001c0d8814901de45141c4859b215614ec27682af0f4203d433e84b7081a36f433582ed03b20fb48498a1d1b2d12de2cd82ef900e4f12157d0ab09da052429d8337147e1e7c3aa87590dda188c17681f781ea19f2002c59b000e06c40a480ef228a165c0fb84e7024a42f429b862d05de0edc0ce80d9001a002c16688e1000a05ac28890f9055e179a177c1f70b36001c0d881490b2e42f438280ef096e1e8426e871101ea4f242f68f4484c32c142618b1083ef166c26e81f70b361e843888f3883ef166c00380ef066e06c40a491450b2e07dc10f83b7033a0364090901b267907de2cd84dd01de0cdc38880f503ee1b7c1308f4505de17b65568689162109862cd800701de0cdc0d88cff029245141c4879f0dd235142f680d9203e225c51a856304c21c6c4ef88de84c311a413046df92424d84836891683ef07dc58245ed8b361e7c374833706aa31622a0ce031e663bec9a28eb880f3139c29a8079217914f62b884e7036205dc2cb8a3309ce04940a490ab1ff6224420b895a89b34a3c04b91c2896f139c09281e1066e0524855895b12ae05aa239c39f07322e72237c5410b410c4e311853a85d30edc10f9145066e052406c86f30242406c0b542618fd21d5a12ac57710a903be00380ef04aa2ac45268add04c22b7c7b788730fbe21347c1939f020645b456d845909860ba45728fa715ce0e442b9927f07be11cc32d8fe905d7166c3d042e995ba2b6c558810315be16041bb87250f822b9a130d1f10fbe0f3a12ac0070b3606c4189825501de0bac273859b02ee165c23784b70eca0e442b9853d0ace22847b7887310fa1f7c3dc8f6d0b9e098408180a90a1e49fc0a487312156119436f843d0c5a088c39382e902d512de237831304aa0bac27380ef09b23dbc438887310fa) (ReplayFast.packedGroup 6 0x142cd815f029a0cf407b414d91de06941d7821f07061e6449f8a410eca3f7c817846d0a0a0cec0a68fc30ab6098a07bc1a911de06941d7821f0f2603dc06d930f05f2139c14b817b0ab63f4450980750a6d0a5e0d280f7205e06a447783af043e0e0c19d867108160a5c2828247105e21543f442979f86363414b872b0a690cee1d7821f07063f7c61d86bf0a090be64a787cd1efa4b445838ab709f22c3a07bc1a9075e087c1c18ffd01ee1d4c7e1862b006a19ac1ee92c1049203140fe8a1303d21c6a0afc005008a23bc0d283af043e0e0c2cd83c90352137438883b10f32057c06d88df205e275c19d877506c6091c00f82971f8617d40ff909c82bf0ebc1c18ffd01ee3f047e1815f07ba31cc17c43b191de06941d7821f07061e4c2f288df205e275c1b186911476091a19dcb2b14ee3df458642f9875e087c1c18fdf18764b4c98642e9800228d41b142d5948e06d452942af955a29ec0718b10855721cc0c3cf83030d08fe3118534846b29dc93c8a6683a30744556420d98963d320fccaa901c62c320fbcaa920962c320f8cb0d160e2b2c52982ab156d0746588904b14f5061e903882281971a1c3c4407d89a60b52022c00520ba00141c180452532032c0c381a50672025c951835701ea01f45d7844525f208d47f981d1039a0fb49da91451c3e36f43d641d1888a00140d481a503a245b485883eb02ba11442db853a83a32ebc07a894f0d0e3d6a0c3c0cb000a0e0c02292990676181c1e583b103ee01f6388807c81970014022859b034a201c26f80f5175e392412d8f4480fb2ebc16a854080ef27a40c39254808b001482e804500fa2454022807700fa44049c4800506420eb42cd80cb127e4b0450d8705175e16849ce8871162223d453d40cb86420eb4323871f07b6073c50d407d80ee025c0228077000a166c03e83c901ea19f4227893f0f323eac0e880cb039a09540f889c681973eac93a80ca83a30fac31740cb9fe640149538f8880fb011403b80050b360e0c1e483c3141a49bc106821503a218fc07a893f0f3219f47d582ed254e01f4503853a80fb103c21f843b0f5a126c11f92d680ef0114002859b00ee01f448a838306420eb40f780cb0e3e0be42a984968197286c06581cf042e45cc360407d80ee144c03b80450b3601f4157862522e6251203ec83100ee0114002859b07b6204c0e881cf03f224fc03e880709be426a03ec7991f560e0c31590b30d1201f48c541f99fe603d433e89b11f121eb400e8a1303f1088e53c9251165901de00281a5100e2ebc07a859b09be295a022c70101e6011404b8045000a0e0c03b83210e02166c2708ba305d207bc0fe820304460f043cc8a0f07b21dd484e43d987060924125822112050f06179807685d32e8c2cd84e1000a01dc19083ad03da0f0438f87230f3203d44ef909b00ee1c8c38f85c70c9107b639092e0808b00141c1807706420eb42cd804503de14240f682170c8a191c3cc814f13de092432d89df00022742111c2230d2507b60f681ef07060c841d6802d03a2073c1ec82e913de0ab41b482ed0522009c23180ad048a03d432c450980ee01140f780050e02166c2708ba3153a401c28485c705e619222e3c005070601dc19083ad0e0217dc0a785cd175e1c149ce85408a132a341ed4475958647c452f41c194ca47c45214045800a0e0c03b8321075a166c106821503a2171c937863f01ea1e6423a81c1047e09140a78c73055a0bb402285090cb1070635e872105da277c0e044758642085431f820d039e07441c183ad081e0f6423a823f048a0ab402281a9108a289223ac6bd0a661c844f784748d7b4b8489584748b8f246c1e0c14f060101de38080f300ee144c1e04541962229ec3f78b048a2701b40b081f8878301dc04b80771062166c2708ba302c203d41e044b7a032284412443c194ae39cc16b8a9880ef0f042898ff30e22166c26e8701271220c4002838308a618940ff900500ee06a449c853b02d6168c5048a030e0a040c43888731efe1f7c25b8183273e0d049bd8ac28a270f044188005041a0734937859b09ba0e0c1e18513089a463c07a8799143a15cc0ae8407022a268c29d878526160f64417451390620f0493787110b361374479854087831c442cd84dd0e0229cc54e8ff3106200142cd89170a261af41e081d10b8e092a35ec3fd245e1af254ecaeb153a2bb43f78a6a922f3fcc00282af07b6245c546d0190d7929ce418820d20321c442cd84dd0a8303d42a04a579d86390a51dca3b105d0bde3b292470af60bda4dac9b50a750bde17b89de90270cb464542238446347a156c3ad13a1098e10f8fbb052e14e42b083688303168c43888731ef21f7c409892703022cfc5a982ad04c529067fe80f711de087c1c187991f8224fc7e18fab1fbe092437f92f9067207a406281fd0bbe284c0b54a3ba3660a5a51cc1f5144d237e10f838311bd1de63bc8669237d28d632d8c72926b139c49a4a338bee47f2518c40d0c4214ea517c54b219128b62768440944f1c8c18049b589da1c9a24bc7990ce64b0426f8496924307341f28fa08aa71e647d586732582154c4da872303ee11c2317c471081a18fc228407d81960314509816b0bbe01f4207892080fb14ec03e862f254e2512512c57313be1e1432c8470943b15cc273850f0a1a1dd447984530c7e)) (q (ReplayFast.packedGroup 6 0xeb49a8427788d606a439885850b4221cc3ef88711efe145c0028aad075649e43ff8bfb232e1c1402e8131091a2d245f8899704ee2ec2041cb8d0fb22e242bf81a916622e2c197883f10e221cc7bc885f0fbe2e3c4ad8581072e0d042dd8183170e040c92b87fb02621b84246808320e11f665c58b8f0b0649e42d08b8110e2053c7bc848d0e0a3edc5c2427786f64e440588183006609da161c01f13f2298c5558a9b14122aa40d687d908f226e44ea828b063a2a8c54f84d105851f662cd8479141a047414e857b071a0c7488b82450fb128360d68013802604ec54c4a098b36269423c49d593aa215454c49d5969e148c5a448a9863a053c39183010c6214ea266cf79099a2d421d6c3ad11511ec660087b10b722eca04cc13b0131007e4ea801f034a2a6a503c5770c0d28061f68aa093ff0fb455b49fd9e1a3d447538c831e4d26e6435812507120ccc4dc49f9800a11e24f7c1d5269d27560d2801f01962ba24e3cf6f15b90b5e16b8e728233065408c49b794ba16e452249ad89a24f2239acf611dd61cd47a849a58aee19cc3ec49a3815a051200fc27f152e09fc00f8aa9155a26944d181ac934b067c5238aad0b06098c0a4869903da49e4382830719222a624d1c7090d31031e2c180c692b71c243ff41d989ce05244ad84d92155007e4d18967078609fc54b8a3f003e2a7c0ec8a99155a1344389937a9347268c13f8a9693470cdc4b383c30712067c4c5827f148e061c4c9c873107d262e13f8aaa9313132c587496d87120cdc0bb83b5051627e46b88d750bd1259e1dd847892c72c6447b8acc858707341c482c318b2040c361843e92bb132c58849458eba243c15c92af21d924fe2b88988927b050495e49378cb63532496c0df00ba1a0a493c49b20560fd44c94917a726380a48ac04d07f908be0b392eb045d24261ab835d064e0bea32ac4e50a3d03b645e87eb01d911de32a847692071d8480548ff869a258a148c291022a483242ec59112590b161459117058a040c361885c889b113423847d9871a4eb44c5470786564a744ff4277820e1f6212ac66d04a9088613b822111bd0b8e112814481f71d7c0b88f790e2a267c38380fa816f05c405b425d84ba0b8a05bc59106e20e7c3af802122ce20b43428349016d23d6374832b13f902de2c88371073e0084876829710fe20ac05b80f91efe1ebc0c948f3898a4862219c53b08d20a247f4405b8866016c476c7a722e1237e0898121004d22864158853138903c667f80f08a8304dc2a08c7090ab0c34227483189ca23a20dcc1b703721c52417c685131d20a6365837911d9075e0eb8026879b0e7c1e692088f47116434289668e171a1c4c745ef8b2205c43af85ef17751bf62b4850e8ddb1bf4658401b8b220e74385830d18ce48dc06d88bf118a09cc40c87b903ba006c171464d86fe23fa1f2c1cd1f421bb432683e488271e8c20948238ebe13948e9920890271c4c4ae47e9a5c64b3a331c663017231448e289ec8fc3280c62089b88f9b16c476c46d38e161b4a3c2c3910cde17e43c247bb872219bc44347a3914a1d823c4c21f0766288a3b0c629200e09ca226c4550c4611323a9d19717f648cc0c0472b996206b2260c0f909811c6e365830f05f11c06098898c86330c7c18c46fd8fe2230c8a846c18d02252a35fc04709ad1af66588bc68d5308942de404b86de0db45e2401f85160ed40bb801f04420e246ba804a8d270d741a782c68d13116456e46719506314452646658d0a2b7232bd06b10e105460e686ed18820b22025c31f0dd235c402585e902a245822c0c8f7170240845cc453591ee2cca16ec57f0b02310a118c90f06e635b416e823117a90d9e1b583670a6918be3428db48c57036c46346078f2630fa255cfa711563dfc8cb84ab17f517ce32f8f568bdf138c40845e586de0db453f43218642249a2eac4ed219d173619687e08b8f467c54445bd876641ea2a9c86d14f115063d187ba8a6b0c7c14245098a122f2a289cbd9168514265ec8bc88a0b48cc4148c7689ff160c8fa8786898f1a34263861289f3401c9b34497892e1192270cb5d18a22f2a266cb3124662d32251ca5f01722a5224bc65706d111ce2b9896c88d730145ec8c0688a3158c266444f874626b221fc57f09fd0aee35586a885630aec15840bd871202f221dc3b31401010619980408817048c4ea43ed8b0226da1eec14313490f6e2fb8fc887b31e442de4199866e06621e5c39d08e50f0e00281ac87831d0c48443b187661d821cdc3b30bdd00ee2f8803a8677163425142f986e2175214bc39d126d0a4e1db893c850b0e24235426387360e7c55641ed86e200620c0c0f90f5d057e183818682b318dc1f0843681ef2a843438b1080e32be43328a88808b118c9b54007968a001c37e4005800a0e0c0228071254901ce3858a4a80e3001402283af043e0e0c2cd81a511de03dc191814f035228e40af88a12712056452080db205e1e6449f8fab1fbe09240f392dd1f8e01c4608846d00e61b0c05781c303da1a3c142891b21b61bfc32a816b19c6040c25f818082b30c8c0a78a39035206941d7815905260bcc335875321063f7a0afc045000a03dc191814f147206a41d7821f0706166c17489d102be1e644ef88df0f55057e0d48323034a0ebc1c1879302b21c7c2f985e4829b070453840f7808a) (q (ReplayFast.packedGroup 6 0x3e0c0c18fa902061b0c4698a8305561fec5404317952609de0808277062e09dc0808a7884ef16142d088731f0626dc13b85850b4221cc3ef88711efe094c9c8937f016a2c5c48c810703c22cb21b2c8730fbe21dc44a88490c6e10d461e863884ef161413b431787da29ba177c3ed14a50b8e4cf919709661c1427c42dd8682465a16ccb2d17b22c3a16bc28115b90b1e1f68adc857b079c4be42b385160ec4446892e842f094c56688e3020e2b5c0f0cbd9232e1ebc5fd406980d2420a0ecd27915c9074e1d19342827f04ec14b41218516436408988de82331384612411382f61aa2080c19f1bb204040898119034a044c09f41198cf6166c38884dd056a3d0a080c11902260694080859b027e4e6c1774101834a0a6408c81d9035a1bbc39781130b3604840b0808d012e05940488415006a20cc080879f1cf23c9c4fe851d03c1040637783b702ee0af4159836921ae089406780270202456c6cb4121834a046437783370226166c09081d3042e1d2c32382ee83a70edc0bb802d057a0acc160836905c605aa090c1d9035a1bbc36183370b3604840e9933d0f3e178c7758e111d4e3974728805509763c3427e83ef15dd076619b814903b204844fd4255984e23dc62241e19cca3d8209fc59b0f3d046608981a5023237c40ec82dd0e5206b4199859b0f3a16844388f79027e3d7c7b087331dd507668a2873e828b23dc52541198226046416e8729034a06b4361859b0f3a168443888731ef23e0c09f8f610e120f74596411986660edc2cb814901b245140ec873f1c3e4cc4090809103a60464166853f09da1be48bf8216827f2cac47b8ad28233024c0b541138eca0e34089828b028e0c7486c8cb7214208940fa88df058d044e16c86e91be20e3408980d502321c440d2811305b21ba43a281ad0afe168c43987df0aee37c419b859b09ba078404b86471fba1d5c1d68400823335643cb812506ca04640ce938106ba268a089c2d90dd20e3412a82f50cce04fc0898806827f069416c86e90e8a06b42bf85a310e61f7c6f8838d05ea04fc19b859b028a137c16b81e188263e3c78984050c7d051643987df10e2217c04b86470eae3414382840308364c7c0b584e5020629547b68ade827f35643cb81e10232067424a846b0289044e6f88745066e0edc0bb80970c8e20e42c08757022604fc89d42d785321ba46f8838d05ea4894333825508ce0cdc397876b1e6a3b5c77d83170be220747f3889900761b4472c898f0d62057447a82d68e8b0cdc2cb8149228a067409091f9059119c647b874515a513f641f84e509f915de3388ada85b306942cd87a1140206b416c859b0e222fd216cc38d0aee1e0437082550f06199c17681eb0666166c50682d91412201a16cc7291e8e3afc76f82d913f1283637082550cce0bb419984df1413025c2c04a018b2e05248a2819d02420ccc4fdc09102d527e6569870915ad2236098888c93df0fb41408c1693ab134c57a49b58d0a2dd24d8c4d30b45265e9078685173d263e5aa937f178d23d60f582ec84ab17042e1825490db3da43474839842a16040f482ed004e089467447f795aa0fb456547d9a3c621ca16ec58305b9046608c86f28f63109c78e476d8a9a487a2e4d0d70b911c2e739851d1e250d4e1ae89ef06a518fe1408a888bc7166c20e84d32789173631f864505d912c67c187df096226da163c3b702ee435c2ee82c68b0307ac31f8214898307d488844b1989e4e44549448f936a14da246c3810b9911ae112913687bb44bc7738b6487ab04ec73b43ad8b8a1704396437d8cc2263a009c37d003e004c1d3896b01c60abc07b8c5286fb004c00f80cb14f507b60028a4d15ce21b4541418787161ba417a866d0cce26c467f82ed066e0f74189875680472b6c0118ae681e319841be870a8107219c3414013952e020c00f801314c62ab407881ed07020f0c0c383ad06320f521d6d0391531061e1e19039075649a43ff81310e0a12340d48b4881e307b41d6816f155a03c40c383c309ca0eac2c1875f207249a44b5920f0ffe44b40988705096212345f740f18b062e343c9848f140e1dfc078866917062edc5c488f510e241ac5c043ad83da0eb423583c3075640e493487ff02621c142468bf713f62d22235cb8d13f62cc21d6cc0913f62d420f6c3ad03da11ac2c28aab14fa281c4918a9e88d706a45a88bd9169907b65c68b6f171e27ec50385831662248c5c1418795564bec551415f8d4a1aac4c740138106061c23c8a9b03da0cdc1e18013107e0a2c0af88731f063b9c3618c63148d07b600f8083030e11e454d8b8f0b060dcc19b81ed038e2cc432d85490081004e00983c285570e8c2c285a124d225ac43981370fbe1a0c04d8c4e83db0e2415585a081fb03f441c4187803e40d423c808313ca2aaa06bc6ef066e34941478cdd224e27dc0f0919101ae3e4c2f186472719020e04181ed08d606a41e1883f10e60cbc1c08187148d11ae04183ad940229f213bc5a10fee21ca0f6c083003e09da0afc389073a16142d081ed02be21ca1a0c05d0982060a161c09b0d0509de2cd81b114c616142d088731f0604741c5876b04ee0c7491586c31dce1db43d8865f1af22ff213bc5850b4221cc7c185b910e23dfc53e8d79078632c45f48c2117d9020e00f82c301062aac13b832f0b0a16844388f7f155a) (ReplayFast.packedGroup 6 0x1762658a88804704ec52540138532004c080805d004604a40db405d8202166c0be88370202017404f86ef024a008c06b87fb14d1035e0be80d70b36040402e809f03aa04640d6857f0046076443888731ef20aac47b8a7a81af166c080805d013e04640d6857f004604945b989b303b22dc432b8a7a813f027c14080d6813f035c04f81ad0afe07a40f5802300ba04940808b7d165e0dcc064932311922dc204fc10100ba008c06b81eb03d20d941408b7d165e4c8c5b8809f177907ae06b805d10d60eec17541e981ae0eec080903681af008c08080d7036f29a40ccc1a91485035e06b8023020206640d681b7107e29e48278872836f008c1d6419981ae008c02e81010b7606b42bf819910e23de453b8a67239629ea06bc05d0e62008c080859b044e29a2061c7df1efe1d740b8819303720d02011c05d024a035c01186ef018606a44fb91270b0a06dc2d181ad10e23dfc65881e905022a020f4c1ad19621fdc16140c380ba008c2c280c303b3049437785a3036f1c446528806818704042cd883710e63e0c02e80230dde035c09280c3120a1fec0f48bd28187035c2cd805d004604640d688711efe32c44398337024a0aac16180c31795046619b8125142a24c43238097205205ac29984dd08a5030e1d783811ef23dfc96884b303d60462011c0d7052a030c0118281036d008e0d48a8300460aca061c87103b20a0443881d91efe01740928295019206a406b8023035a32c44f78c1a804706a419980c3004507667bf805d024a0a5406482771ed604c40ec8cdd0aea0ccc09284e7018605ac04b86f681930e2c19980c9005a445a159c83f03590aae7c182ab10ce2b52155c5b916b50a5606b81010b361e6424681b084ef035c2cd8a83044f1e6424641d9835a32c4540411986a61b8c34940d780ba046406b805d023206a4175886a83ab4bec0d8411980ba161408c81998332168a08cc05d06661bd473781250d2625dc1aa828f03aa1cc40d685bb232221c47bf8cb10232199c17681eb25522b5a08cc05d0e6206b44388f7f196221cc3ef83330dea0494349897706aa16ec9688118833306646ee880683331c442d1412797362eb447b8ba681930ccc1c5828b244e044c86c8127004d017602e80c9020204a61408a6080bb032402e8101035229a2064c0c9050201740ec80c9030e04a41554187823a0e2c0ba828b0766172448e412981920eec2cd810100ba07640c3879f066e0474061839d0b3649a4098816b012e0a52064c05d0b3604040ec8187066e03240d68129035220fc43888731efe3e0c65881e9240a1fda094c05d035a06a45e983ab0ffe40e4934870502522f1a011c5850045032613b81d90b36040402e8187066e16140d480230187451408e838b1a8215e40c580c30192284c1134187866e04742bd829d0dd206644bc93ad0d260d541478603090a0acc0c3909512810ace2cc835e855706b41ce926902762a0213bc05d03522a0a113c08d02d507a62dc8c3883b306dc02e828103522ba448281d9158906de54a89050a1249e45484107851624ba02ec05d0202041c5bf810700ba09dc0db8101044e2dc41d289b5241d06de2c18101020e01745bb8b7b0b4249e44388b7110be0c741b282b316f104f61d5895a80bb041c02e8513168d03ee201853680bb161413b85a110e221cc7bf87df00ba0cdc37480fb24d63dac7b680db0262040c4bc82c90d260d5413781fd02d503ee13b805d044e16142d08871020e03ec5408f7f0e5503ee13b805d0b0a1684438810701f62f4c5ec8bcc81f7181c3c98a0701aa15342a58e2f1776128c5ef405d820e09dc1c681e906e216142d0887d0f72312418388730fbe3db4871803324d6026c4388f7f1ed603e4081813100ba0e74129829905f603ec28b82ab057903ee09e87d70f4e06dc4c880fb130d0bee1b8887d0f7223c41538be4857b2f2c4b881e083d316142d0887110be041c13b82bd03d20a2c18e83b31b4a2f841598be283d307a49c18bd283d30cbc1d781ad03d2074c5e542bd84ee041c2c285a110e20af41b2938b04ee041c2c285a110e20cbc1d781e915290af65e88be5065e0ebc0f44107820e04045218281057a041c13b822702020ec45ca8a0705f62e5a1d8c10107620bec53643b1940e2e841d28996857b040408383d30762160c2d0887110be29c41d9831d05660af40d643d3820e040411a83b1820229ea17dc4d10f790aae14583b3123a009426082fa844f0cdc1c6876502420f4a083c281020e297c10bcbd914a507a67bc8f7f25a212cc112822703d607a42ee88df0d2504a60988024820f041c58c8bd9160d041e13b81070b0a248c10b812915d1085e5038b0517b22be2083c5850b4221cc3ef937f020e4e4405a88711efe094c10b8b2b1226078210bc5850b4221c442f8f790666085c0d6852327460acc56b4217866616142d088730fbe4e4405a937f10e23dfc12982ab042e0d961d982bc855716142d088730fbe4dfc0838103272202d44388f790746472c4b59269123e04c43d784cb05564ac457b42ab90e61f7c9c880b526fe041c058854106c909de13b82ab075b040453043178b0a2a5493b83ab24162a22161c6bd179d0aae13b8a45062e09dc155839d06fe1d742c281710b4249ac934887300ba1f7c1a482c303090aae18b837f0b0a09dc2d088730fbe)))) (q (q (ReplayFast.packedGroup 6 0x2b2a0ccc14900ba0e1c03e81c107d62c4413e8f6f155a21cc3ef937f2722040c0578ca500e21dd4952417d81ae03fc5868bd9165505260a4805d01ae06a410b414980ba06a452f40ff81fe035c0e0807d00ba4bec16c8585020b0b4425f89490e2103fe02e81c103524bec1778a5c80fb01f406b8af717b22bb203ec1e1044603fc02e80d703320e1c0db807d254a0a5203ec19901ae161403e85a110e61f7c9c880b1015e21dc424801300ba0a441bd83bf020a042408184d30c6e06dc0be891f00b60f7c0a4429584fa2ab202dc05b086d05260e0859b1e2a1dd4288407d965601f40a44291835210520a4c58502922caa111c1c100ba4bec07fc0d7033216144ea85a310e23de40038b2d044603fa0ccc05d0352293c0f0819884734d8c74d419980ba06a4527805d01ae001c0cc823909a616944388f790b0a06a452f92331902472c266926316ad08e60d48a5a83c3035c2c28238833301740e081a925f6297206bc1c1000e035c0f08199052a15fc0d68a790ba20a4214aca790522272c16840d7833201740e092fb03c2001c53b864b06f629ec4918a6d01ae06b414a82bd22d9035e38480d714dd0666003819900b90a562c18c812396298c533814f064107860038a6b03c2192c1f641e180ba001c0e08a6b0672134c97d8a770b4a21c47bc864b14f6472c6408a6703c2298c0f3906706410786003805d038229ac26992fb14ee169432588711ef229ec8e58a670672004c5ee81e103ce0c840ae8161029e144494988e11cca252a0f0c00714f6032c53141c183822a2c0f0829503820eb42378a44852b0e9c0e0c05d035207020f0c1a900b907060e0800714e229540db8b18838301740d4801303820a542248585129e085c96591f103c22c3a224c9ff15810a560098007038229e452192cb14c9070602e81a903820a542c284490b4111be8f887df086b21cc2ec4295802610520e0c1c1000e004c14a41c180ba06a402e8013000e070421a8414889321c44398f790fbe47c452f923314a510d61ba8793070e10d495093aa838307043ef88731ede29ba21ac10d077d105656181b714910a565328a77052a290a209cabf27462b0a1f6c23914f10f767ed859f16790f4e7ed853516710f3e7828e5b09f63d4a1dfc5850fb216821d8d2d122710eb60098a7e874f001c530438ba40a22aa1afc58306bd0e161758ac8854f15fc447425b94e20d9453c405d80ba2ba400381e280bb0a040038a61152a161412d805d0b45096e1ce858500261794438887d054e3dfc7bc87b91502064c1df8c49060e096c9028a7c86cb18cc41f435f873e00621aac3ab074e300a1a9d1f125961f7c1e78c308523154c536414182820a4217dcb5b246a2d62175d24f0d020e120f6c32b1b4907863ee87df03c242fa0f5c3a9098d07867bf8f7913290766902890e836f16142d080cb01fd05264d880ff90e23dfc8cb88730fbe0dec9bf9391016a03e47bf81710ebe0eac0dc81e081d30cac0a5816a809705ec02540d9861204fa063c12f02f203fa03ac32b26320ecc49e802680e3365c7fd404b8ae2159c230893e800f069406c80c7009606b40cf80750026001c2cb8149217a1c140db80e912aa14b41cf9379117a3de47c1877300e2130c5438ab514a205bc8ed92bb128903a606c80c7009606b40cf80750b2e052485e8705036e4f240f68ada80eb031c2b9804b035a139c2cb81490a6e42f43168705033e03640db8583002607ac03a910b220203a41cb83b7254e14b43c5850f0bca076415ec929117901d62cb8149217a05dc27385370ae61d9481e862d12f601d405484650bbe174c23987270522009a0f5c4e7250a1c449dd82fa81b30694063804b035a036423c40e98292442c1cb937a81b3139c2cb81490a6e0edc06c897b00ea03a415e41b7834a06da0eacae702322b52025c19f009505f658289231529012e0d2804b0e2215fc0be85a303d621cc17d87df028e15dc87182c727921c140ea8478858f128c582404b833e012a161ca5f149229344b78a5a8097069402581b705862b941758adc85870e7c4de895b161906de574819d85022a52025c1a5009611e2049c27f1559012e2cd80c70afe0b0c0d282fb028e0a441958093036e06742aa804b058e2a0c4de8a88858f0dec1408add058e3dbc573835310e5012e009895d15d2012c5888a950b460fb44398b2d06a71f7c373818302062242049c571001a002c09183f7127e05ac2ae803f0126112217dcad7159626f456242eb8e12035a161c1a503d707ac2bf82c30b46257408c89c6858721c443e8f790f7223dc2e78ae883d7004c0f583a50e26027c9bd42bd8bbe45aa063c19f018d0ace34280f68557132c5504295a3e21f7c439846f11d109de545828115bd031e13b80c7034a2b7a13bc0c705022a2a063c1b7018e09dc8f887df10e606944e34277834a004c55841e9834a2ba2063c1b7018e007c8f887dd0fbe3de443989a907764d72063c1b704ee051c063829523e21f747bc93790e0a0752063c01303d21f7c43980c70b4109de13b829523e21f7c4398882852b004c1408a7e84ef004c0f487df105a07ac113c5cf15ad07ae0098ac283d347c456141d9948a09ec52341d5864e30420dbc1a502fb4ea4526412996ca23dc5aa411991ee3dcc2e74101a0ea22aa06bc4cb0d0a13fa04fc4cb156d) (ReplayFast.packedGroup 6 0x6ee00f8199873e483c34092dc823f007c08e8517023e001c7d58445003e166c3d08741029a051c60e414d803240d208fc387000e18547d5867324ea221c888843b0dfd047600c801f075a04740d6857f0b4221c44398f790fbe3e0c0a688f7000e047c1cf920f0d024b7411182fa823f007c08e8019075a06b42bf85a110e61f7c0a68007043e21c47bc88f71f06057c1d7811f07060bec9688fbd024f0694093415f80320e9a08fc7df029a006408f414d803212ac50b411d81ee160c2d088711ef204741b6839f0d320d7c9078705060e1a0418b88f7003205344b183bf1495053600f814b833207d41d98007127a0e4410f82e913a2277c12686bf0491047600c80f70b06168443987df023a0e9c1c3801f075e4b0c00f8007043e160c2d08871075e4b440d28234823b03dc08e801901ee160c2d088730fbe21c408fc01f06460694902814c823b00642c1814b0b4103de00c84a3062d03a632389ae818326f455b40999f6e2b72036c6731fbd006600c8175003e001c18b819f035201b404c80e9073e03045328d7906d6299c38986f126f5030618b80992072007c0ba8007033e06a403680e9018210d47c180f71af20dac0eb40f782be2b02074cab114d20dac065d0391589026600f8007035201b418b819f02ea2b0c53d8d7906d60262060c007035201b40cf89e5158629945ec8ab680db03dc065819f062e01b408c811d0182299c0cf831700da032c07b811d0762030408c84351f06075a060c007071e0af4060811f0aea007c10f80e8823b0c5c12d83170232001c00f811d06ca05f696f8acc823b0c5c003801f25be0752036c0f70196001c0cf8317082a01b453440f781960c5c2bf801f000e067c10f838f165a29ec1bc8365163215d40d4811f057a2ba406080d915ae03a61d981410b3a436c07440cb803e001c0cf83170352216406580f7000e0c5c00f819f10b2032c08e89bd14dd0476003801f10b20c5c0cf80cb02320db42bf87110b4621c41488bd9159503de0d4819f03c5032e2bf801f15d229ec130836d01b24ca43158ad68033006407b81a9033e05d408e859b0f3a0c5c2bf80070b4221c46e180ca823b007c003819f043e0e3c18b817515862cb4574817d023a22b41b0802d19e103de0d48019003e001c0cf831705de0e3c07b83ab20720c841d981bb0aea0af40a080c10b3a07cc7f141bb853211241b284b2803300640d483930eca05d400f8007062e087c0cf817d019621c444140cb803e3dfc7bc80cb104a104c532417d803e2b0c53d85bd03a62b5a00cc1a9062e006407b8393033e0ec415e80af0b361e840dd924714ee2c34580865b0a0903de5958ae903d20c5a00cc59b0f42006407b83168033166c3d08beb0532491c2ff86ff0d72007c5958ae9000e0c5c0be8673003106ee4b78a6915b613440dd41e9833e0db41538a7a81ef2fac92385ff05321bfc35c9275107e21c47bf8f79000e007c0be821f01ee0ecc065c671087d007e06581a503d20ea400f82ab03d50ea600f8a9a83d726ec55041e9955a007e239846f03d2032c00f827f03d50a7652e92cd058507ae1d48007053a0f0c56e8a4d12b61a340f5861315b212fc2968949096d12ee2cd89c2896f001c5738ae5259a0a76003829d078512ce4ad8b2889630eb40d6857f13922da2255c76b129d07a613f81e889472c6452f83bf877e47c2239c1a5019507a60f480ca88df067c065406da0720e3c15e811f158a0cac0a089e901d201b441f88e710e1112655c8b15163225bc56f40cb862e032c9c48a63089229ea04ccad704c20262224cc811186214441f40cb9696032c47e8b1083af2b546108ac882270e2418e811302420a2c88b90d903ad10fe99a8a68886f09fc551441b84fe291a20acae706ca2b7a1f6cb611866001c8f883c3077f1f7c4c94399961a2714580429d853220fc0a5c8730fbe0e9a00cc57f061e0db441f801910ea0e5c1ce83990f6629b45388a6709a21b3439d843f0e0a040c14e8327127a27a40a592668763273c00342a7873a0a9a1d6c005000d0e9e4d38ade86ab173c56943538ee22b92190cad30ee22b5218bc3c3000d0bde52980e3148d0bbe53c877114ed0b960d28a6485b3189418042d1865617a43ac42c796560b9456b42bd8aea4c4a14dc495226d0a562a284b485234814183835e850b30d41a98c0c8483001c1c890430dce0dc40b7887110e621f43ef87b91eda0ef408182a105360a9414282190482343c38a428587221b9c25b8510844721cc43e81e10fbe1ee48f885cf184d085e7de88bc83c30ddc4398cd110f9030e061882c8383160c1d841b7863a0a120afc3730b0a057c4e08da08097012c49f4121863a04820ccc3b324b103de1c780f681af155c06b40c9823a03220bfc39d06a905e60bc878882fb05dc47241598e2e17520a4c57302fd04163b2877881ff133c0ac40f782ea0bda06bc54f0bb501f620d84d880bb163430c4007800e017418b8a6080e34794255405d80e2035c0a4858500ba06a438885a310e221cc7bc87df2722314457c9233058d01c607b807d03820fac06b814901fe161402e81a9002604144c485a310e61f7c258937f015e040c0388be7194903de06b814906f6070403e817d03320eac5ec895b035a45b4081815d03061f747bf8f7917f6267c92791cb01b61c1434080f724e2)) (q (ReplayFast.packedGroup 6 0x145938b0b0b1e25ca00cc1a901b2006404a81870356067c08f4095833e03640d58095023a006406480f6812b03640d580190026032400281ab0ed6067c3b28095151e0dbc060409581b206ac00c8175104a025404c414595ea2c3c58b8b0307c2101477b4129876607cc87b90d881b306ac0028abd035205140098129000a2b441bc819f01b229d20a2c013025205140028127000a273c67b8b130206139442d4145802604a40028019033e2bfc53a8c210b1622ac4298127000a271458540d98b160362094c005164a04f40098129033e001453a881315a104a60098129003204f40098859000a0e7c57f8b0b0c561e8a09fc1e7248904f60028b2682530014093c281151d047e0028a7515a240e4593411d800a2c9207bc013000a0dcc060ca7516462b442c5830d027d02660028b2513722c4a04ac00514ea2c8c2918ad080eb48d4589406d8b12236200cc0190356007e0028aa6803309fc0d4800503562b8a009c00515c5001e38f8dce800b030404c8007062e004c1c4801f000a01d410b88f6800b001c009801f01ee026410f800500da0edc04a83170032292c3898698818303dc060811c80eb026407b80070026007c10f800500da0edc04a8074823b03dc04c80070026007c10f800500da0edc04a831711de00642cd8a5d1496269438989ad14a103de04c80070026007c10f800500da0edc04a83170afe23bc562927711ed026604c80f701830dc400383170026007c10f883f10e61f7c04fc4a7030902660038013003e23bc5744095871225b465b8147063a237404a907080db001c009801f11de0532023c76502f2044a003c0c1008e001c036811c808f030404f8099062e011c56092fb157e256c1d582e48183026402380c11561027e08e811f013e01b4003409f808e027c08e811f0132160c02388891561047e04c801f000e087c08f83af0382011c172411f813204742c185a110e23de418b88f7000e011c557809f023e049c0dd801f000e011c2cd8285172211147d581470f421d0460e412780324e8208fc5830b4221c47bc8047003e047c56086d726f24dcc183814a823f21cc3ef815e823b011c00c8a488133011c5614075937a2b2a023c099008e007c0038317000a087c03a883f10e23de408e811f075e01b49688126823f0c5c03a883f10e23de408e88f710e6047c8ed86d71589047e18b81d5023b01d418b883f10e23de47bf8007000a04740368c2b1962049a08ec317107e21f43dc812880eb01d418b857f003216844388f79028901d618b857f00322d742d0887110fa3dfc3dc8cb10b9e3f6a036c01f07860e0c4cd883e808f047400f83b3013201b40038317043e0e0c0d28047107e21cc7de8b2d038229e2023c01f000e069418b857f0706087c19181410766006408f813d06f2071c3b885a10cb621c47ef82491ef248140238b3b09ae1a043c387c10e0a2cd40628074827b006452e411f803e001c19186fb062e15fc10f8141076600645b683790ee216845b588731f0612c43b98fa90cb61b0c7ef840b018a01d4013874703e6436c10a411d823a02640cc8317107e21cc00f81d30656047c573839f027a1a6208fc59b23b6047a0e9c1d3073e25bc0f08b2883a70d4c5734199862e047400c801f149a0b0c1cf8699065604f690787050d81047604c80f7062e20fc439859b165a476c3b88b2b0656047a04cc11d013204f400f83af000e0c5c10f883f038221c47bc88f7034a299a09ec06d023a02640038391062e160c2b980190b4221c44398f790fbe23dc5258ac5273e0e7c36b86990ce2040c18387050dce4b34821850f0eae19a412084e90c81026600f83b3023a01b400383170722087c09e883f10e221cc7bc87df13b602bc04c92fb1fbe06940e08363055a277c0fa85f50d0221a453b4099800e0c5c41f88730fbe4e7c08183910ae60264373904306561b94334850f0bd213a43ab863d13bd0266003801f062e20fc25d887110a63de42c1809912de0e6204cc31715ca1c2404c413d80da0c5c08e819925f6069400c8a5b027a290a0ccc317000e04743b5806d0032007c52682c3053a0e7c34c832b241e052e382868102950476036811d062e20fc43e87b902524bec16381a514f504a61138ae8823b007c07b806d000e0c5c1c8821f107e21cc3ef89db015e04741918fdf06c61a4433482ad05da07d42fa8dc50c3e3734180411d800e0c5c41f887110a612ec18b857f000e007c58289c5162103de00c8a5e80db007c036811d01ee160c2d0887110e621f47bc87df0f7204a41bb831713b647c447b80af04aa001c0e391db0cb600847ef8c188253006403680f70b0616844398f8310e23de408e82fb11ee0c5a08ec06d01ee160c2d088730fbe04748f8801f000e074c0cc812883a7007c003821f0b06168443983b3070607047de81a5174904a600c806d01ee160c2d088730fbe04748f88f83186a476c7d383ed0656166c08fc79f1dd5047607b806d003e001c0cc80190b061684438801f023a2d7c1919205034a2cda08ec019003e167c5b18323240a06941ee40f780da00644a7406d823a03dc08f831700da046409483bf159904a608c8019149501b600f8129077e20fc43888731ef21f7c47b89db183202bc0368006825320fc438801f000e087c28b80191ef204a41d792d1034a0f4a08fc11f062d) (q (ReplayFast.packedGroup 6 0x22fc4618731065e23bc3ef88470f661fc40cc8175232e0dec098813303060614081810b01621ebc95880e90c6e13244cc84fb00b503c63b5875d01ee0e0c1c0817502f2075c143830b0d9622c445b8827102a0d1a020c10d023605340d2801306e2000c02080f7027a0aec0f787050e1206b40ab8c9101e2043208dc327021b05340d2801306e2000c15e40f1828e04f415d8179029a069400983710006010407b810d12de0a740f7400381e20694001815501e205340098371027a05dc08d82bb12e605120bbc389033e007c0bb811d039a32243088a1882ef05dc1db8389043e33a419b87650dd235246a286f3043e0e240e687bb128232220cfc27f002502f61b88ee717aa1b0c32d87d318b2040c8ee80bc8007067c00980f102aa0cac04a88c703ce2544001419f834a03c20aac17501e20694140801281e303c40cf818b02aa06c40c5813d075603c40cf814d003e0ebc1158181023905563f7814481e3062c0a681bd027a06c4078801f01ba047430a827c81e306c409e818b029a0ebc0788a07066204740ba837f10ce08744558155037503c60d8833d027a062c0a680f1064a047414f92010cc205d2078c1b1027a06ec0a6817906ee0ebc19e818b01e21bec94f8175028a0e1c342837d023903c60bc8377075e1e4c0aa811d115648040eb817481bb03c406e427d84fa05d216ec34b04e90b1e3ee8f7f2096051215ec041002604f400281ef057716340a242ad81560da2137c22524fa02b41378fc11f8611da113c7612241088e9a48223044e3802155c6a51ddd0a9e2988bfa853f0e2c5ea429d835a1c149594291809a25fa142c6172231013636e804d251109ee1fc9347113509860e682490a9244342b1425b87ca280c08e410d8026066412d814d021a05e212dc041027a21fc0a642558cda251a126c043219909063d483fb008605aa110c31b130906061bf8221030102de13f80b681bb1a1c9288db522ba037445e41818b221d7c32f837f105e060211ac69b046a3bc43538eee846b1a6c11a86a11dd908d634e869a844f1094705422388621ec2110c5912639085e32f8a0b10c9084618e8bb4841b48941fd883305e907d61ec815d0e4907ce272886280ff1e4403f41ef873e37220f5c32b115e1b942e5871d05b20b420f4c56d11f5078e389815e82030404433418182de197c0c041e189aa052a083c31b020d075e08e886703520532064d00910d902660b885912495025613f801e808303dc0098041061a06ea020c0990516075c02080c90129075e009828b060e053446b81b1076a18346ec81ef003e09ec0ba8389039a31646ba91170d8617740818d350239075645e88c318ce1f7c7c187f123b20b720c0c37f10ca1b146c888ab00663dfc0dc81910302064a0e9c2bb21361a943568f62839f163c0c841c7a12e1f9c45b88648383111c02183fe800b001436a41bd800a242a0ddc00515a1067e0028afe83330014589418b800a29d20c3c005185905e60028abc82eb0014547414d800a29620a2c005161503de0028b2281d3001457840a18756164411e88bd0fd6267c0c887050e01001e19383b303ce028496e8175069a0bf4850800701d2053c83440078142136c96e8187029a05e451983fd02ea0d340f383b30c3e19249788747118e1d0c19480070006468c1c78383043e3e840d681b1277e01ac57d8145156a03dc528418781424b740ba834d03ce0c9c4e64179a5ba02840e7824b03ce43ac2fb80910421028602480a1069a231c97989d681434b7446381e7043e028449c92d321124afc23681cf21d617dc1084175843e4bbc7d7415f8b0e1e3c45f88c110c21ed414a851e82b33d6c8348f60829b17dc875414b8ada1e442d941278ece1da4176411f839a0e247d08221222d046e0028ae315a20c2455e410980de1062024c04900820a3450f409d86e61d7445190ed05f20ae4415882d0cba197c3ef909702120a7c38a809d01761f1c13f87a4822324b40c840f78d9e24ea061c39d06e2228c14b80c31055039e1f58ce30eea142a06cc0d9041901de0d5807681b31b0c4378c4b1e9d033648b80cd1e5e10b478140cd88624dc203bc049000a01da04ac00515c602545474099800a2af4571830f1645025613d8aa680ef049c009407581e60262024c1a9000a067c03b804903562c9c53a92df00e90126024807701b6067c0d58859000a2b8c5938aff16162eac3d140778092067c079404980ee012400c81ad012a0bcc03a40778092025400c81ad00ee1c7c03a4077809200640d68077029e01d203bc019035a36f4024838f24da11a403b818b0e3201d6002819f035600640d68abd15c62c945938a7515a20db46b680751aa63b9a060c005154e2c9c53a85b5161501d60028abd00ea2c9204cc0f509ba030203bc11b02221142024c19f035600640d6809501ce0f1c0de853b24da01244a680cd043e026488f9007117201dc48840998af61b94208807b00de22bc06c88b90132233206cc57b115e3f0c3ed874d0e960852066c4df01ea0334060c005154e2bfc53a83451615012600c81ad012a039c1e3926d0a7615ec37281bd0356103445780c10e96026407a8859009213744ce40c181ce0f1c29d840d1b7a15ec37287db02b213c41ae89e9147a167204cc6d90eea32cc176409583560014009819f157a2c8c53a836d061e) (ReplayFast.packedGroup 6 0x62c0ca8ab115862afc00d8a64832b175c1858ae483172b14569830f155d0616287816b0eea1b6c0988185031a067c5728ae7158a4794574415b80060534304804f212200b462380a9018e0554200807b004e13ac932856682ab18c403d84950902124423580030316009a063c02d0c12013c0ff900703f602a40aa863103ca06640ad8003212205340d2816b032a463c063845f0d1d065631881e502d609ac03d85df0a0606520d2c02d0c12013c0ff9007015205541358003033201ec7418529142606560ca826e833f0e741708ad514961c6c569415b805a18240278c470c6207940fd9007033207fc05481e702aa09ac1338c8b056205ac135807b0006056c741826f1425056e0d3807b019e065400e852902b506660d58002832b311c848814d092621142b3418d80062b0456180a1149106165348a771486299453c83cb0e35055621c81d28153401c21c81ff030a09b40e98631222a05548c78491030a0994134802d009e311c0fd86090c6207940ba818d0aaa02a40ca81db048614520cac28d056249520c6c491090200b42b384ed0cd62f74158816a83173fe40a68880830b05548c781fb005a013c62386310c123fcc0c28187031612040c6903d01e6165c64885671036076a0c6c6312229062e304900702aa463c0c28187087218c488a8ff30c6201ec8d2876d1b12127429c845f13c1061e2b58002830b3fcc318807b204505d6294852f088105560aa850302f200b402781150153311c03d80270152000c0a6856682ab07ec31881e502d600b40278c470c6205e403d819502ea05520bcc569000505de12182f082ab143c8c9815482eb139c88a4155a01a14020a6c63100f624320a3cadd15d218bc5344145856617b209fc1f914ed04f65189272819b033422a80748267133c03a411d823a0aac3e6411d8d5a1a8c76e411b8ada000a089c02d2032461c23d8fc48223101403a409588a6088c03a4049a6d201d2009c3e100e9000e0028013012a000c140804902e9043e00c81ac816b15c41bf87df1f0619340c28bd50aba24da03ac0ff00ea02d2086cc690905042e2c984e7078a2f6c49a40b5816a061a07fc1af000903a627390e881830a04415882d1efe030203ac07515ed03062c7839d0222332204cc31b0fc901d604c810b149e03fc07480750fba20ac455828111462bd45428307189e425c89780af054a030203acfcf031a0e7c7bf8f79241601d496f82e3056d03a67e78591073e03a4086882b1efe3de46648191133e493c06d81310e0a1a049388ac70da62bcc42b8f8e821b3f3c074828111462a141c888570ce64b7c10f8249039a302a04cc099149e042e0d580e88133026457a828102162b1c54280071f9d042e1cf828115d62a1432f8d91057202bc183830901830f94559409981d2030404c80ff94d6069c074409995e602645638fcf25be03fa04ccaf301d21b4c04c40ff8b220e7c1d9890503ce042c07f882b1efe3de49548191133e0d74182410b861e0a045df40ff98924b3c1b78bbe81ef16441d58f7f1ef2465c3c593a302621c144c681ac81e30ecc01a8d49022503060d58a4f0f221cbc3b58f8f13d603043ee8f79233e2bb2060cf6d0f922bd4559819b15e502ee657922d199502d60d78ad8816315349de409b8b2608ea04cc1ab149d01d61408bd680e3339424285012511016e1fe87cb07f501065628adf15ce29344f98ab0803f20cc30284a10a02117c1fe4009876604fa002c1a9000706f40a6800301ee01040c58071037602c414c800906fe04f4002805a801302c4038809900120104001814d023a21ac0cc818b03760e8c07b813d000a16443c58c67117a22fc46187df108e1ecc3f89197026604dc00f837b02ea11144778074803f04c4197816f037a06140c180330136040c1e888ed0f8e1234958801f01d218dc07f873d01760b4c1eb40b1829a000c020809900e205e41bb81790376062c07b813d000a03041d7921480e303c428b8099001201040c5800301ee05340de813d016a05e403880b1023903c604c80090082062c00180f7035a04f40858179105204741c3818b027a4a64078410b827a26fc078d039037502d604c8009137d02c61c392988013002404cc0410361002602080090376026400f818b24c604f204cc041031604f40da8144801301040c5800301ee05341678009016a04741c3813d000a1644640868718ce22f445f8db506721f7c40c809902f202c41bd87e102e902c60988c81117e1ecc45e87df067205bc0c18185020602bc95880b101d205d431b83d705a61cf204cc3a306ee0a1c185825d013102d60a68003001203dc0b7875d06fe02d40bc86cb1f4e22ac45888b5074220543db8219043649246278175038602bc88240b58082062c00482c7029a002462780af04fa02c6196825a80b707549104009829a000c020818b00b6047400f80f7067200243628d350cc21b2c0ba820f02f1002602d811d06fe1d7400f83a301ee05bc078800902f20a1c18586cb1f4e22ac45888b50e2a20543db82a9189e070c0578233143205d2004c339023a007c1d180f7053223bc0ba88670cc222ac4588d911efe1ecc05880b5001206442c781448013040c0de8131026604dc958800901d21f5431b810f0d921ce202dc01f075e0b3c07b81bd027a001481c9303133e319c0d68179117a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe01780be831300f434b40599c221a2c02ac1a91e4d00de841900d093d005e00b85f700aa080476040178bf217dc02a8f5304ce17842fb820b00aa00dc1388e0d0062005c1f4883d0f8a46ba00bc6450bee016402a916f1cea099c32285f90bee17f4105805900aa4e9c0ef82711c1a00c42fd8189002e3a7a0c4d29b0ff9005e27a80310b82402c00b85170b8617848d881cb05321b1c36680851eaa021c2938db3079e38b410c8188810b186c0f1405583be190c13280550416384202ac5fd1d4e09c402a808484e3077c02c915f0c8609947284085805e2f0c042426783be17ec2fb864304ca3c3c32185fb0bfa082c0ef805904ca457c6fe8e8d005e02143fe87c3235e38fa132c3c90b621e820f2c5b10005016600185fb03be1a2c32282650352080410585fd0bee190c0f28eb51d1e4f343fa869500b2422c790426584163804100820b04ce09946fa42678fea082c2fe85f704ce4f347064267841637ba132c0670d2a313486282530416345c70741df8bfa043410585fb04ca3a6c10085f70c8a190c2e281df1c0500de01b800283bf08e475c8f31010a1fd434a80591e66468c72181df0ec60b3c30d8fbb1e6d08e677d8e0303523c4a115d03d23d9034e572827f155100de2338201041604342fe85f70c8a136c74d80d3045a28cc01b87f50d2a099c11c8d17110e0e3c1158939034e420a133c5c1201606ac49c4239847237fc6f991431c1108e60d4827d00b23aca069c5fd08ce136c00985fb0bee17e42e080d30472303c4a1834b069e3f0413884788473119c15a40d384ce4e9c80586dd01a608e454542679e2e06a470341e584ce3832086c64503aa04cc57c8645021a12fc2fd85f70936075405780030356294c3558d90821b19140ea85f9021a000c2218b0e821b000c32281d5026600d425f864315ba0434581856d0f0a050e1408a86821b17ec2fb85f90b8228bc2f38e6b093615942308b0f161a3eac0a189a1270e043455b900b160e1b340f24287922a141c2e0828584ba0054805419b9b3a066c6d6427d8352070c78c426f8b620332136c791250d09ae80391ed226237b47da4269855a159a133c1a91e3d099674d9399007a37e212ec5c307ea119212dcf5103363ce2122cf0d1e72070c70842418a9a053c2a58537200e000c2b4854d029e152c29c811b0b5a15ac18e824104b603341e0816b020606bc0d382450516428462c932b26ba2eec3ee85771eda0b5212dc003029e07a2122c56f0005090e30783e4847702542d88e111e4e06f47a8423386e2062a115c34b21e908963858f368447393c71a851d1c8108767218e410362392a10cc0a50431086e27287f2843311fc23241a38346000a0fdc5931f89078e03182df21c9063e07b882a80a30144013413b8b1e139409d81111302063a0a3c11103c5039e0df8254811f04cc0ca8f2e80970fac3b280e70096142c22f808f089902260018593035a07ec001859514d202245738ae915ba48cc45e8219028e2b7c2a585550c99022610c8003028e2b7c0448593035a2b74574859514d21e4434286ed0e0e2b1210cc0030b2606b45748ae50e12165453483ab02e22b742be8685241222fc430821b15be139428f833b043107e608881d503f1086e0018add15d21a142c981ad15ca1c2404485570a9615540ac82190b4e1e6c07381d48433164c10c408984362b6c0a38adf00062b745748685098a08747ad8fc1044648a4044928684472b9c87585f2843b169c3c88f3315ce3f048758c228437000c56e8adb15d2164c0d68ae50e121a14262821982b2169c79990691e6d051e001859514d22ba456e895f0006165453482190c162ba45fd81470262164c0d68add0d0a1bb4562832b0b5216ac00c8a4d09ca1d7c0b8857d0fbe202c8f8820f094a2ac41cd892b1ff23c6a10cc00315ba2ba42ca8a690fe2230c9194147800616540a3420f875612bc256851d054d07ee00c8a4c83f30eac384868502bd07ce021805a83d3153423491c3036507967918f35033e3c220edc56908b502a62c980a923fd075e20e840880eb10bc03a41d5899201d20e1c42d00e907062158074837b10a403a41bb884e01d20d8c42500e906a62118074834b108403a419f883e01d20cdc43100e9065631b807483170c348bc4185873e07ca08fc333023d01de1dd807681af159406b417780be0a120adc5fb038105560f480028287046c9be411d8336000a08bc37f068104162c48822818f19cc08240ad824e1aea054c5690b26263427392890c5a1434805800b003d01f625e8543097101ee85e84e7112d01e67f489070ef901c62738079217a050c025404f89aa000a016c4970acd00763188609009e07fc623802d200e10e403e81d300f602a40019091029a00747f980a7080201c432882ed1ff211940df872101561b8c936817703b501c60388566814f42447fc80a705da117c440802704520a6c02240a7837e1c8435b926d08c2029a03ec01d01e901c62738ff8803b031c6c6802d009e311c05480c702aa18c403d8003029a007412280d5022e01c47fc401d80060534304804f212200b480384390b6602a406381550802079c0fd863103ca01ec0ff81dd02b6089405686511ff20bb400e807d2109007611280ad0ca215748e8804f003a0a4c3048003212210040cc818502ba263451e8705023a) (ReplayFast.packedGroup 6 0x2ce36e9289009a164c01a810a80b301ac02481bf05e6053c001805902d202cc4ab853b0e46136c7af81a90b5d0166035814f03460c9c0d5823b00b20746126935e8357401c513900a834701ac0cc804905e6053c00581ab02ce1bac0e881a304761fe4803893283a34d7c02c900700c20c020d5c14f064e05aa0d4c2551d25068e708868b00ea3d420cdcfc103a504fe03082d90c9101ae179814f00d614ec09f8061012904fe0a7806b0a761c1402482f302d2000c0d381ab016605940d78061027e07540cd8a6f15ba2c4411b8a5283370754730413fa13a3cd476b8e59054a2afa072c27308f101ae0a7806b02d2255a035c14f200e01ac80380e52521042e3d483fd04ba141a072c2f300c3005c7e44049829e012401a80030b2616c4030898d23fe1c8c8e1900b001645cc00fc0cd003e023e0cd8c5e80c3053c030853b200e01ae193830080c301240728777000616c4391917300c2470c80580cd00160832030c0490006039439191730eee1dd42d881ab034e0bcc0a781b3012a15740b280d700c24d5c8c5868f00d603544eb821d25ba04fc04780ec81d710dc56f406b80d603b2072c049000606bc179879a81af010c106404980060bcc0a7859301ca01242b483c5217a47fc3908723200e402c005807902d6049447f80d72062473c10940d79fd2095426d407989ce164c0a790bd0ad20c7411781670216076a024c32701ca0bcc0a7816b035606bc73480790092033480385ad06021c84391900b0dd60afc160907112560d5c1ac835b207a035c0758fef0b860864127847880f301e40d183db0a75068e2fc86230c9101e62c98079200e404418086eb1fd60f0203cc5f90a7614dc39083c10a9a01e2072c1a3029e05a44ab853b0e461c840d781e9035209542228fe9069a03920d4c14f0b2607a426d85b28347053c0b4895727820bcc33f814f063a255c29d8721048222a42c985b305e6136c0d182551fd5068e0a7853b063a05949e081af051634a41c480e5925e11e2059c31d02ca2474164834b03fa25f2030c31d051601844548593029e084448e9117226607f4838830121420d5c390883505da03d44ab8e670cb101862c9831d029e04948ff8957042101761bf8cab1166225442788ab10a63de432f875d02de116491984c50d0a163410b8fb700ba37444a9921910221abc25a80b3034a146403080e51082075a0c0c6631529050e1d5818081db03b407f8ada81db06245368b05033229440a18ab501da2c0c08e8b010da62b24482879481db06245368b050b220664528837101da2b246b68bd503461a7c8b341a383462c040a18ab5031229b4582819914a203b4564833704622a1c1b88d6d23121f7405e40ed83462c04582819914a206245368143156a0c7c0d48d8106ce03b454f41a9833229440c48a6d160a068c5808143156a0c7c54381d9266d068e582819914a206245368143156a1b4c564890501324cda0a1c003028606ac528414381fe2b6c0a181a315f6004458241a38006050c0c48a6d01fe2b6c2f5882b01ee2c120a1c0ff160a06240d18b0305322b6c03b8a511602000c3c88a6d0286222c11b8afb0e0a07d40d692ab183e0cac5644143831229b456d827f153e0c2456492df0285068e58280ff15b6050c56d818914da0eac1bc8171000608b40d58a5104fe02749638a9f06120e12061c00301860c1c0d381a314f62b0c8ed87eb03a2079c05d825f0359068e14080991529030e1b983bd05f2030c41686cf15860c641c4819c8187000c58c816f06e60ef4416823d035a067411681a714f6162c04e80c280cf000c0d180030356297c59681df15ae06a403341df873a0dcc001802912d220b411e8b188353000c0d58a5f11aa02645614067965a000c39781ab14be05dc0d38a7b11aa2b0c0338ad7029e0c7453d88d515860a2c4878f7f125e0742033c8d5073a0c344b480671621068e0d38a7a831f12743b6849b24da117c20b81b282ef000c54880ff150606ac522818f02ee2a2a0c7ca91021a06b407f8a83152a063c3988a7f259e20ac7bc85c6831f04340d68003152606ac0d38a4514c2028454a4177952a000c0d38a6100221b4c53f8a8104fe241453e4117831e4b3a086c10d01fe2a0a086ca95021a0624530410d952248e446187f1117a1f7c0bb8a93079a0e7c3848589021a234c00181ab148a064408b8c6682ef043453f8a9102ee2a0454a875f0b1248e445e818914c205c42dd8a8b09ca0614853880b095e2a220c4c1a7000505de5488a95247223143dc817711e229120bbc177034629820bbca91000621540d58a44821b2a444b78a94817f2b2c0718a9880cf163c06140559e1a0154708402d84d200b200bc10d017e17ec3228017200e080c11c40178bfa043405f8e9b002e17ec2fb85f90c8a17040d48edb1dfe3d0475e803d22d21fd434a8067059a39147e0817680cf005c08680bf0bee06a476d85f91e8217f474d85fb1dfe00f48b487f50d2a3af478b8067189a43140c4417782ee3cca0d4c10d017e1a7c7e08f328313094c68b8f3e817f079405f86450c86422c34f8f5a817f17dc2fc8f530bee005c77186450bee02fc10184df0b620624765825304b2345c7b241898c8a17dc2fd85fd017e080c2e091211d963c3c7948ea90312313205fc0030c8a02fc80385fb0b62016205fc01713cd)) (q (ReplayFast.packedGroup 6 0x35c339818901fe01bc89091c302a2094c841822708f1025604d81a90eca019c0008095019a023c91281750499026e0d4876500ce025c8c18095019a026c12a840f07de32340ba41a980ce03fc0f1818703ae01043cd415180ce078c2ae848121f60c4431180cc827f01e457240d9830e05ec7d6409f83c6019c0c381d7008203fc3ba879a80cf01040f18067013e036410c406781da196c07f802900ce04fc31a80e915ba11640f18ae90d0a17bc44986ae827f03fc03380e90082000484e8ae481d303b42628adc803b007410a40d98eea19ec17480e880cf0104000865b0332078c07680670236075c3ba80d914b6297c52984c52132095a06cc067008203fc014828102ee03645958b0d233e034c462813f25be1ee41aa8abe81b3019c02080ff01da0a040bb866906e2078c08d81d70eea00a40008199027e03640a8826d0b9a4ac427681031eda1f743ef8bbb105a17ac5614151826205740a7821103e2163c3178297061a2b5a06cd09d01b213143828b111cc208da09fc66f0e6200040f1811b03ae1dd46a284010cd21dec0208c59039a0a3c16482ed02ca0574225826e80cf010407f80ed005200040cc81e30f3619ec09f82190162019c04f8bbb0fba20ac45592cf18422b040a88a5c81d3078c074418b83c6470c188413d8366058404a40dd83c6039c030823e805300a40c48a7a813f236c1f1811b03ad00a607f818914d201040c48199005229dc5218a7914de0dc42c6919f0502062c13f88c102ee299c53187b50ce627140764029873e01040c480ff0cb606640f1876b0f36075c2a8818725fe19ec45b87b906e629dc521827f00521c6c5318a67036e2992020c1e3029600040c480ff0332010453c8a5d165a2b9c1b8898b05022a4c10f92df15aa03743ee882b0b9e027c56040dd9ef248cc58740418cb601046c886c517aa22ac45b8f7f1ef21ee40958a6911d62ba406e805082573de413f8281015629ec063d19f14dd02ae7bc8f7f015e0dfc0b7875d073a06e40288a9501860f9456b85cf1585014601987528083196c5218a4d14be09fc1408373148e291496f8a4b1ada4bfa00dc4e704b100060b181e30036061c0eb800100821d441364041800200d400d8169019a0254047848103f64894005900b000205a406680350036023c300809503c611042768289092a18c40d4400183c6006c0c381d702c605a407f800101360cfc3cd400182d2058c09e81e30036061c0eb8167060e03fc0cc8751040e0c9c199848f0cb600042fb812722da4384207805104aa19ac03c804080a3061c0f184ed0256159c230848500a1026e04a80cd0eca078c09e83ef081e09546468a2c80370cfc0b1816702d2062407f8199013602ac0f1811b03ae1dec3ba821104de04f43008401231e1d9432d8001018e19e43278653261e03b40bb847904ea0b9c16581f10cc6290c52d8a5f149a006c52540c78cb600043008401001a078c08d81d713be13b4063413d9462460a055c16902c6026c0f1811b03ae1dec0b38775042209bc3b2818901fe196c0cc80cd027a17dc1938333040e080400082710ace194424284650cf202ac12342718cb6000480481e30236075c3bd8775042209bc3b284ed09de17344ef86530a7a0e5c1dc827301b603b40f881770f46198c52f426f823609ec066826d81ce0184189409b82d2078c421809b01ce023c066934701d305e4074409b9086058c0b4809b019a0254300840f024e19d4328826d04de05e410e83f3198240f2137c67b0712180433a8653218109b60b4809b019a180433a865321d619ec0b38189236a0844200930f04da0b74860426d82d2026c0668167236a08448c78095000a4d0204dc84302c603fc2fb8675064e174c3cd8727013509a606a80a31ee9099e7a58f3303623c82053c0a71df63bdc0d88f02814f029c78981a51e5d029e0cf81c11e39000e053800280d701ac0014117822e000a0c7c18f000509967f5800284bf09b400141f383e6000a12ed3c1000506ce0d9800283b7076c00142599cfa000a0fdc1fb000505360a68002815302a400140f781ee000a129cfed0005093e37e80028487486c001424192c2000a058c0b10005016e02d8002847b0a44001409b8136000a03fc07f000508ee914800283eb07d4001423190ae000a0f0c1e10005052e0a5800281430284001422f8d16000a116c943000508764c6800284330f140014217913e000a109c6dd000508469448002841b4ecc00141e98ff2000a0f3d21d0005078e2c9800283bf165400141d98f22000a0ebc5b3000506fe2d68002835f16ac00141ab8b52000a0d4c1a90d4a1ab47a541a99c5206a475d8f3d1c6e38120d4c6a31e65069e001856b0c3e03220d1c5c107fd032e0658ae882e729842548a64827f03b45868a5b165201745954133826603b2085c9f50005039e00b86488167196c12140a789de06ca03cc28102ed001600a814f00f200140d38593016606bc3cd938f0e3e103420780f513e214e49588647012e157c2b0826f049a101c30280f3014d02ce191832b0f35001603c80050f3d01e607a81451eb501ae1c8921b1fd2277c35a8a3680b31dbc20d8a4c809b430c0734015800600542d8806a80930c9c00b813e802b0164001806b00920bcc0a7898d2782013436e8723200e01e48058173002a02cc23d803503f5) (q (ReplayFast.packedGroup 6 0x38bc015801f035a02347b080610e864f4c7af802f1d4e07fc76491ad178100be0178e10803f09b429d825d0e920742005c01f0016404c793401f9e4e4e9c73c801f00f61cbc8af8e511c22015c28b81e300621d3c3a18eeb1ec214e485e82db09de401c764803b0116186c14c8803113a207c72e831500ee04ba018c517003e384402b8f5f010a3d849e980311d9207fc0178ea680633844786803122be31e472840859ebe007c39786b3200e0214764407b91764d7c23d917d006a457c8bb93a703c601ec0fd93d318de32f469e816d1935026e80893a7001608649af408d8a3a39e2038c1e30481003e35b86050ace140400740699b6a29a201ec0690246078c01e40238046290a034c1e300360fdc01ec03d00e1014e25f8a9b10ba2b72020cf2700823c32022ca6f14ce29a453d82331485003607f800c8087010c26280ec8087010c07f80e9031206645888a5314de01140ec80ed04fe0a0405b8aa1161a2a241868e61008e2b2a022c4bf008603fc074811b013606b413f903901fe03a41408aa115964b7c544404381da06642628b0f14a62c440a1818914dd002607f803f0012000c0d6818903aa2c445378add207209fc5658aa125be00b631f8adc8013058400181ad044a002431086271e5e1a8c1334009835a08940b280090086014c01640438086056c04f83fe805b00b40d682250e5a05940cc81690012062402183f5124e05041768069008a19f43d6812901e9011603480cf045201143d580f4801300b40d682250086489424a86012012014c39682ed001205043299137011a009a004c189001203ca029c4e90d6a093a016c04300a61efc45d83fd04be17040168109013f3f044ec82668137078c0eb4095830e18a4064409183ee29da043c1e51ead016e04380950c5a47b4048900b0016016a04ac18708f608aa048c2870f51023e1b8916680eb0dc414b406f9e7238440dd8f2680cf07ec452405f9ea23c340e08f3880b338447a880751e19013608d8fe8807f000c72b401780be05940b0800301fe062401f8017040602c41068069034e0134310808d00b21f3c89d404d830e075c0ef80690cb6080c05780ff033205a4180818703ae078c0d681df04e6019c23c82310eaa1b0c026401780be000c00b4067844a07540698a6f07aa2b2a00bc05f035a062410181a700d209cc10180170416246c0b08301044a088c0ea82af028a29bc3768aca80bf08e402f8dfb033e380202fc2390376070c77b40598f5a039201ec1e3142614ac06c403b80be208201bc0df15b9000e0b08165012e004c233806700b20794001853b00de00dc104874327a63d7c11785f11d4e397c01e81cb0ffa20ec01d8e5c80df09b401bc22f00823c9a001c08d0122025c03380590006004c0f28165003605a40c480ff220e470c3ac8037088a1cd409f4037a016172c2e091c3220e1d6499880370cee1eb4079880900dd00de0c380370f5a240c23c4067812e0234048816100ce470c805821d0345019e0468091012e019c00981e3110a044c0e281e5030e05840b4816504ba056c419877d0eb60b24037c5af1ebd019e04b809102c20004033825d02b6066c1ff4067812e00d40468885012205840b2900b0152068a02cc0010026025c0b081e30bce062c29b400382c2000a026c05913162b9a001c4ef0316000a020c1a51ea1004e009809709b5004e0b280970122016c076813302ca006c0098efa805b078c0bc84e7043203fc0b28311001a21ec24340138332025c0098a5508ce00b406a8a8b017238a2016c097002a2b340cc80010082092c01692be808308140e68ab91dae0c2407f8ade805b028c0cc8a55000209a41248ab907060e4456f8303162d00a617b8a42803f188c073401d85062cb2006c4e702f2078c014800d02ca057409190bd04ba18b400e803501ba023c00f903d019a0a1411e401d801a057412e81e3217a18b4091812502ca059c014821902f200040cc840f0bbe05ec00e80cd080e0fc4093903d0f36118c116868f072203b40bb82351cc21314331909d14b500760bd862d02f245ec10985b70eca065c238400d8052139c1088259001a0fcc00e917b042e0974310814f254d00762738259001a0fcc108860503c604f4206840f024e007420b8cc10a02118c0138153254d007610884e704b21814006813d081a049c21e83f3005205e410c81e30002066410e8163142605ec2808463014a11c417686e30d72007486381d2803b078c7c3802d072a0074125400d89ce0964108802903c600d406e81f303b604f4047800d00160a8c280402989ce078c014916d0422096401a80dd07ee01c409e862d2242007a014c21909ce05e40f1816502ba049408a90bd005242c41f5804b0b6e0332014c15d04ba078c85e862d02ca139c000803501ba023c06681fb07ea117c1768fc303a500060f1804100ce027c00084e721624ee4108803501ba11040b2808e8003078c033818703ae00a4020800101fe06640d487650ce6199c037809502ee029c04d813114621734958804d091e13b420780d911be01e407740a785ae05da04ac06f00ce06a43398029008203fc0cc801504da04c404a817701362c445658add0da6294a04dc62f05022ba204acb0d0c5e2caa037c1e300ce061c0eb81a90ef6026c04a80d7014e026c0f18067030e075c0d4877b012a) (ReplayFast.packedGroup 6 0x444007919f11821ed425a854508ae22fc430803f01b60eec0c48039030e043c52181f900ce296c0af8521149601c619f870502620ecc13582ff127a361403d402d801e00d40c481ad14de2c1c0378071274623dc565802d0032294a016cb0d001e0eec01681b704622adc9658b0e80e329bc0d688bd11861f7c3f8810f14a647c41408cb1156e2a240788aca80df09fc5504037806e3c4a01fc111233e1a1446087b500f900de0f28070801f062407f8ae9007e06b401b8ae50e1216243af8a69007205c49d188bd117e230c43087f1195e2b740078adf09ca1954037880a801f003c04180970215003e04480ff007e06b45748083006e2b9453490a701b64e8c45f886115ba003c1d9803911861fc46578131009e1c242c484031fea195456f83eb012a242413c408381fe00dc574803f035a2b940c48a6903f22b7201bc02101fe2ba401b8241011a2b72038c0091bda3c9a01bc18901fe07645738ae914d2199401f81ad01fe2ba44758db522ba493c09c88bd1f06043c5268037010500fe04480ff15d206245348add0d0a06d40348a9b034203fc04d80710f36026404480ff031229a4574809b15ba06d454d92df150624145588375246622f43ef91f1007e2b7a034c13102ae01a204dc015011102660cc8a4c8127241400b408981fe2ba401080ff158a0e944758add0b1a1a14044809303c206240cc8ae714d229343c6862f22ba040445e8137006e1a0a049c08901fe2b1456e86850b1a0e94475818914d202340ec878d0c5e457457388bd026e00dc0cc8a4d02021a0a046c18914d2022e00481310c5d02260c480ff15ba163456283a50d0a1e3446187f1117a1f7c534843f0c16465c0d681310332021c526879b011203bc1c681e5000208b403980af27223384541408983ca0032043c071001102160ea8111052a1492002c9670462098c0cc8189000a06b4040858905661e3445e88c50f72262c387827f05aa277404c8a968103297c0618b2c80f700841b084f280a349440284077866a02f2020c2810081016e02d8432807f00fc0384073830e063a037c58d041d019e1d2814680cb16240c2406383b24aaa030c04f0259017e2c588ce80b7046c1f34059823622ba02bc11b144101560ec877e808b076494e404182e2027201fc04f029100ee1c48260807300e41d5839d15d100e6534839f14f5008607f8089007200840f1810f035a077c2ac8a7714f60a04022896f14c229940db870e807300840f1810f03be290c01081df011229bc53d919f117a1f7c01c8a79023a299414091f114c208ec53840398042077c53d808914de00c68cf88bd1f0644bc3618bd50cb6219c1cf92c702e5008601c80310ebe00840bf817103c6043c0d6854b0112051492788bd11861fc45fd86ed05aa36d414080bf06e204c409c834904fe11e455081af01be07ac341801c807300c40108145249e230c3f888bd0fbe02240f1810f035a2fec37682d503ee0a0405f837112de043413f8a97023e3ba411040318042024c044402180420e740444021811200e40f18021035a00ec0188b2b007e2b5c6588c1f089e1fac0208ac2807f078c0d68559036e030c5618b2d0476079c58c86c3127500c601880ed00760084588803903c606b42be855910aa2b5c0db8ac3114217aa018c03b004200e41b881e3035a15f42ac803f00aa2cac42a8ad7036e2b0c2f5830f105a01d43ef803080ab078c0d6854b0aaa4b343818b2d1586030c60f8ad6807f078c0878021035a156c2ac8b19007e209456b85231962113c59587eb00830c1c08e87df1f0602f4596403f96322b0c4a7883104622caa01dc021033900e60f1810f14be00860f1810f035a022481c8281004200ae52292df1495008601081af03563ce43528f5a8043022401c882b0076319c06d857d0756267c46187f1032200ac0f181ad00420c1c05d8e94805704c40f181ad035e06ac0158f47029a1ab435582731ea241247aa403b811200e44158021060e078c0d6903907561c1401d87f11186482c92786c1159500ee0f181ad0e0a0eac2be8ccb0322036c09881af035600ac79c814d0d5a1aac1398f5120923d5a01cc1e3035a40e41d5857d1efe3de466581912416493c4cf80db02622b2c3408705035e3ed47fa802a806304c401881af001100c602788d0805f0cfc3ad401f80e6297a00bc2d51485003e0718a9a801711644ba400980160024007803f0081003e00591070012003c0058003035a00ac03087431ebe082400b8e79045e4f2c00f402b9ec20234793401782ca002a007c00900be002c88380091e7204cc0c380171196075a004c00b1cf2003c0048003035a395c79c8f270a3a06c47b080611ea1003e00581bf000606ac0b48165006a39e426d847b0916395c01581e903fa13d46e08f271cba3bac7178ec9001e03e401988791ebe200415282508057002c00184db1cae11ec0df81ad035605a40b28e790056056c27a80351b82007c0078f5e805700d46e08f271ea23a9c72e8eeb001e04441508f5f0eb60b2439b8c12803f3a9c01c8e5c8017002c03782450136096c708400b806a39e400580591b8238447a881bd1e4e007c7b084db08f612242459007010e38bc76480631002201480b87c3039202047538e5100ce07a200fce11037a3c9c6e0803500b5002e005840300aa45f473c80651c22)))) (q (q (ReplayFast.packedGroup 6 0x1cbc00080ed050205dc13f870f155a1b4c05b8a99061e047c54b40159ef23dfc3af81b900a1003e0cc841a801b0a047ec8176801300040cc80d5015e03b400a8017001a00241b890ed21c60c343f388b71956003c00c8189008e1c3a00cc18914cd00260cc8008802f00040cc80d5002a0e2400b801905160c748869089118e106a00cc0170002066406a801500270664525830d0002297c00f85912072267c0f781ad117e0d0c40c932503ba004c4074017873a00041dd819901aa00549698939015e03b41b890ed21c609fc183830d0fc61f9c42788b71956005c01d865b13da2b2a00bc0010332035418383890516443406880a5002e001c55540178042000417483070712046c3b285bb008e159c07584e3039a0b1200ac0af002a0e7400b837121da438c13f830d061e1f745578a971ef20bac5614017802a00040cc80d5002e292c52f827f25be291a00bc199002a29243f48a5e802b02bc0cc800d002243b40044011861e0624532400d87760032007c18914f100360c4803880130624521400390563de4063400183120004007819900060024537800d00222c3408b8019156d00365378a5304fe2a841408b0f151202840d6903925be2b2a004c1990006000400783bb007200340048015012e018200ac1990006000400783bb00720034004919f118a1ee414080150c5e022c0f2801d148a005c52e92df12ca008c52581ad061228540c6401d801e06640018001077600e40068009002a467c46287b90502230c3f888bd114602d4549801d25be2b546588309035a28545604015948600c453c40098042003c8cf88c10f6a22fc430858d0d0a00041dd879b0482002401a8131007a022c0d68a770e120212006c021001e00440068241050200943398176801b003c008919f118a1ee446088950d0a07540068a77032a1abc32d919109310036008800d001e004400a8abf00330a044c1802c802b07e40d68731002a29243698aae801b003c08b919f118a1ee446187f10b1a024414081930b9e05dc06d88c715a5000e0cc8b11001e0eec52f8003158629ec2c78039000200140088b2b061e01d40988009001e2cac2f5882b102e000400c802503aa07945958195001a06b43868ad700923cba012c021030e013c1f585e70096045412c4019801e19cc0ce40098042090400440118042061c03f825f0dce01140ec814b06a2199c017833f08fa018c31080ac800b297c59688d500822cac184808115ad000e53d800f00062cb414080191529000e007800113060672000c005004a062400081990022003c001863f004f17948cf86850502274c45e8a8b148a0c1c3ef802680230664001800f00662c1c55b8a53259600445878231161900ce007919f117a23147c187b9006629545249235259e29741188a5a8067467c46287b9117a1f7c2c6868506e2023c13f8307004e29c45518ab925be173c5664027a3e2060c53281031a4618ba000c199000a00940c48033001e45140138a6f148600dc342858d0002023c13f830714c64524514803a804f06240078005004a00cc01f827f00be2a844048021004a00140c4800f06e209fc550803307120004032899f249e1c145158acb0da635b48318027023a2eec58787dd00ed009e10f80010dbe45143b680c51452009a032c8bd0fbe278c871405f801e0dc4001919f0d0a18bc4e988bd02620c1c3ef85bf02d500fe8a28a53002e3df4317821f01b604c404381e500021b7c51487ac806f003c13f880914c500ce0078281005b2984544817711a63df43178199233e047407080df148a22f43418a928053299496f8aae804b0624007819d14f6003c1dd8039163200140cc8a5f00521d9411884451f5619cc1c88b2b00062c4413f8aad004a073c09881e500e602bc4d58307061a0c3c0b58ad702422b0a014c19914be29ec0078b2d129e2c4400cc389123e09fc0608aad12ca087c0e6830701660922002c1ad003200a40c4800f000a29bc5388a43233e0a0445e8a6104fe1f7c53190e323e202bc7ec8a64800b00a40028189035a003c81c802d160e2b3414081b515164b7c551402d801e0eec01c81ad08ce00cc01b806f005a005a01bd039001e119c01b802d120a2b2a01bc093149500ce010800f077600cc52982c31492467c0f088bd0c3a2972019c021001e119c0168ab700da4b2c58681e1161d00b61b881710ebe467c7be88bd01be0d24019402980420014027800f0776062401c81ad14f62c64588810f14be09fc55680251962073c56b8131020e2b0c4a7883102962caa012c7eb0fbe438c8f88281015e2b0c7ec8a94800b003c0c4800516322c4453d805f035a00a401280db0222075410d8ad704d600da012c1ad0222139453d83bb007204ec56b8ccb0fd61fb43ef88610a3e14843828131021e009423a402981e6051407a82af1c99001600783bb031200e40d6802d03aa00fc0388005003200a2002c5890d0a0754088800f233e23043da84b508ba151c45e803f0ebe119c1b88349006629c4033806514ce001453b4071805a06b42c4868503aa0444007919f11821ed425a845d0a8e151422b88bf10c200fc06d88bd0ebe0eec0c48039030e119c03d8371069200cc538806700ca057c2908a6700e229da019c371233e22f43ef80e1050218bc8718183026a00cc07e407b835a1624016868503aa) (ReplayFast.packedGroup 5 0x1ac02d9158801b2b7401080050b2205c407f875f0006000407684590d0a48cc03488bd1182002640587b509c603ec005400781fe000c0038adf000a0004076819903122934534803902862b9c08e8ab123e21f747bc920b15b9001e07f800500060004076819903122934534814315ce01fc0fa823b069a0d2c0d68577019607b43ee4005800603fc5744003800e002458c80050332001c0048a550006047455c818914e20eec00080ed016e09dc13f830902fa2a8a004c0050332000c0c4807f03ea08ec1a681ad0012003408c827f050229845408a7d065636e2006c0050332000c11d800d1621002600280030476047400080ed149229fc3318ab6800706240018b2b000203b453b819914b60a0405b827f02ee2aa40048abf06124b7c569400980060a040bb8007162a26e40024007804200140018001000e2c340ec814b023a136c55b863f00b201540f381990b9618ec3618a5305a22564565400783320004076845903120014001800f14ee296c5958007001205c42c7875f233e0e4445e80650fbe2134405865b1eda13dc479400f80420624000804309ea00140ec814b023a136c007804d048617fc361801100b219a431d82d10026297c4808ac2802700140ec804d00b218ec32d800101da11648cf86850b1a22f4460884d0f6a23cc25a83df0806229a008c00d012e009a006c001001a03b2007c021000a00040a584db023a03b41c88097004e00360c08a5e801300040768a770fde2aa2003c00101da296c3318176800b06240cc800514be0014521800101da297461088ab1ef249445238925050235b401540058002000c1dd80ed000a29e453b865f184222ac45b87b9007236440e382b9060e04aa002c39d000203b40b78925000a20ac41687df1f06060c8718c21002a2cb2002c0010502228c0028a931316001c56a830915823f6405787d11659001645183070002000c076865f184236440e388ab015e0014184812b1ee20f9455f4005800203b432f8d91184222ac0e3827f11460c1c1408003015600047b88ad3000e2aa2001c1890e5e01e40cc8003148600140078009140a003496f8a490fd2292a006c1990006290c00781b70025000e00283bb00720dc400b800d00060ef2006c017001e0024397800d0021005e002800f00121cbc00080ed0da602dc140830f02ee3f6401440058e5e0eec0cc8a5f050205dc004803914f600141c8800f043e3ebc123865b039a2b0c2f5830f105620b442987df109a3db48f88103163200040768a5f14f62c442c788f3138a0f7c56b801b089e06b2002c00101da297c5968005038e23e45618103060e2482007c00f0012)) (q (ReplayFast.packedGroup 3 0x6245268a6902de18bc28d880c8013008407f80050ebe000c00080ed033206245268a6902de164456e84590d0a48cc31788bd118204c4004400781fe0014001800101da001c572800d15be003c0cc8a4d031229a40a180f715ce1f74425886b0aee2ac402b939f0cb6040c00d83df11e62b72007c005035a000c07f800715ca1c2456e868502b1003600180ff000e2b94002800101da06640c48a4d007205bc00681ad0d120412006c00301fe06245348007033213d4007800d01dd003e01080ff0006001400080ed033229340c48a6902862b9c08d81d7071a055413286e10bfe2b7402986630c5e3df4541813101b6) (q (ReplayFast.packedGroup 1 0x2934002800101da017456e4009800a03fc0018add0d0a00240d68ae510d2001400481ad0b121a1400080ed11821ed400588c308b203fc3af80030332) (ReplayFast.packedGroup 0 0x380ff0006000457381d90011000607f80030332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34431 : (runProg 6 (evenMask 217) (s34431,get4 s34431 0) p34431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h44 h46 h56 h64 h72 h76 h80 h84 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),Z4584,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u113 Z2554 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3767,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R (R Z4801 u8 8) u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z1956,Z6062,Z1956,Z1956⟩,⟨Z2787,(R Z7500 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z455,(R (R Z4022 u8 8) u72 72),Z455,Z455⟩,⟨Z1410,(R (R Z4873 u8 8) u72 72),Z1410,Z1410⟩,⟨Z2170,(R (R Z6374 u44 44) u108 108),Z2170,Z2170⟩,⟨Z2997,(R Z7747 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4348,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1527 93),Z5223,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),Z6570,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),(R Z4644 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5669,Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R Z6958 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨Z1976,Z6106,Z1976,Z1976⟩,⟨(R u56 Z2846 56),(R (R Z7548 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4046 u8 8) u72 72) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 Z1444 84),(R (R (R Z4893 u8 8) u72 72) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2211 u44 44),Z6416,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3041,(R (R Z7778 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z806 80),Z4384,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1564 29),(R Z5267 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6606,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1128,(R Z4732 u127 127),Z1128,Z1128⟩,⟨Z1854,(R Z5787 u127 127),Z1854,Z1854⟩,⟨Z2668,(R (R Z7138 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨Z281,Z3884,Z281,Z281⟩,⟨Z1353,(R (R Z4836 u8 8) u72 72),Z1353,Z1353⟩,⟨Z2031,Z6170,Z2031,Z2031⟩,⟨Z2942,(R (R Z7613 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z541 76),Z4184,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1468 29),Z5093,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6494,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3079,Z7809,Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4434,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1639,Z5434,Z1639,Z1639⟩,⟨(R u113 Z2506 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1164,(R (R Z4769 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u109 Z1906 109),(R (R Z6004 u44 44) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2749 56),Z7307,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z318,(R (R Z4000 u8 8) u72 72),Z318,Z318⟩,⟨Z1381,(R (R Z4853 u8 8) u72 72),Z1381,Z1381⟩,⟨(R (R Z2082 u72 72) u120 120),Z6258,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2979,(R (R Z7712 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4242,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1495 93),Z5145,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6536,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),Z4494,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1723,(R Z5493 u127 127),Z1723,Z1723⟩,⟨Z2522,(R Z6700 u64 64),Z2522,Z2522⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1031 84),Z4596,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1789,(R Z5586 u127 127),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6859,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3793,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1278,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1278,Z1278⟩,⟨Z1962,(R (R Z6076 u44 44) u108 108),Z1962,Z1962⟩,⟨(R u56 Z2797 56),(R Z7521 u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z476,(R (R Z4028 u8 8) u72 72),Z476,Z476⟩,⟨Z1414,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1414,Z1414⟩,⟨Z2182,Z6384,Z2182,Z2182⟩,⟨Z3005,(R (R Z7751 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z715,Z4358,Z715,Z715⟩,⟨(R u93 Z1531 93),Z5229,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z6578,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R u93 Z1088 93),Z4666,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,(R Z5697 u127 127),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R (R Z4823 u8 8) u72 72),Z1329,Z1329⟩,⟨Z1984,Z6130,Z1984,Z1984⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7560 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,⟨(R u84 Z1448 84),(R (R Z4901 u8 8) u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,⟨(R Z3048 u127 127),(R Z7790 u64 64),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4392 u103 103),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1568 29),(R Z5302 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),Z6620,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1143 u88 88),(R (R Z4755 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1863,Z5935,Z1863,Z1863⟩,⟨(R Z2675 u120 120),(R Z7151 u64 64),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z291,(R (R Z3979 u8 8) u72 72),Z291,Z291⟩,⟨Z1357,(R (R Z4840 u8 8) u72 72),Z1357,Z1357⟩,⟨(R u56 Z2036 56),Z6198,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2958,(R (R (R Z7617 u44 44) u64 64) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z545 76),Z4196,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1483 29),Z5103,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6502,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3087,(R (R Z7818 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z906 u20 20),Z4446,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u80 Z1651 80),(R Z5446 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2510 113),Z6658,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1191,(R (R Z4773 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1931,Z6014,Z1931,Z1931⟩,⟨Z2769,(R (R Z7313 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z340,(R (R Z4004 u8 8) u72 72),Z340,Z340⟩,⟨Z1390,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z6270,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2985,(R (R Z7716 u44 44) u108 108),Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4314,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5164 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u84 Z968 84),Z4508,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1737,Z5521,Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z6747 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3555,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4612,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1811,Z5614,Z1811,Z1811⟩,⟨(R u49 Z2579 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3823,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1292 93),(R (R Z4810 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨(R (R Z2835 u120 120) u127 127),Z7533,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4032 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2186 u108 108),(R Z6397 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3017,(R Z7767 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R Z747 u16 16),(R Z4365 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z5236,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),Z6586,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1099 24),Z4688,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1837,(R Z5730 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7030 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z255,Z3876,Z255,Z255⟩,⟨Z1341,(R (R Z4827 u8 8) u72 72),Z1341,Z1341⟩,⟨Z1993,Z6146,Z1993,Z1993⟩,⟨Z2893,(R Z7596 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1452,Z5059,Z1452,Z1452⟩,⟨Z2234,Z6434,Z2234,Z2234⟩,⟨Z3054,(R (R Z7798 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4410,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1582 93),Z5419,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2481 80),(R (R Z6634 u44 44) u108 108),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3331⟩⟩,⟨⟨⟨Z87,Z3677,Z87,Z87⟩,⟨(R Z1147 u88 88),(R (R Z4759 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1868 u108 108),Z5974,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2713 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3984 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1362,(R (R Z4844 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u56 Z2044 56),Z6210,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2968,(R Z7631 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z550,Z4208,Z550,Z550⟩,⟨(R u93 Z1487 93),(R Z5114 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6512,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3096,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u84 Z922 84),Z4458,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5461,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6674,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R (R Z4777 u8 8) u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1943,Z6030,Z1943,Z1943⟩,⟨Z2779,(R Z7369 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4008 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,(R (R Z4863 u8 8) u72 72),Z1400,Z1400⟩,⟨(R u109 Z2128 109),Z6286,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2989,Z7723,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4321,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z5210,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6554,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u84 Z972 84),Z4556,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1752,Z5525,Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6809,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R Z4628 u103 103),Z1042,Z1042⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R Z6931 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨Z1307,(R (R Z4814 u8 8) u72 72),Z1307,Z1307⟩,⟨Z1972,Z6096,Z1972,Z1972⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7538 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z495,(R (R Z4041 u8 8) u72 72),Z495,Z495⟩,⟨Z1440,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1440,Z1440⟩,⟨Z2203,Z6408,Z2203,Z2203⟩,⟨Z3029,Z7772,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z759 80),Z4374,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1554 29),Z5255,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6596,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1108 24),Z4724,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1845,(R Z5752 u127 127),Z1845,Z1845⟩,⟨(R Z2652 u20 20),(R (R Z7088 u44 44) u108 108),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨Z1348,(R (R Z4831 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2000,Z6156,Z2000,Z2000⟩,⟨(R u113 Z2928 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,(R Z4160 u103 103),Z530,Z530⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5067,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R Z2238 u108 108),Z6444,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R (R Z7802 u44 44) u64 64) u108 108),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4420 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1604 u127 127),(R Z5423 u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2494 49),(R (R Z6642 u44 44) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),(R (R Z4763 u8 8) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z1873 45),Z5994,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R (R Z7265 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z3992 u8 8) u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,(R (R Z4849 u8 8) u72 72),Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),Z6244,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2973,Z7706,Z2973,Z2973⟩⟩,⟨⟨Z558,(R Z4224 u103 103),Z558,Z558⟩,⟨(R u93 Z1491 93),Z5131,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6526,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3103 u108 108),(R (R Z7828 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z927,Z4476,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5474,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6690,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3762,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,(R (R Z4782 u8 8) u72 72),Z1200,Z1200⟩,⟨(R Z1950 u46 46),Z6046,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2783 u120 120),(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4014 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1406,Z1406⟩,⟨Z2146,Z6358,Z2146,Z2146⟩,⟨Z2993,(R Z7740 u64 64),Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4336,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),Z5216,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6562,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3198⟩,⟨⟨Z988,Z4568,Z988,Z988⟩,⟨Z1759,(R Z5531 u127 127),Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6840,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1025 84),(R Z4588 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1765,(R Z5541 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3769,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R Z4802 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z1957,Z6066,Z1957,Z1957⟩,⟨(R u56 Z2789 56),Z7513,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z459,(R (R Z4024 u8 8) u72 72),Z459,Z459⟩,⟨Z1411,(R (R Z4874 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2171,(R (R Z6376 u44 44) u108 108),Z2171,Z2171⟩,⟨Z2998,(R (R Z7748 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4350,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1528 93),Z5226,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z6572,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R (R Z4648 u103 103) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,(R Z5671 u127 127),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6970 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3860,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R (R Z4819 u8 8) u72 72),Z1322,Z1322⟩,⟨Z1978,Z6114,Z1978,Z1978⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7549 u44 44) u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4047 u8 8) u72 72) u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),(R (R Z4895 u8 8) u72 72),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2212 u44 44),Z6418,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3045,(R (R Z7779 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z807 80),Z4386,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1565 29),(R Z5269 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6612,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R (R Z4751 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1856,(R (R Z5827 u103 103) u127 127),Z1856,Z1856⟩,⟨(R u84 Z2669 84),(R (R Z7145 u44 44) u108 108),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z282,Z3885,Z282,Z282⟩,⟨Z1354,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1354,Z1354⟩,⟨Z2032,Z6178,Z2032,Z2032⟩,⟨Z2946,(R (R Z7614 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z542 76),(R Z4186 u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1469 29),(R Z5094 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),Z6496,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,(R Z7811 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z883,Z4436,Z883,Z883⟩,⟨(R u80 Z1642 80),Z5441,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2507 113),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3722,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,(R (R Z4770 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z6006,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2750 56),Z7309,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z320,(R (R Z4001 u8 8) u72 72),Z320,Z320⟩,⟨Z1382,(R (R Z4854 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2083,Z6262,Z2083,Z2083⟩,⟨Z2982,(R (R Z7713 u44 44) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4244,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1496 93),Z5146,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6538,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7833,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z959 u20 20),Z4502,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1734,(R Z5498 u127 127),Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z6708 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1035 84),Z4602,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1791,Z5588,Z1791,Z1791⟩,⟨Z2575,(R (R Z6863 u44 44) u108 108),Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3794,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1281 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨Z2804,(R (R Z7524 u44 44) u108 108),Z2804,Z2804⟩⟩,⟨⟨Z477,(R (R Z4029 u8 8) u72 72),Z477,Z477⟩,⟨Z1417,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1417,Z1417⟩,⟨(R Z2183 u108 108),Z6386,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3006,(R (R Z7752 u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨Z722,Z4360,Z722,Z722⟩,⟨(R u93 Z1532 93),Z5232,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6580,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1091,(R Z4670 u127 127),Z1091,Z1091⟩,⟨Z1830,(R Z5707 u127 127),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z7011,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R Z4824 u8 8) u72 72),Z1330,Z1330⟩,⟨Z1987,Z6134,Z1987,Z1987⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7565 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨(R u76 Z1449 76),(R (R (R Z4902 u8 8) u72 72) u127 127),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨Z2231,Z6428,Z2231,Z2231⟩,⟨(R Z3050 u127 127),(R Z7793 u64 64),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4394,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1569 29),(R Z5306 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2471 80),Z6624,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),(R (R Z4756 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1865 u108 108),Z5939,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z7152 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,(R (R Z3980 u8 8) u72 72),Z292,Z292⟩,⟨Z1358,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1358,Z1358⟩,⟨(R u56 Z2038 56),Z6202,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2959,(R Z7626 u64 64),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z546 76),Z4198,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1484 93),Z5104,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6504,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3089,(R (R Z7819 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R Z907 u20 20),Z4448,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1654 u88 88),(R Z5453 u127 127),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),Z6660,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1192,(R (R Z4774 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1936,Z6016,Z1936,Z1936⟩,⟨Z2770,Z7314,Z2770,Z2770⟩⟩,⟨⟨Z343,(R (R Z4005 u8 8) u72 72),Z343,Z343⟩,⟨Z1393,(R (R Z4859 u8 8) u72 72),Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z6272,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2986,(R (R (R Z7717 u44 44) u64 64) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4316,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1500,(R Z5191 u127 127),Z1500,Z1500⟩,⟨(R u109 Z2357 109),Z6546,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3158⟩,⟨⟨(R u84 Z969 84),(R Z4510 u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1749,Z5522,Z1749,Z1749⟩,⟨(R u49 Z2527 49),Z6766,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1039 84),Z4616,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1812 u103 103),(R Z5629 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2586 49),(R Z6877 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3826,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1293 93),(R (R Z4811 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1968,Z6088,Z1968,Z1968⟩,⟨(R (R Z2836 u103 103) u120 120),Z7535,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4037 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z4884 u8 8) u72 72),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2187,(R Z6398 u64 64),Z2187,Z2187⟩,⟨Z3018,(R (R Z7769 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z748 u16 16),(R Z4366 u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),Z5244,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6588,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1101,(R Z4692 u127 127),Z1101,Z1101⟩,⟨(R Z1839 u44 44),Z5735,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2626,(R Z7035 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z256,Z3877,Z256,Z256⟩,⟨Z1342,(R (R Z4828 u8 8) u72 72),Z1342,Z1342⟩,⟨Z1996,Z6150,Z1996,Z1996⟩,⟨(R u49 Z2895 49),Z7597,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z524,Z4142,Z524,Z524⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5061,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨Z3056,(R (R Z7799 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4412,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3333⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z1148,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1148,Z1148⟩,⟨(R Z1869 u108 108),Z5980,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2714 113),(R Z7169 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z3989 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1363,(R (R Z4846 u8 8) u72 72),Z1363,Z1363⟩,⟨(R u56 Z2047 56),Z6218,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2969,(R (R Z7690 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨Z554,Z4216,Z554,Z554⟩,⟨(R u93 Z1488 93),(R Z5126 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6518,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u108 108),(R (R Z7824 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u84 Z923 84),Z4462,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5463 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6676,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R (R Z4778 u8 8) u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1945 u46 46),Z6034,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2780,(R (R Z7370 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4010 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1401,(R (R Z4865 u8 8) u72 72),Z1401,Z1401⟩,⟨Z2133,Z6288,Z2133,Z2133⟩,⟨Z2990,(R Z7731 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4322,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1504 29),Z5211,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6556,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z979,(R Z4560 u103 103),Z979,Z979⟩,⟨Z1753,Z5526,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6810,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R Z4632 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),Z5661,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6950,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,(R (R Z4815 u8 8) u72 72),Z1310,Z1310⟩,⟨Z1973,(R Z6098 u64 64),Z1973,Z1973⟩,⟨(R u56 Z2841 56),(R (R Z7539 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4042 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 Z1441 84),(R (R Z4889 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2204,Z6410,Z2204,Z2204⟩,⟨Z3033,(R Z7775 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z768,Z4381,Z768,Z768⟩,⟨(R u29 Z1555 29),Z5256,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z6600 u64 64),Z2435,Z2435⟩,(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1111 24),(R Z4726 u127 127),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1847,(R Z5762 u103 103),Z1847,Z1847⟩,⟨Z2662,Z7091,Z2662,Z2662⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1350,(R (R Z4832 u8 8) u72 72),Z1350,Z1350⟩,⟨Z2001,Z6158,Z2001,Z2001⟩,⟨(R u113 Z2933 113),Z7606,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4162,Z531,Z531⟩,⟨(R u84 Z1457 84),Z5070,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2239 u108 108),(R Z6445 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3075 u44 44) u64 64),Z7803,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R u49 Z2496 49),(R (R Z6644 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),(R (R Z4765 u8 8) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z1879 45),Z5996,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R (R Z7273 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z300,(R (R Z3994 u8 8) u72 72),Z300,Z300⟩,⟨Z1370,(R (R Z4850 u8 8) u72 72),Z1370,Z1370⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6252,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2975,Z7707,Z2975,Z2975⟩⟩,⟨⟨Z564,Z4226,Z564,Z564⟩,⟨(R u93 Z1492 93),Z5136,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6528,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3104 u108 108),(R (R (R Z7829 u44 44) u64 64) u108 108),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z934,Z4478,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5478,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6692,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z4783 u8 8) u72 72) u127 127),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1951,Z6048,Z1951,Z1951⟩,⟨(R Z2784 u120 120),Z7490,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4016 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,(R (R Z4869 u8 8) u72 72),Z1407,Z1407⟩,⟨Z2156,Z6362,Z2156,Z2156⟩,⟨Z2994,(R (R Z7741 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4338 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5219,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6564,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3199⟩,⟨⟨(R u84 Z1017 84),Z4572,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1760,Z5532,Z1760,Z1760⟩,⟨(R u113 Z2551 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1029 84),(R Z4592 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,(R Z5563 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2556 113),Z6857,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3773,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1254,(R (R Z4803 u8 8) u72 72),Z1254,Z1254⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨(R u56 Z2795 56),(R (R Z7515 u44 44) u108 108),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z465,(R (R Z4025 u8 8) u72 72),Z465,Z465⟩,⟨Z1412,(R (R (R Z4875 u8 8) u72 72) u127 127),Z1412,Z1412⟩,⟨Z2179,Z6378,Z2179,Z2179⟩,⟨Z2999,(R (R Z7749 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4352,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1529 93),(R Z5227 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R (R Z6574 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z4656,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,(R Z5679 u127 127),Z1824,Z1824⟩,⟨(R u113 Z2605 113),(R (R Z6994 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R (R Z4820 u8 8) u72 72),Z1323,Z1323⟩,⟨Z1981,Z6118,Z1981,Z1981⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7550 u44 44) u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4048 u8 8) u72 72) u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1446,(R (R Z4896 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2215,(R (R Z6422 u44 44) u108 108),Z2215,Z2215⟩,⟨(R Z3046 u127 127),(R (R Z7780 u44 44) u108 108),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4388,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1566 29),Z5296,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6614,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R (R Z4753 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1857,(R Z5852 u127 127),Z1857,Z1857⟩,⟨(R u84 Z2670 84),Z7147,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨Z1355,(R (R Z4838 u8 8) u72 72),Z1355,Z1355⟩,⟨(R u56 Z2033 56),Z6194,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2949,(R (R Z7615 u44 44) u108 108),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z543 76),(R Z4188 u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1473 29),Z5100,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2306 45),Z6498,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R Z7814 u64 64),Z3082,Z3082⟩⟩,⟨⟨(R Z904 u20 20),(R Z4438 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5442 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),Z6654,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3724,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R (R Z4771 u8 8) u72 72),Z1186,Z1186⟩,⟨(R Z1920 u103 103),Z6008,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z7310,Z2754,Z2754⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4002 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1383,(R (R Z4856 u8 8) u72 72),Z1383,Z1383⟩,⟨(R u45 Z2084 45),(R (R Z6266 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2983,(R (R Z7714 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4246,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1497 93),(R Z5147 u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6540,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7845 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4504,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1735,(R Z5507 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z6712 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z4604,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3799,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1286 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1964,Z6082,Z1964,Z1964⟩,⟨Z2807,(R Z7530 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z478,(R (R Z4030 u8 8) u72 72),Z478,Z478⟩,⟨Z1420,(R (R (R Z4880 u8 8) u72 72) u103 103),Z1420,Z1420⟩,⟨(R Z2184 u108 108),Z6390,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3009,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z724,Z4362,Z724,Z724⟩,⟨(R u93 Z1533 93),Z5233,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z6582,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1095,Z4682,Z1095,Z1095⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u113 Z2615 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1332,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1332,Z1332⟩,⟨Z1989,Z6138,Z1989,Z1989⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z7581 u44 44) u108 108),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z505,Z4134,Z505,Z505⟩,⟨(R u84 Z1450 84),(R (R (R Z4903 u8 8) u72 72) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2232,Z6430,Z2232,Z2232⟩,⟨(R Z3051 u127 127),(R Z7795 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u80 Z819 80),Z4400,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1580 93),(R Z5312 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2476 80),(R (R Z6630 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u88 88),(R (R Z4757 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1866 u108 108),Z5954,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2705,(R (R Z7154 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨Z293,(R (R Z3982 u8 8) u72 72),Z293,Z293⟩,⟨Z1359,(R (R Z4842 u8 8) u72 72),Z1359,Z1359⟩,⟨Z2041,(R (R Z6206 u44 44) u108 108),Z2041,Z2041⟩,⟨Z2962,(R Z7629 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u76 Z547 76),Z4202,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1485 93),(R Z5107 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z6506 u44 44) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3091,(R (R Z7820 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u84 Z920 84),Z4450,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1659,(R Z5456 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2512 113),Z6662,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R Z4775 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1937,Z6024,Z1937,Z1937⟩,⟨Z2777,Z7318,Z2777,Z2777⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4006 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1395,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z6278,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2987,Z7718,Z2987,Z2987⟩⟩,⟨⟨Z618,Z4318,Z618,Z618⟩,⟨(R u29 Z1501 29),(R Z5192 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2358 109),Z6550,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u84 Z970 84),(R Z4512 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1750,Z5523,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6770,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4618 u127 127),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1813 u103 103),(R Z5652 u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6880 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3829,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1299 93),(R (R (R Z4812 u8 8) u72 72) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7536,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4038 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z4886 u8 8) u72 72),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2188 u108 108),(R Z6400 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3023,Z7770,Z3023,Z3023⟩⟩,⟨⟨(R u80 Z755 80),Z4370,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1552,Z5247,Z1552,Z1552⟩,⟨(R u109 Z2412 109),Z6590,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z4706 u127 127),Z1105,Z1105⟩,⟨(R Z1843 u44 44),Z5736,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2628,(R (R Z7061 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z264,Z3878,Z264,Z264⟩,⟨Z1343,(R (R Z4829 u8 8) u72 72),Z1343,Z1343⟩,⟨Z1998,Z6152,Z1998,Z1998⟩,⟨(R u113 Z2921 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,Z4144,Z525,Z525⟩,⟨(R u84 Z1454 84),Z5064,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2236 u108 108),Z6438,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3061,(R (R Z7800 u44 44) u108 108),Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4414,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1591 93),Z5421,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R (R Z6638 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1149 24),(R (R Z4761 u8 8) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1870 u108 108),Z5990,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2719 113),Z7206,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z3990 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1365,(R (R Z4847 u8 8) u72 72),Z1365,Z1365⟩,⟨Z2067,Z6222,Z2067,Z2067⟩,⟨Z2970,(R (R Z7698 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨Z555,Z4218,Z555,Z555⟩,⟨(R u93 Z1489 93),Z5127,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6520,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3101 u108 108),(R (R Z7825 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u84 Z924 84),Z4464,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6680,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),(R (R Z4779 u8 8) u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1946 u46 46),Z6035,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2781 u120 120),(R (R Z7378 u44 44) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4012 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,(R (R Z4866 u8 8) u72 72),Z1403,Z1403⟩,⟨Z2136,(R Z6290 u64 64),Z2136,Z2136⟩,⟨Z2991,Z7733,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4332,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5214 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),Z6558,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3195⟩,⟨⟨Z980,Z4564,Z980,Z980⟩,⟨Z1755,Z5529,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z6811 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3582,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R Z4638 u103 103),Z1065,Z1065⟩,⟨Z1818,(R Z5664 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6951,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3852,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1316,(R (R Z4816 u8 8) u72 72),Z1316,Z1316⟩,⟨Z1974,(R Z6100 u64 64),Z1974,Z1974⟩,⟨(R u56 Z2843 56),(R (R Z7546 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4044 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1442 76),(R (R Z4891 u8 8) u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨Z3034,(R (R Z7776 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨Z776,Z4382,Z776,Z776⟩,⟨(R u29 Z1556 29),(R Z5257 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6602 u44 44) u108 108),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z4728 u127 127),Z1114,Z1114⟩,⟨Z1848,(R (R Z5767 u103 103) u127 127),Z1848,Z1848⟩,⟨(R u84 Z2663 84),(R Z7106 u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z271 u8 8),Z3882,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1351,(R (R Z4833 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2002,(R Z6166 u64 64),Z2002,Z2002⟩,⟨(R u113 Z2934 113),Z7607,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4168,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u76 Z1458 76),Z5071,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R Z2240 u108 108),(R Z6446 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3077 u44 44) u64 64),Z7804,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4430,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5432,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),(R (R Z6646 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,(R (R Z4766 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u45 Z1886 45),Z5998,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u56 Z2736 56),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z314,(R (R Z3996 u8 8) u72 72),Z314,Z314⟩,⟨Z1376,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1376,Z1376⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6254,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2976,Z7708,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4232,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5137 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6532 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7830 u44 44) u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z936,Z4486,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5479,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),Z6694,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3451⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4799 u8 8) u72 72),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1953,Z6050,Z1953,Z1953⟩,⟨Z2785,Z7492,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,(R (R Z4870 u8 8) u72 72),Z1408,Z1408⟩,⟨(R (R Z2157 u44 44) u46 46),Z6366,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2995,Z7742,Z2995,Z2995⟩⟩,⟨⟨Z671,(R Z4340 u103 103),Z671,Z671⟩,⟨(R u29 Z1509 29),Z5220,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2382,(R Z6566 u64 64),Z2382,Z2382⟩,Z3205⟩,⟨⟨(R u84 Z1018 84),Z4578,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨(R u113 Z2552 113),(R Z6847 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3506,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1030 84),Z4594,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1788,(R Z5585 u127 127),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z6858,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3774,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,(R (R Z6074 u44 44) u108 108),Z1961,Z1961⟩,⟨(R u56 Z2796 56),Z7520,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z466,(R (R Z4026 u8 8) u72 72),Z466,Z466⟩,⟨Z1413,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1413,Z1413⟩,⟨Z2180,Z6382,Z2180,Z2180⟩,⟨Z3000,(R (R Z7750 u44 44) u108 108),Z3000,Z3000⟩⟩,⟨⟨(R u80 Z708 80),Z4357,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z5228,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2393 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z4662,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5691,Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7008 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z4821 u8 8) u72 72),Z1327,Z1327⟩,⟨Z1983,Z6126,Z1983,Z1983⟩,⟨(R u56 Z2852 56),(R (R (R Z7551 u44 44) u64 64) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R (R Z4897 u8 8) u72 72) u127 127),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨Z2229,(R (R Z6424 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3047 u127 127),(R (R (R Z7781 u44 44) u64 64) u108 108),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4390 u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),Z5301,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6616,Z2469,Z2469⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3654,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1142 u88 88),(R (R Z4754 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1860,Z5899,Z1860,Z1860⟩,⟨(R u84 Z2674 84),Z7148,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z290,(R (R Z3978 u8 8) u72 72),Z290,Z290⟩,⟨Z1356,(R (R Z4839 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2035,Z6196,Z2035,Z2035⟩,⟨Z2956,(R (R Z7616 u44 44) u108 108),Z2956,Z2956⟩⟩,⟨⟨(R u76 Z544 76),Z4194,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1477 29),(R Z5101 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2310 45),Z6500,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3083,(R Z7817 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R Z905 u20 20),Z4442,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u80 Z1648 80),Z5443,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2509 113),Z6656,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,(R (R Z4772 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1924,Z6010,Z1924,Z1924⟩,⟨Z2768,Z7311,Z2768,Z2768⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4003 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1388,(R (R Z4857 u8 8) u72 72),Z1388,Z1388⟩,⟨(R u109 Z2110 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2984,(R (R Z7715 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4250 u127 127),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1498 93),Z5148,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7849,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4506,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z6730 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4610,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1800,Z5608,Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R (R Z6865 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3803,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1287 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7532 u44 44) u108 108),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4031 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1426,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1426,Z1426⟩,⟨(R Z2185 u108 108),Z6391,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,(R Z7762 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z745 u16 16),Z4364,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5234 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),Z6584,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1096 24),Z4684,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1834,(R Z5716 u127 127),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1337,(R (R Z4826 u8 8) u72 72),Z1337,Z1337⟩,⟨Z1990,(R (R Z6142 u44 44) u108 108),Z1990,Z1990⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7590 u44 44) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,⟨(R u76 Z1451 76),Z5058,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2233,Z6432,Z2233,Z2233⟩,⟨Z3052,(R (R Z7797 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4402,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1581 93),Z5418,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),(R (R Z6632 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R Z4758 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1867,Z5958,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3983 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1360,(R (R Z4843 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u56 Z2042 56),(R (R Z6208 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2965,Z7630,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z548 76),Z4206,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1486 93),Z5108,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R (R Z6508 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3093,(R (R Z7821 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z921 84),Z4452,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5458,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6666,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1940,(R Z6026 u64 64),Z1940,Z1940⟩,⟨Z2778,Z7323,Z2778,Z2778⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4007 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1396,(R (R Z4861 u8 8) u72 72),Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z6280,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2988,Z7719,Z2988,Z2988⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4320,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z5208,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6552,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u84 Z971 84),Z4553,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1751,(R Z5524 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4620 u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1814 u103 103),(R Z5655 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z6903,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3830,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1304,(R (R Z4813 u8 8) u72 72),Z1304,Z1304⟩,⟨Z1971,Z6092,Z1971,Z1971⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7537,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4040 u8 8) u72 72),Z491,Z491⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z4887 u8 8) u72 72),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨Z3028,Z7771,Z3028,Z3028⟩⟩,⟨⟨(R u80 Z758 80),Z4373,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6594,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1107 24),Z4722,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1844 u44 44),Z5740,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u56 Z2645 56),Z7082,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z265,Z3879,Z265,Z265⟩,⟨Z1347,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1347,Z1347⟩,⟨Z1999,Z6154,Z1999,Z1999⟩,⟨(R u113 Z2927 113),(R Z7604 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4152,Z529,Z529⟩,⟨(R u76 Z1455 76),Z5066,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R Z2237 u108 108),Z6442,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3067,(R (R Z7801 u44 44) u108 108),Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4418 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1593 93),Z5422,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2492 49),(R (R Z6640 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3684,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),(R (R Z4762 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z298,(R (R Z3991 u8 8) u72 72),Z298,Z298⟩,⟨Z1368,(R (R (R Z4848 u8 8) u72 72) u127 127),Z1368,Z1368⟩,⟨(R (R Z2077 u103 103) u120 120),Z6242,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2972,(R (R Z7705 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z557,(R Z4222 u103 103),Z557,Z557⟩,⟨(R u93 Z1490 93),(R Z5130 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6525,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3102 u108 108),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z926,(R Z4466 u127 127),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6688 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),(R (R Z4781 u8 8) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1948 u46 46),Z6038,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2782 u120 120),(R (R Z7381 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4013 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,(R (R (R Z4867 u8 8) u72 72) u127 127),Z1404,Z1404⟩,⟨Z2145,Z6350,Z2145,Z2145⟩,⟨Z2992,(R (R Z7734 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4334,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5215,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),Z6560,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3197⟩,⟨⟨Z981,Z4566,Z981,Z981⟩,⟨Z1756,Z5530,Z1756,Z1756⟩,⟨(R u113 Z2549 113),(R Z6817 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3585,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R Z4640 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5666,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1317,(R (R Z4817 u8 8) u72 72),Z1317,Z1317⟩,⟨Z1975,Z6102,Z1975,Z1975⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7547 u44 44) u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4045 u8 8) u72 72) u127 127),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1443,(R (R Z4892 u8 8) u72 72),Z1443,Z1443⟩,⟨(R Z2210 u44 44),Z6414,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3035,(R (R Z7777 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4383,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1557 29),(R Z5260 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6604 u44 44) u108 108),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,(R Z4730 u127 127),Z1127,Z1127⟩,⟨Z1850,Z5776,Z1850,Z1850⟩,⟨(R u84 Z2664 84),(R Z7136 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z273 u8 8),Z3883,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1352,(R (R Z4835 u8 8) u72 72),Z1352,Z1352⟩,⟨Z2030,(R Z6168 u64 64),Z2030,Z2030⟩,⟨(R u113 Z2939 113),(R Z7611 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z539 76),Z4180,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5072 u127 127),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2241,(R Z6448 u64 64),Z2241,Z2241⟩,⟨(R (R Z3078 u44 44) u64 64),Z7808,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4432,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1638 80),Z5433,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2505 49),(R (R Z6648 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R (R (R Z4767 u8 8) u72 72) u127 127),Z1161,Z1161⟩,⟨(R u109 Z1905 109),(R (R Z6002 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2748 56),(R Z7291 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z315,(R (R Z3998 u8 8) u72 72),Z315,Z315⟩,⟨Z1380,(R (R Z4852 u8 8) u72 72),Z1380,Z1380⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6256,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2978,(R Z7711 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z594 76),Z4234,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1494 93),Z5141,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6534,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),Z4492,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1712,(R Z5480 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6696,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3452⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4800 u8 8) u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1954,Z6058,Z1954,Z1954⟩,⟨(R Z2786 u120 120),(R (R Z7494 u44 44) u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1409,(R (R Z4871 u8 8) u72 72),Z1409,Z1409⟩,⟨(R (R Z2159 u44 44) u46 46),Z6368,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2996,Z7743,Z2996,Z2996⟩⟩,⟨⟨(R Z692 u16 16),Z4342,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5221 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2383 45),(R Z6568 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3206⟩,⟨⟨(R u84 Z1019 84),Z4580,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1762,Z5535,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6848,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34431 ok34431)
