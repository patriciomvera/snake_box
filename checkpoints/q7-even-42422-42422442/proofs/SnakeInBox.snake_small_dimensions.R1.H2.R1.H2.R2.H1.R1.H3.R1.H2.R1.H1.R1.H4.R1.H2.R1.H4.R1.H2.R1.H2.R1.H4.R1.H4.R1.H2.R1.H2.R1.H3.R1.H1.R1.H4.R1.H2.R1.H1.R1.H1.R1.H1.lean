import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s32897 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 100067638165556) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610181) (lf 85222218137622) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 140747018469390) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885804043) (lf 123155772080156) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 7896125303430559924288) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810643) (lf 138004279394352) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 972867685371478052) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3557007381) (lf 131951999451166) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 9298122900026426048596) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 1130538760896692312) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 108857020432452) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 139649520484396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 1062934733606715404) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 9002902895471056437256) (lf 7449976939) (lf 7449976939)) (node (lf 3342663) (lf 9076897092324469669996) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 6641602571436743295004) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238057828838834188) (lf 112162266251316) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1098999269854716052) (lf 90170355908644) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 141303419347177) (lf 81369229557780) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10537246859) (lf 9372080982320913285148) (lf 10537246859) (lf 10537246859)) (node (lf 1098981675319459988) (lf 131954281152576) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 138003205521476) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675347516) (lf 9076861023945032040484) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7822230220957683957892) (lf 139648580960286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592303) (lf 698134917183275016) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 140754334613612) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1071975465952673860) (lf 3490077) (lf 3490077))) (node (node (lf 1581213) (lf 8855247898978539700270) (lf 1581213) (lf 1581213)) (node (lf 57730333745161) (lf 85221681004558) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 1153051256106614792) (lf 68726792233005) (lf 68726792233005)) (lf 3473761))) (node (node (node (lf 1543577607) (lf 7084360458003596869660) (lf 1543577607) (lf 1543577607)) (node (lf 34637770711055) (lf 9372026952319524274228) (lf 34637770711055) (lf 34637770711055)) (node (lf 118211661586583) (lf 140754334023716) (lf 118211661586583) (lf 118211661586583)) (node (lf 9224480056519836713138) (lf 8781623037976501747732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 7895990176750040891422) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 138551887888456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353229) (lf 1130522267014070342) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099734106302) (lf 8560262118987189125158) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 819742003734659206) (lf 7896017206044386557996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 972862740790706184) (lf 17114325167) (lf 17114325167)) (node (lf 7986864231) (lf 8781316786604770230280) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 8560262136579375169606) (lf 3309863) (lf 3309863))) (node (node (lf 15369281669) (lf 9371810776238875213870) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 140754333843470) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573)) (lf 3309933))) (node (node (node (lf 11208417415) (lf 7822284264148849655836) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446957) (lf 138550679928886) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288969) (lf 1130534359494672422) (lf 6510288969) (lf 6510288969)) (node (lf 1135041812513849524) (lf 140747555242006) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1155209) (lf 100066161770526) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 1736788) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 138004279394384) (lf 1843297) (lf 1843297)) (node (lf 1157564758318907584) (lf 140750776483888) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1261056275651919880) (lf 105564659515436) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1630279) (lf 698140415009931276) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 74771354484744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 1071986461069115472) (lf 3350935) (lf 3350935))) (node (node (lf 12282290311) (lf 116559910174766) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192777) (lf 1130531059751780372) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541573166) (lf 1153012773601722382) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 6715326497336932417564) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 102762974726248130400632852) (lf 1130531059885998102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 9076861011850404134926) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11476787339) (lf 139648446742556) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 138004682096688) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 7969885242734605287460) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46732801187861) (lf 8855392005370522796062) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 9372081013107238862932) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 1130533264412213352) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 1071965570347876420) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613777399830) (lf 117659287601196) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57730333745223) (lf 1098963530625744908) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 1062924286098538504) (lf 16040943819) (lf 16040943819)) (lf 3162451))) (node (node (node (lf 4630683653) (lf 94568469331996) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 131953475846196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426915254295) (lf 137999715794980) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753663541480) (lf 140747420860436) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 112711552835723) (lf 7084324430306089467934) (lf 112711552835723) (lf 112711552835723)) (node (lf 7986405415) (lf 112163608428616) (lf 7986405415) (lf 7986405415)) (node (lf 8389369941) (lf 138004547862596) (lf 8389369941) (lf 8389369941)) (node (lf 141304224653533) (lf 891803990382641190) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080563207) (lf 7527055302971760164908) (lf 2080563207) (lf 2080563207)) (node (lf 4228309023) (lf 698140414741495816) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 140754334679156) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 140753058463812) (lf 3440927) (lf 3440927))) (node (node (lf 1351717) (lf 7084369475098456277038) (lf 1351717) (lf 1351717)) (node (lf 128107668906121) (lf 891797947900542990) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 738667310071709708) (lf 132507057873101) (lf 132507057873101)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 98966515908636) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 7527136373262611120182) (lf 131403384971431) (lf 131403384971431)) (node (lf 9076798002144061571222) (lf 137999849914406) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329169461) (lf 738672807629848598) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1215997190170861578) (lf 9371729702649489375262) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 450613) (lf 8855392030659290234956) (lf 450613) (lf 450613)) (node (lf 6510338135) (lf 1130533262130511942) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002353) (lf 9076861025044543668262) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 963870386419851398) (lf 9297969755648862617644) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592305) (lf 1130533257969762312) (lf 4362592305) (lf 4362592305)) (node (lf 7986798631) (lf 675614716265152520) (lf 7986798631) (lf 7986798631)) (node (lf 3457325) (lf 9076861042636729712710) (lf 3457325) (lf 3457325))) (node (node (lf 125906229436549) (lf 109962840309806) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167084) (lf 140746884251660) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375473))) (node (node (node (lf 1122313) (lf 9298023790048298139676) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154990) (lf 9298113876334496874550) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 123709622493385) (lf 1130538757541249062) (lf 123709622493385) (lf 123709622493385)) (node (lf 2023543) (lf 972859988790345750) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 7896071241543333707806) (lf 5570207763) (lf 5570207763)) (node (lf 1466539) (lf 1753174) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 138004682096720) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195139) (lf 130849266335792) (lf 3195139) (lf 3195139))) (node (node (lf 1286299) (lf 109962706092076) (lf 1286299) (lf 1286299)) (node (lf 127008023060679) (lf 747682759690207244) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 140746615554056) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506497) (lf 1108016358136594512) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 9298122879135705120814) (lf 127005875364007) (lf 127005875364007)) (node (lf 1513271053890756680) (lf 1130537656821645332) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203907735783) (lf 891790796243107854) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 86871887822876) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9298023803242437673012) (lf 1417261) (lf 1417261)) (node (lf 134705007239381) (lf 1130534358420930582) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129722499121) (lf 675621313334919188) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1155085) (lf 9371900838335818137628) (lf 1155085) (lf 1155085)) (node (lf 103915996881045) (lf 138551351017536) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728715) (lf 138005219033136) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1044925280483409956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339626117) (lf 8855401012569777553438) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980123837) (lf 9372026971011221946454) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 1108013062084804712) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 127550328799300) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 131952938975276) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 698139315632504846) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 140746615816200) (lf 1941613) (lf 1941613)) (lf 3424599))) (node (node (node (lf 10000343173) (lf 6715398554930970476572) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 116560312827956) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311441748167) (lf 1130531060825522212) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852679251) (lf 1044916484390289428) (lf 7852679251) (lf 7852679251))) (node (node (lf 11611119757) (lf 7895981169550786134046) (lf 11611119757) (lf 11611119757)) (node (lf 135801968418983) (lf 117661166649416) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 138005084799044) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 140748628983846) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 47832447049751) (lf 95669054717996) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341855) (lf 85221278351368) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1152999579059339272) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 140753998102596) (lf 3227941) (lf 3227941))) (node (node (lf 1315106069726666756) (lf 8855256906177794457646) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1044953874296258696) (lf 972862741193359374) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 130307900154029) (lf 972854491231944716) (lf 130307900154029) (lf 130307900154029)) (lf 3342691))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260774) (lf 109963377180726) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 137999850012710) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 1153012774138593302) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 7896017198347805163550) (lf 11745222791) (lf 11745222791)) (node (lf 1007677) (lf 117661435084876) (lf 1007677) (lf 1007677)) (node (lf 6376054815) (lf 1130537660177088582) (lf 6376054815) (lf 6376054815)) (node (lf 141304358904001) (lf 118753161936944) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 5972877333) (lf 7896026213243641315372) (lf 5972877333) (lf 5972877333)) (node (lf 46734412161093) (lf 1130537656016338952) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 738665110243147784) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 1071975465952673872) (lf 3244337) (lf 3244337))) (node (node (lf 1324087980348203014) (lf 9298077843139431333934) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 120960038027404) (lf 85222083821588) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007367613317292) (lf 9076861010750892507148) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178869))) (node (node (node (lf 13490004103) (lf 9298059818845317169180) (lf 13490004103) (lf 13490004103)) (node (lf 12282405043) (lf 9298122883533751631926) (lf 12282405043) (lf 12282405043)) (node (lf 119311374647496) (lf 16844881968) (lf 119311374647496) (lf 119311374647496)) (node (lf 69826975162455) (lf 1153049058022850582) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161191059) (lf 109961766567966) (lf 14161191059) (lf 14161191059)) (node (lf 2056363) (lf 1966192) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 138005219033168) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 1062968266563715120) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 8855355984270085161004) (lf 1286173) (lf 1286173)) (node (lf 117661167575174) (lf 137998105083916) (lf 117661167575174) (lf 117661167575174)) (node (lf 16175145191) (lf 1044909887320522760) (lf 16175145191) (lf 16175145191)) (node (lf 3195205) (lf 8781713147352444665944) (lf 3195205) (lf 3195205))) (node (node (lf 15637733513) (lf 139649654702126) (lf 15637733513) (lf 15637733513)) (node (lf 14430150867) (lf 747682760361295894) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 140747018371086) (lf 140203773452463) (lf 140203773452463)) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 86871887822876) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 109963242962996) (lf 59926672416781) (lf 59926672416781)) (node (lf 990910679573217428) (lf 140754333909014) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312604388730732592) (lf 738671708118220820) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 42334217674757) (lf 9371909845535072895004) (lf 42334217674757) (lf 42334217674757)) (node (lf 1098981675319574692) (lf 8855401031261475225664) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1663131) (lf 138001997414468) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 1107975676206120996) (lf 2089211) (lf 2089211))) (node (node (lf 810733704834072708) (lf 131951999451166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12684992669) (lf 138554572243056) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 1130534364192292972) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 135247849717828) (lf 3424537) (lf 3424537))) (node (node (lf 15100797085) (lf 9372080991117006307372) (lf 15100797085) (lf 15100797085)) (node (lf 57729259970569) (lf 738675560569667598) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 9002983960264349253640) (lf 68727060930605) (lf 68727060930605)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 8855220867485170778140) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060967) (lf 117659824472116) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804653084887) (lf 1130534359360454692) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 9371720695450234617886) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 116561655005256) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 17181925444) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544365527102) (lf 1044926379995037734) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615985488007) (lf 7084360466799689891884) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292335) (lf 891797947497889800) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 7305577260705321746440) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 1071965570347958342) (lf 3162407) (lf 3162407))) (node (node (lf 11611185285) (lf 7527136368864564609070) (lf 11611185285) (lf 11611185285)) (node (lf 13758980235) (lf 1071941932995690510) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 1044912086343778316) (lf 139104396091597) (lf 139104396091597)) (lf 3309929))) (node (node (node (lf 13355786375) (lf 9297978754052024352796) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 112162400469046) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5973401673) (lf 1130531060959739942) (lf 5973401673) (lf 5973401673)) (node (lf 139104664330421) (lf 891795194289618966) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206178758790) (lf 9371756724247253647390) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548467) (lf 9298239989218691383372) (lf 1548467) (lf 1548467)) (node (lf 17114587351) (lf 140754334302278) (lf 17114587351) (lf 17114587351)) (node (lf 141303419248833) (lf 17180426288) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 172041) (lf 9371765739143089799212) (lf 172041) (lf 172041)) (node (lf 11953868503918762827780) (lf 140754333794312) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16040911015) (lf 747672309497905160) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 1062977062656868432) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912193109417990) (lf 1425454) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129757137707148) (lf 85222083919892) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826438324271) (lf 1153003977508569102) (lf 69826438324271) (lf 69826438324271)) (lf 3309941))) (node (node (node (lf 13490004101) (lf 112160655638556) (lf 13490004101) (lf 13490004101)) (node (lf 16308953267) (lf 139650191573046) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 16844980272) (lf 761939) (lf 761939)) (node (lf 140204310421719) (lf 1153052356557783062) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220629) (lf 112160789856286) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 2080894) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 1130533263338471512) (lf 17248821465) (lf 17248821465)) (node (lf 3424517) (lf 1108015258624950320) (lf 3424517) (lf 3424517))) (node (node (lf 10478164998020038606860) (lf 117659287601196) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1646665) (lf 137998105182220) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 891787498379329544) (lf 15638241481) (lf 15638241481)) (node (lf 3162439) (lf 9076861061328427384936) (lf 3162439) (lf 3162439))) (node (node (lf 127554490237064) (lf 100067638165556) (lf 127554490237064) (lf 127554490237064)) (node (lf 14430134419) (lf 85222218039318) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788374702) (lf 972855590743834638) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 6346391615862070296604) (lf 90119) (lf 90119)) (node (lf 11745468587) (lf 9297978767246163886132) (lf 11745468587) (lf 11745468587)) (node (lf 48933972254741) (lf 137998776270870) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 8560262105793049591822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9597722763) (lf 131951865233436) (lf 9597722763) (lf 9597722763)) (node (lf 3557072917) (lf 112163071557696) (lf 3557072917) (lf 3557072917)) (node (lf 1810635) (lf 129752774836272) (lf 1810635) (lf 1810635)) (node (lf 140204310192311) (lf 90165322743844) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704491029) (lf 1294366) (lf 5704491029) (lf 5704491029)) (node (lf 8389107765) (lf 131955623329876) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 140751985139800) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 972886377069330500) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1130533258238197772) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 1153030365385375752) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 1153056760375722092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483134469) (lf 6715389547731715719196) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 9298077846437966217268) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 137999715696676) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837160) (lf 972858889278455828) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11610988683) (lf 6420241643651337650206) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 9298239982621621616704) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 127553751547972) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675216444) (lf 91264834207782) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 954862087519248516) (lf 9372080983420424912926) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1108016360619688046) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 1098997064119550020) (lf 3522845) (lf 3522845))) (node (node (lf 1843357) (lf 98967723868206) (lf 1843357) (lf 1843357)) (node (lf 128107668906183) (lf 137998239137806) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016824881924623630630988) (lf 7969669056758351577100) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 7527082315773431414812) (lf 2617319431) (lf 2617319431)) (node (lf 61026049777679) (lf 138550545711156) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 91269867372582) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 1153040261795479572) (lf 2007157) (lf 2007157))) (node (node (lf 25840603750411) (lf 8855220868584682405918) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974220062870) (lf 139651399532616) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832738461) (lf 1044943975603830854) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099733975230) (lf 8781623047872106397734) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 963857191810515078) (lf 8264952087519248678956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114325151) (lf 1044920334828765192) (lf 17114325151) (lf 17114325151)) (node (lf 7449927751) (lf 1153002877594271752) (lf 7449927751) (lf 7449927751)) (node (lf 3326247) (lf 8707836089169320017990) (lf 3326247) (lf 3326247))) (node (node (lf 99517413499013) (lf 7527172397661583638574) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710733) (lf 698140415546802196) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1153030365653811212) (lf 130307497500845) (lf 130307497500845)) (lf 3162479))) (node (node (node (lf 13355901063) (lf 7896071240443822080028) (lf 13355901063) (lf 13355901063)) (node (lf 1369129474381430828) (lf 139650191573046) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709622509781) (lf 1098969578946330662) (lf 123709622509781) (lf 123709622509781)) (node (lf 1103514964915290292) (lf 891795194960723990) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9530605704) (lf 9297978755151535980574) (lf 9530605704) (lf 9530605704)) (node (lf 1564843) (lf 138552693194836) (lf 1564843) (lf 1564843)) (node (lf 53332690018385) (lf 129752774836304) (lf 53332690018385) (lf 53332690018385)) (node (lf 1157563658807279808) (lf 118753162035248) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269787) (lf 7527172396562072010796) (lf 1269787) (lf 1269787)) (node (lf 1468229558448218118) (lf 1130485979237498892) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1908841) (lf 891787497708060680) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1099008059235991632) (lf 3375425) (lf 3375425))) (node (node (lf 15503646887) (lf 9371900848231422787630) (lf 15503646887) (lf 15503646887)) (node (lf 1513262256791060552) (lf 1062934734143586324) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13503584177088541540398) (lf 78070694674446) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3342711)))) (node (node (node (node (lf 1138821) (lf 7084261378811794538524) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 7822284277342989189172) (lf 15772016811) (lf 15772016811)) (node (lf 134704738771155) (lf 1062934734277804054) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856716849) (lf 1153052356020912142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13624270987) (lf 8855392004271011168284) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 117660629778496) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827019) (lf 134150821412912) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 8707755005684329529380) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 99516339626131) (lf 116558836432926) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559221) (lf 123159664394326) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 1071984265065775208) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1098987168514752580) (lf 3293449) (lf 3293449))) (node (node (lf 10551960982613777399822) (lf 9298122878036193493036) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 48933166964745) (lf 1107970729880502284) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1071931485487497224) (lf 16040943787) (lf 16040943787)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 9297933718055750565916) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 1474612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 972867689868099620) (lf 65426780905495) (lf 65426780905495)) (node (lf 140753663525096) (lf 891794094777991188) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10537246853) (lf 7379472335485979164702) (lf 10537246853) (lf 10537246853)) (node (lf 7986405399) (lf 7822338331533634011208) (lf 7986405399) (lf 7986405399)) (node (lf 6241820701) (lf 130852286480452) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 91264834371622) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3691241495) (lf 95669054717996) (lf 3691241495) (lf 3691241495)) (node (lf 8523341879) (lf 738675560167014408) (lf 8523341879) (lf 8523341879)) (node (lf 15906709733) (lf 140754334695542) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 1108015258624950340) (lf 3490079) (lf 3490079))) (node (node (lf 55528894341157) (lf 7379517380278345973806) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557845983430) (lf 1130512367651176462) (lf 127557845983430) (lf 127557845983430)) (node (lf 132507057873069) (lf 7969732107153134878732) (lf 132507057873069) (lf 132507057873069)) (lf 3195235))) (node (node (node (lf 4764852231) (lf 9297969746852769595420) (lf 4764852231) (lf 4764852231)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076770979996205891734) (lf 891803996086911014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724936101522781798452) (lf 1153011674626949142) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1215997190170861574) (lf 7084360459103108497438) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 532535) (lf 116561923440716) (lf 532535) (lf 532535)) (node (lf 8523620447) (lf 1071965573368102982) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002337) (lf 1153052357631524902) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 7896026205551422750854) (lf 9371756731943835041836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 1071941932593037320) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6912794663) (lf 7969669054559328321544) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 1153051260267364422) (lf 3457327) (lf 3457327))) (node (node (lf 1026919682631049348) (lf 112161863598126) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 8560262104693537964044) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408241))) (node (node (node (lf 4899020807) (lf 7527172387765978988572) (lf 4899020807) (lf 4899020807)) (node (lf 1466419) (lf 9371900852629469298742) (lf 1466419) (lf 1466419)) (node (lf 1008925627905638600) (lf 140748629696550) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260759) (lf 1044917583902015510) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3422740499) (lf 8855301933377975222302) (lf 3422740499) (lf 3422740499)) (node (lf 1466523) (lf 138552827412566) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 134150821412944) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 134148203872304) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 9298059827641410191404) (lf 1302683) (lf 1302683)) (node (lf 118210990497927) (lf 85221546786828) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621357445551800392) (lf 891787497708224520) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3522881) (lf 140753461166160) (lf 3522881) (lf 3522881))) (node (node (lf 1035927981531652230) (lf 131953073193006) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716473473078755400) (lf 140754333892628) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 78070694838286) (lf 132507192058031) (lf 132507192058031)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 7822131141761518780444) (lf 1204363) (lf 1204363)) (node (lf 59926672416811) (lf 9371810779537410097204) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510599237781) (lf 1130537656955863062) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129454063665) (lf 7969669061156398088212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 24740957888523) (lf 8855401011470265925660) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702859460757) (lf 139650862661696) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056403) (lf 17181138992) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 1062939679261327396) (lf 1024123) (lf 1024123))) (node (node (lf 117108525670533) (lf 117658348077086) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 138552827412566) (lf 12685058221) (lf 12685058221)) (node (lf 133056612319460) (lf 1130538761970434152) (lf 133056612319460) (lf 133056612319460)) (node (lf 3244301) (lf 129749620490308) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140077751713934) (lf 9372026947921477763116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 1130484879860072462) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 8560262102494514708488) (lf 68726792478797) (lf 68726792478797)) (lf 3490135))) (node (node (node (lf 11074084997) (lf 7527055294175667142684) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 9298113875234985246772) (lf 1433647) (lf 1433647)) (node (lf 135804250415315) (lf 1062939682415673380) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896947) (lf 1062930883168206868) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758603405) (lf 8855211861385427648542) (lf 13758603405) (lf 13758603405)) (node (lf 135801968418967) (lf 131954818023496) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101305045) (lf 135250333057092) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 891803991053746214) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615985488019) (lf 9297942734051098345516) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575607) (lf 137997836484616) (lf 12953575607) (lf 12953575607)) (node (lf 15906676901) (lf 5534689829625983565832) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 972886377069412422) (lf 3260709) (lf 3260709))) (node (node (lf 1315106070263537668) (lf 100067235512366) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1044953874296258696) (lf 1044920335231418382) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091621) (lf 891789696731480076) (lf 139104396091621) (lf 139104396091621)) (lf 3178857))) (node (node (node (lf 9597689991) (lf 7822239228152575868956) (lf 9597689991) (lf 9597689991)) (node (lf 1071952929991475342) (lf 109963377180726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348821) (lf 972868789379727398) (lf 53332287348821) (lf 53332287348821)) (node (lf 134706483601589) (lf 82468741185558) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745353871) (lf 8855247890182446678046) (lf 11745353871) (lf 11745353871)) (node (lf 516139) (lf 9371909871923351961676) (lf 516139) (lf 516139)) (node (lf 8523603999) (lf 1107994370387132486) (lf 8523603999) (lf 8523603999)) (node (lf 141304224686305) (lf 127550328700976) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 188425) (lf 8855256905078282829868) (lf 188425) (lf 188425)) (node (lf 46734412128261) (lf 1107970729612066824) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638257831) (lf 738665111048454152) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 1098997064119550032) (lf 3195187) (lf 3195187))) (node (node (lf 1324114369164197927) (lf 116559910174766) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 129756131049612) (lf 137998641954836) (lf 129756131049612) (lf 129756131049612)) (node (lf 1957999) (lf 666610813397794830) (lf 1957999) (lf 1957999)) (lf 3195253))) (node (node (node (lf 13490004103) (lf 112160655638556) (lf 13490004103) (lf 13490004103)) (node (lf 12148170899) (lf 9371909859828724056118) (lf 12148170899) (lf 12148170899)) (node (lf 123159866687688) (lf 108862053597232) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975031351) (lf 8781713111068560949270) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 109961766567966) (lf 12013723795) (lf 12013723795)) (node (lf 2056347) (lf 138554572243056) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 17181139024) (lf 17248821471) (lf 17248821471)) (node (lf 3326211) (lf 1071975465952673840) (lf 3326211) (lf 3326211))) (node (node (lf 10478020865789331144716) (lf 112161729380396) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 126457260597382) (lf 891797947766325260) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257865) (lf 1062924286098440200) (lf 15638257865) (lf 15638257865)) (node (lf 3227973) (lf 9076861052532334362712) (lf 3227973) (lf 3227973))) (node (node (lf 15637717129) (lf 9372080992216517935150) (lf 15637717129) (lf 15637717129)) (node (lf 16309199059) (lf 1130494776001740822) (lf 16309199059) (lf 16309199059)) (node (lf 1144046262788374758) (lf 891790796914212878) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 9297870667660967264284) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 7822338320538517733428) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406036) (lf 747687708499165220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 747678905225494548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42334217805837) (lf 131951865233436) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319574676) (lf 117660629778496) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956932425629850) (lf 10402529348) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 140748494864420) (lf 2056435) (lf 2056435))) (node (node (lf 954848892909928580) (lf 9298239963929923944478) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091053) (lf 139654083887216) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1130537662727225452) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 17180524612) (lf 3375389) (lf 3375389))) (node (node (lf 1581215) (lf 7527082325669036064814) (lf 1581215) (lf 1581215)) (node (lf 57730333810761) (lf 1130493675953225742) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722466349) (lf 1153040260990173192) (lf 62129722466349) (lf 62129722466349)) (lf 3375457))) (node (node (node (lf 738671712145571973) (lf 95667980976156) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 61026184060943) (lf 9371909858729212428340) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804250415303) (lf 1130537657895387172) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 972858889278717972) (lf 16577880275) (lf 16577880275))) (node (node (lf 112711552835717) (lf 7527055295275178770462) (lf 112711552835717) (lf 112711552835717)) (node (lf 855784546461073558) (lf 9371900862525073948744) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 108862053679174) (lf 14832804045) (lf 14832804045)) (node (lf 141304358953199) (lf 1062940778772955174) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 118208171532423) (lf 7379508371979579588652) (lf 118208171532423) (lf 118208171532423)) (node (lf 12819292319) (lf 1130512367248523272) (lf 12819292319) (lf 12819292319)) (node (lf 7986815079) (lf 666607517010395144) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 1098987168514834502) (lf 3211559) (lf 3211559))) (node (node (lf 15369347237) (lf 105564793733166) (lf 15369347237) (lf 15369347237)) (node (lf 15772246155) (lf 1130534357884059662) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091565) (lf 140746884153356) (lf 139104396091565) (lf 139104396091565)) (lf 3342697))) (node (node (node (lf 10134610055) (lf 9371765730346996776988) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 116560447045686) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 1062940781927301158) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705544077493) (lf 82468741349398) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9597722761) (lf 7084369466302363254814) (lf 9597722761) (lf 9597722761)) (node (lf 1548459) (lf 138552156323916) (lf 1548459) (lf 1548459)) (node (lf 14967038111) (lf 118757658394704) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124345056) (lf 108857020432432) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 5972860937) (lf 105564659515436) (lf 5972860937) (lf 5972860937)) (node (lf 11953940561512800755716) (lf 1130481581190922252) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577781959) (lf 747672310303211528) (lf 16577781959) (lf 16577781959)) (node (lf 3473723) (lf 1071984262045827152) (lf 3473723) (lf 3473723))) (node (node (lf 12282355879) (lf 138550143057966) (lf 12282355879) (lf 12282355879)) (node (lf 53331750395977) (lf 137998642053140) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291503) (lf 738668409583337486) (lf 69826438291503) (lf 69826438291503)) (lf 3162487))) (node (node (node (lf 1646729) (lf 9298077833243826683932) (lf 1646729) (lf 1646729)) (node (lf 1089971177462849682) (lf 109964048269376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 778323) (lf 118757658394672) (lf 778323) (lf 778323)) (node (lf 140204310421687) (lf 747687703466000420) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1946329107) (lf 9298077834343338311710) (lf 1946329107) (lf 1946329107)) (node (lf 4362575901) (lf 139654889193596) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 1071975468972752984) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3449251) (lf 140753326932016) (lf 3449251) (lf 3449251))) (node (node (lf 10537312397) (lf 131952938975276) (lf 10537312397) (lf 10537312397)) (node (lf 44535120453701) (lf 972862741059141644) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145161) (lf 7969885227341442498568) (lf 16175145161) (lf 16175145161)) (node (lf 3211591) (lf 1153051262549065832) (lf 3211591) (lf 3211591))) (node (node (lf 15570616456) (lf 7822239241346715402292) (lf 15570616456) (lf 15570616456)) (node (lf 1089988771796639890) (lf 137998776172566) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1144046262788341934) (lf 1044913185855504398) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3383707))))) (node (node (node (node (node (lf 155659) (lf 6420178592157042720796) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 9371765743541136310324) (lf 11611234443) (lf 11611234443)) (node (lf 64327135043605) (lf 1130522263792844822) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946225) (lf 8781623034677966864398) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (node (lf 7852171301) (lf 9298077853035035983936) (lf 7852171301) (lf 7852171301)) (node (lf 2056413) (lf 138004547862576) (lf 2056413) (lf 2056413)) (node (lf 135805189939383) (lf 140748494766116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5704687637) (lf 138549069316126) (lf 5704687637) (lf 5704687637)) (node (lf 4094009373) (lf 138552693194836) (lf 4094009373) (lf 4094009373)) (node (lf 1594336947366314084) (lf 140754334449752) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3178761) (lf 1044943972181000260) (lf 3178761) (lf 3178761))) (node (node (lf 10551816850382935736334) (lf 9298113870836938735660) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874311) (lf 1071941932861472780) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 972852292208951304) (lf 15906726091) (lf 15906726091)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 7527046286976412385308) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 116560312827956) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254343) (lf 891802896575283236) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507124990184) (lf 1044916484390125588) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13758472331) (lf 6641602572536254922782) (lf 13758472331) (lf 13758472331)) (node (lf 3691405335) (lf 138551351017536) (lf 3691405335) (lf 3691405335)) (node (lf 6510321693) (lf 138004279394372) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050138345532) (lf 972868784883105830) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237015) (lf 6641611587432091074604) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 698136016694919176) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 140754334629998) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 140751984590916) (lf 3359007) (lf 3359007))) (node (node (lf 1843393) (lf 9297969756748374245422) (lf 1843393) (lf 1843393)) (node (lf 119310502125705) (lf 85221681168398) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016382146554406048989228) (lf 1153003977374351372) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 98966515908636) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 139650057355316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571270) (lf 137999849750566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415221) (lf 9076861015148939018260) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9961448981879698046982) (lf 95668115193886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 9076653868811560468630) (lf 1671244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 1130531063107223622) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099197104318) (lf 9002983976757023670310) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 963870386419851410) (lf 8855247897879028072492) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9371810785588483047582) (lf 1130531058946473992) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7449927719) (lf 675614714117668872) (lf 7449927719) (lf 7449927719)) (node (lf 3375405) (lf 1153040265150922822) (lf 3375405) (lf 3375405))) (node (node (lf 125906229502117) (lf 109962840309806) (lf 125906229502117) (lf 125906229502117)) (node (lf 59928820162629) (lf 1130485979774369812) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 972854491232206860) (lf 139104127393965) (lf 139104127393965)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 8855301932278463594524) (lf 13356032135) (lf 13356032135)) (node (lf 1369155862660497452) (lf 8855392018564662329398) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 119311441764553) (lf 1130537658029604902) (lf 119311441764553) (lf 119311441764553)) (node (lf 9298262528114529304756) (lf 8560181045397803286550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1204243) (lf 7527136360068471586846) (lf 1204243) (lf 1204243)) (node (lf 1564827) (lf 139652204838996) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 138004547862608) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 127550328799280) (lf 3162371) (lf 3162371))) (node (node (lf 237595) (lf 109962706092076) (lf 237595) (lf 237595)) (node (lf 12027736550504451858438) (lf 738675560435449868) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1621357445551800420) (lf 74772159791112) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3408193) (lf 1108015258624950352) (lf 3408193) (lf 3408193))) (node (node (lf 15503515783) (lf 8855401021365870575662) (lf 15503515783) (lf 15503515783)) (node (lf 1513271052884082760) (lf 1130533258775068692) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203907735787) (lf 972855590743572494) (lf 140203907735787) (lf 140203907735787)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 7379409283991684235292) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 8855301945472603127860) (lf 15771984011) (lf 15771984011)) (node (lf 119311307530389) (lf 1130533258909286422) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695761) (lf 675621311187435540) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624500363) (lf 116558702215196) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573477) (lf 131954281152576) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056415) (lf 138005084799024) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 1153030367264423972) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108525670547) (lf 9298113863140357341214) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 131955757547606) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 1130534363923857512) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 140750776483908) (lf 3326217) (lf 3326217))) (node (node (lf 10671546511) (lf 9371909854331165917228) (lf 10671546511) (lf 10671546511)) (node (lf 57729259986953) (lf 140747891376140) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1098953083654373384) (lf 15772246187) (lf 15772246187)) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 9371720694350722990108) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1062952877763674252) (lf 138550545711156) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103366625961301253300994070) (lf 1130522264732368932) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1990771) (lf 81369229721620) (lf 1990771) (lf 1990771))) (node (node (lf 11610988677) (lf 7527046288075924013086) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 8855355999663247949896) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 138004682096708) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 972868784883269670) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5838725143) (lf 7822203208151649861676) (lf 5838725143) (lf 5838725143)) (node (lf 4228243487) (lf 747682759421771784) (lf 4228243487) (lf 4228243487)) (node (lf 16443580645) (lf 639585918440816648) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 140753326932036) (lf 3178789) (lf 3178789))) (node (node (lf 1315079681447600132) (lf 100067235512366) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 118760746303624) (lf 85221681266702) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127639757) (lf 891789696731316236) (lf 139104127639757) (lf 139104127639757)) (lf 3260771))) (node (node (node (lf 2617434119) (lf 7084369465202851627036) (lf 2617434119) (lf 2617434119)) (node (lf 131403384938639) (lf 7896071254737473241142) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798002144061472918) (lf 1130512369261789222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 747680006079299606) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671480971) (lf 7527082316872943042590) (lf 10671480971) (lf 10671480971)) (node (lf 532533) (lf 9298113888429124780108) (lf 532533) (lf 532533)) (node (lf 6510338079) (lf 1130534361642156102) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002305) (lf 108856349327408) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1543675913) (lf 100067101294636) (lf 1543675913) (lf 1543675913)) (node (lf 17248559293) (lf 1130534357481406472) (lf 17248559293) (lf 17248559293)) (node (lf 16040927463) (lf 8707538817509052563464) (lf 16040927463) (lf 16040927463)) (node (lf 3178801) (lf 1044953867785797712) (lf 3178801) (lf 3178801))) (node (node (lf 1368103) (lf 8855355985369596788782) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 85222083657748) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368015970476) (lf 8707836057283482812428) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3457393))) (node (node (node (lf 1188989884648439812) (lf 109961632350236) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3691421747) (lf 8855401025763917086774) (lf 3691421747) (lf 3691421747)) (node (lf 1008925627905638600) (lf 140754334040102) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975260727) (lf 140747555340310) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (node (lf 2056371) (lf 139652339056726) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 138005084799056) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227907) (lf 135247849717808) (lf 3227907) (lf 3227907))) (node (node (lf 1269907) (lf 9371846803936382615596) (lf 1269907) (lf 1269907)) (node (lf 127008023044231) (lf 137998104920076) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621357445551784008) (lf 74772159954952) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3547567) (lf 8781695132953935151192) (lf 3547567) (lf 3547567))) (node (node (lf 11208532105) (lf 9372026949020989390894) (lf 11208532105) (lf 11208532105)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735727) (lf 972855590743736334) (lf 140203907735727) (lf 140203907735727)) (lf 3391869)))) (node (node (node (node (lf 80273610948740) (lf 7895918118056491204636) (lf 80273610948740) (lf 80273610948740)) (node (lf 26941055082509) (lf 7527172400960118521908) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704738771093) (lf 1130538756467507222) (lf 134704738771093) (lf 134704738771093)) (node (lf 13577312605488510992464) (lf 8707538824106122330132) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 42333143932939) (lf 117658213859356) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322458773) (lf 116561118134336) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728667) (lf 17181925424) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 1071946878650286116) (lf 1040507) (lf 1040507))) (node (node (lf 117110136348821) (lf 9298122870339612098590) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 139652339056726) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 140754334580840) (lf 1876069) (lf 1876069)) (node (lf 3162383) (lf 130849266335812) (lf 3162383) (lf 3162383))) (node (node (lf 1302685) (lf 138550008840236) (lf 1302685) (lf 1302685)) (node (lf 57730333745221) (lf 698140415144149006) (lf 57730333745221) (lf 57730333745221)) (node (lf 68726792478765) (lf 8707836055084459556872) (lf 68726792478765) (lf 68726792478765)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 95667980976156) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060971) (lf 9371900851529957670964) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311441748119) (lf 1130533259848810532) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577896691) (lf 140747421024276) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 94568603549726) (lf 13758734477) (lf 13758734477)) (node (lf 135802505322663) (lf 1638472) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 138005219033156) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 7969885243834116915238) (lf 2089087) (lf 2089087))) (node (node (lf 118208171532435) (lf 9371729710346070769708) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 85221278515208) (lf 12953575599) (lf 12953575599)) (node (lf 16443547813) (lf 666607514862911496) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 1044943972181082182) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927599370608644) (lf 9297978763947629002798) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127557845983368) (lf 1130531059349127182) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507057823949) (lf 76971183210508) (lf 132507057823949) (lf 132507057823949)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 7896026204447548293148) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 9371846809433940754486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401685) (lf 1130522264866586662) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461525) (lf 972859988790083606) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 96217938911371) (lf 98966650126366) (lf 96217938911371) (lf 96217938911371)) (node (lf 94905178124558540946620442) (lf 123158993305676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 1130538759688732742) (lf 15101321431) (lf 15101321431)) (node (lf 141304224686273) (lf 129749620391984) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 5972877321) (lf 100067101294636) (lf 5972877321) (lf 5972877321)) (node (lf 55530505150469) (lf 1130538755527983112) (lf 55530505150469) (lf 55530505150469)) (node (lf 16577847527) (lf 7969732104954111623176) (lf 16577847527) (lf 16577847527)) (node (lf 3277107) (lf 1108004263508508752) (lf 3277107) (lf 3277107))) (node (node (lf 1324114368627269638) (lf 117659421818926) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062970472097464460) (lf 891797948303196180) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574823) (lf 666610815545278478) (lf 69826572574823) (lf 69826572574823)) (lf 3228021))) (node (node (node (lf 1122437) (lf 7822338307344378200092) (lf 1122437) (lf 1122437)) (node (lf 16308936883) (lf 131953610063926) (lf 16308936883) (lf 16308936883)) (node (lf 123159866671304) (lf 138001997414448) (lf 123159866671304) (lf 123159866671304)) (node (lf 13798732086116386390070) (lf 9076861016248450646038) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14161207443) (lf 7896125284738862252062) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150015983770) (lf 139654083887216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 17181925456) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 140751984590896) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 9298077842039919706156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1035945575462789254) (lf 1130512367516958732) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 132506789388489) (lf 1098953083654275080) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 1153051261475323992) (lf 3293509) (lf 3293509))) (node (node (lf 11141415048) (lf 7084369478396991160372) (lf 11141415048) (lf 11141415048)) (node (lf 14295916691) (lf 85222217875478) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 7969885230639977381902) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3506557)))) (node (node (node (node (lf 2483101701) (lf 9371657643955939688476) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 7896125296833490157620) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1098997070630109332) (lf 90170355744804) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419363565) (lf 747678906567671828) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9887797112474035109892) (lf 138548935098396) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098977826827436180) (lf 9298122889031309770816) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810525) (lf 16844980292) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 8707836070477622345764) (lf 2056427) (lf 2056427))) (node (node (lf 954862087519248530) (lf 9372026940224896368670) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16980091037) (lf 139654889193596) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 1108015258624950299) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 1044953867785797700) (lf 3391773) (lf 3391773))) (node (node (lf 1843359) (lf 7822230230848925761582) (lf 1843359) (lf 1843359)) (node (lf 48933703852041) (lf 747682759824424974) (lf 48933703852041) (lf 48933703852041)) (node (lf 68726792429645) (lf 1153049057083326472) (lf 68726792429645) (lf 68726792429645)) (lf 3408225))) (node (node (node (lf 1105927) (lf 9297942725255005323292) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 131953475846196) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 1107975678689460260) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1044916484390387732) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552966797) (lf 95668115193886) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161190) (lf 117661166649416) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353237) (lf 138001997496390) (lf 16980353237) (lf 16980353237)) (node (lf 140204310388959) (lf 1071947978161913894) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 118209782210711) (lf 7527082324569524437036) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325175) (lf 85221278613512) (lf 17114325175) (lf 17114325175)) (node (lf 7047274567) (lf 7969660047360073564168) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 1107994367903793222) (lf 3227943) (lf 3227943))) (node (node (lf 12148056197) (lf 7896071250339426730030) (lf 12148056197) (lf 12148056197)) (node (lf 128656552321162) (lf 1107970730014720014) (lf 128656552321162) (lf 128656552321162)) (node (lf 132507057627309) (lf 891789697402585100) (lf 132507057627309) (lf 132507057627309)) (lf 3195245))) (node (node (node (lf 11208351879) (lf 7527136358968959959068) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 131953610063926) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510288981) (lf 1130533259983028262) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 1044917583901917206) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171597) (lf 7527091324072197799966) (lf 1171597) (lf 1171597)) (node (lf 1548443) (lf 139651667968076) (lf 1548443) (lf 1548443)) (node (lf 17114587295) (lf 138003205521488) (lf 17114587295) (lf 17114587295)) (node (lf 1157564759124345024) (lf 972886377069330480) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 729109) (lf 7896071249239915102252) (lf 729109) (lf 729109)) (node (lf 11953940565910847266820) (lf 698139315498287116) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 1108013059601662032) (lf 3506491) (lf 3506491))) (node (node (lf 11745419399) (lf 139649654702126) (lf 11745419399) (lf 11745419399)) (node (lf 62127843418185) (lf 972862741596012564) (lf 62127843418185) (lf 62127843418185)) (node (lf 110621361578709332567834670) (lf 747675608838094862) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3211639))) (node (node (node (lf 1138699) (lf 116558702215196) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 109964048269376) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 138003205521456) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135805995245751) (lf 891802890870849572) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139004465171) (lf 9371864810638310735902) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389140541) (lf 8855401042256591503444) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 1130534362850115672) (lf 843877) (lf 843877)) (node (lf 3457285) (lf 140753461166128) (lf 3457285) (lf 3457285))) (node (node (lf 12684861589) (lf 1409068) (lf 12684861589) (lf 12684861589)) (node (lf 48933166964805) (lf 1044920335097200652) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080992019110461640) (lf 8560181037701221892104) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227975) (lf 1153052362060709992) (lf 3227975) (lf 3227975))) (node (node (lf 15570600072) (lf 7896026217641687826484) (lf 15570600072) (lf 15570600072)) (node (lf 1744981) (lf 891797948437413910) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 1062927584633421838) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3408255))))) (node (node (node (node (node (lf 1161938600137375748) (lf 6641539521041959993372) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15772000427) (lf 7527136372163099492404) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 1044920335768289302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 1153040261392826382) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (node (lf 7852171285) (lf 9371864829330008408128) (lf 7852171285) (lf 7852171285)) (node (lf 1810587) (lf 130852286480432) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 891802891542118436) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 29139004465157) (lf 139648580960286) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107757) (lf 139652204838996) (lf 8389107757) (lf 8389107757)) (node (lf 1892581) (lf 1062977065811017832) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1062958370958917700) (lf 3211529) (lf 3211529))) (node (node (lf 10551960965571011592206) (lf 9371900847131911159852) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120453641) (lf 1130534357749841932) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1044909887320621064) (lf 15906726059) (lf 15906726059)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 117659824472116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48934106488855) (lf 1130512369127571492) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663541484) (lf 1071938082557001748) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 112710479093899) (lf 6715389548831227346974) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691307031) (lf 139650862661696) (lf 3691307031) (lf 3691307031)) (node (lf 6241820749) (lf 129752774836292) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 140748628820006) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2080563219) (lf 6715398563727063498796) (lf 2080563219) (lf 2080563219)) (node (lf 4228309039) (lf 698139315229851656) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 140753864188020) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 1071984262045827140) (lf 3408159) (lf 3408159))) (node (node (lf 123158188507292) (lf 9371756733043346669614) (lf 123158188507292) (lf 123158188507292)) (node (lf 128106595147913) (lf 137998239301646) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 7305649320498383061004) (lf 139104396091627) (lf 139104396091627)) (lf 3539297))) (node (node (node (lf 1543626759) (lf 7896017197248293535772) (lf 1543626759) (lf 1543626759)) (node (lf 96218744414351) (lf 9372080995515052818484) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191327264458147414166) (lf 91269867536422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329300533) (lf 1153051256911921172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1215997189164187654) (lf 9297942726354516951070) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362526773) (lf 139651667968076) (lf 4362526773) (lf 4362526773)) (node (lf 1826911) (lf 1062958374113345606) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 1153040263003439142) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 963870385950048390) (lf 98967589650476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1581121) (lf 1062934733338279944) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 675614715459846152) (lf 7986798663) (lf 7986798663)) (node (lf 3391789) (lf 1153049061244076102) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 8855337970971087274030) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388872717) (lf 1130493676355878932) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368016167116) (lf 1062926485121794060) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11216124835161333678124) (lf 116560447045686) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 123709622509769) (lf 1107976778201088038) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041811574325428) (lf 1153030366324899862) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675923) (lf 7822284265248361283614) (lf 1543675923) (lf 1543675923)) (node (lf 2056383) (lf 131955757547606) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 130852286480464) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3187075) (lf 129749620490288) (lf 3187075) (lf 3187075))) (node (node (lf 253979) (lf 8265042159511796252716) (lf 253979) (lf 253979)) (node (lf 1468229559387742214) (lf 1130493675819008012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282160193960349040712) (lf 972852292208689160) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440961) (lf 140753326932048) (lf 3440961) (lf 3440961))) (node (node (lf 100617059360903) (lf 117659421818926) (lf 100617059360903) (lf 100617059360903)) (node (lf 1513271053890756684) (lf 1071941933398343700) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192090799) (lf 140747018207246) (lf 132507192090799) (lf 132507192090799)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 7526983236581629083676) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 105565196386356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 134704470319253) (lf 1071941933532561430) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129722695729) (lf 675621312529612820) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7453250302387237781643) (lf 9298113862040845713436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322573461) (lf 1572928) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 135250333057072) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 972867685371740196) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117110136283283) (lf 9371900839435329765406) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559197) (lf 9298239994716249522262) (lf 12953559197) (lf 12953559197)) (node (lf 1990887) (lf 1130537662458789992) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 118753162035268) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 123156845821996) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 140754333827084) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234301610) (lf 1107960283043332104) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 6641611578635998052380) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 139650057355316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103367511432038939215151126) (lf 1044925283906158628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913395) (lf 972858889278619668) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472325) (lf 94568603549726) (lf 13758472325) (lf 13758472325)) (node (lf 100617327796375) (lf 116561655005256) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 134150821412932) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 1044926379994939430) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5838921751) (lf 7895990184446622285868) (lf 5838921751) (lf 5838921751)) (node (lf 8523341871) (lf 1130494775062216712) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 7969633025762309292040) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 140753461166148) (lf 3195173) (lf 3195173))) (node (node (lf 1315106070263595045) (lf 7896026214343152943150) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 127556839325832) (lf 137998239399950) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639725) (lf 76971183046668) (lf 139104127639725) (lf 139104127639725)) (lf 3309923))) (node (node (node (lf 4764917767) (lf 7379517370382741323804) (lf 4764917767) (lf 4764917767)) (node (lf 855780147877691534) (lf 105565330604086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 91269867634726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664576213) (lf 747680006884605974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222795) (lf 98966650126366) (lf 11745222795) (lf 11745222795)) (node (lf 516157) (lf 8855401037858544992332) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1098987171132375110) (lf 8523604055) (lf 8523604055)) (node (lf 141304358904033) (lf 5369266224) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 188437) (lf 7822239236948668891180) (lf 188437) (lf 188437)) (node (lf 140750441922748) (lf 1098963530357309448) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 1153003977105915912) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 1062968266563715152) (lf 3211569) (lf 3211569))) (node (node (lf 30239724199943) (lf 112161863598126) (lf 30239724199943) (lf 30239724199943)) (node (lf 129757137707210) (lf 137998641790996) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298226494919463764140) (lf 1153040261258608652) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3482023))) (node (node (node (lf 1122439) (lf 7822320292945868685340) (lf 1122439) (lf 1122439)) (node (lf 11289920813158069854226) (lf 117659958689846) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123159866687700) (lf 10402431024) (lf 123159866687700) (lf 123159866687700)) (node (lf 65428660084791) (lf 1153040261929697302) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12013707411) (lf 9298023791147809767454) (lf 12013707411) (lf 12013707411)) (node (lf 1400987) (lf 1835104) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 135250333057104) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293443) (lf 17180524592) (lf 3293443) (lf 3293443))) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 126458200129735) (lf 85221546950668) (lf 126458200129735) (lf 126458200129735)) (node (lf 132506789404873) (lf 972852292208853000) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 1153049062452035672) (lf 3178821) (lf 3178821))) (node (node (lf 15637733541) (lf 138550143057966) (lf 15637733541) (lf 15637733541)) (node (lf 12470512451469814947858) (lf 1130493676490096662) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 140203773485231) (lf 1044913185855406094) (lf 140203773485231) (lf 140203773485231)) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 8855148809891132719132) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269854716114) (lf 140747891458070) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13577312605488510795824) (lf 1153003977911222292) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 42333143932933) (lf 9298122869240100470812) (lf 42333143932933) (lf 42333143932933)) (node (lf 846776247694688404) (lf 9298113881832055013440) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056395) (lf 108862053597252) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 1098968476817162276) (lf 2072827) (lf 2072827))) (node (node (lf 117110136283269) (lf 9371909846634584522782) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 131956428636256) (lf 16980091061) (lf 16980091061)) (node (lf 7315726437) (lf 1071986464089030764) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 134148203872324) (lf 3244303) (lf 3244303))) (node (node (lf 12953313437) (lf 139649520484396) (lf 12953313437) (lf 12953313437)) (node (lf 48933166948361) (lf 1130485979371716622) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930637) (lf 8781623031379431981064) (lf 68727060930637) (lf 68727060930637)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 7895990175650529263644) (lf 11074117765) (lf 11074117765)) (node (lf 26941189316623) (lf 8855401024664405458996) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 1071946881670430756) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662547) (lf 891794095449096212) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049477) (lf 9297933719155262193694) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505322647) (lf 139651399532616) (lf 135802505322647) (lf 135802505322647)) (node (lf 16980386013) (lf 17181139012) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544902398014) (lf 972868784883367974) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118209782145171) (lf 6715425585324827770924) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114341567) (lf 137997836648456) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 666607516205088776) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 1062958370958999622) (lf 3326245) (lf 3326245))) (node (node (lf 12148121765) (lf 9371765740242601426990) (lf 12148121765) (lf 12148121765)) (node (lf 15772262603) (lf 1062934733740933134) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823917) (lf 972854491232108556) (lf 132507057823917) (lf 132507057823917)) (lf 3228009))) (node (node (node (lf 11208302727) (lf 100066027552796) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 7896125297933001785398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510288983) (lf 1044926383417786406) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 140747555078166) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911367) (lf 9297969747952281223198) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564861) (lf 131955086458956) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 140750777180230) (lf 17114603743) (lf 17114603743)) (node (lf 141304224555201) (lf 130849266237488) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 729111) (lf 9297978762848117375020) (lf 729111) (lf 729111)) (node (lf 11953940565911115726917) (lf 140747891343368) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16040911047) (lf 1153011673687425032) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 140751984590928) (lf 3359035) (lf 3359035))) (node (node (lf 1324114369164140550) (lf 131953073193006) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1062970472097464460) (lf 1130512368053829652) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 675618014800035854) (lf 69826572574767) (lf 69826572574767)) (lf 3277173))) (node (node (node (lf 13490004101) (lf 8855355975473992138780) (lf 13490004101) (lf 13490004101)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 10402529328) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 1153051257046138902) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7748434236364146507923) (lf 8855355976573503766558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 2064508) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 1130531064315183192) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 140753058463792) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020038606868) (lf 116559775957036) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 126458200121478) (lf 85221547048972) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175145189) (lf 140746615717896) (lf 16175145189) (lf 16175145189)) (node (lf 3342661) (lf 1153056759033544792) (lf 3342661) (lf 3342661))) (node (node (lf 15570616484) (lf 7527091336166825705524) (lf 15570616484) (lf 15570616484)) (node (lf 16309215443) (lf 137998776008726) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 1153030365788028942) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 6420241642551826022428) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 8855355988668131672116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1098999269653364884) (lf 137999715532836) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363561) (lf 747678907372978196) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887797121270128132100) (lf 139648446742556) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 9371909865326282195008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 118757658394692) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 1153040262869221412) (lf 2072701) (lf 2072701))) (node (node (lf 954862087049461892) (lf 138549069316126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 10402881584) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1108015258960576620) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1062968266563715140) (lf 3473693) (lf 3473693))) (node (node (lf 15101075615) (lf 7896017207143898185774) (lf 15101075615) (lf 15101075615)) (node (lf 57729796874249) (lf 1130494775464869902) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792429613) (lf 9076861008551869251592) (lf 68726792429613) (lf 68726792429613)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 9371729701549977747484) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 9298239976024551850036) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804250415255) (lf 140748495478820) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 140747421122580) (lf 16309182643) (lf 16309182643))) (node (node (lf 7527046286980775231620) (lf 7822203200455068467230) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974220161174) (lf 131954818023496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 972886381565771846) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106334) (lf 140748629082150) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145159) (lf 98967589650476) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819226783) (lf 137997836746760) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 8707529810309797806088) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 140750776565830) (lf 3260711) (lf 3260711))) (node (node (lf 15369412773) (lf 105564793733166) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 1130538755930636302) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7969885229540465754124) (lf 139104127590605) (lf 139104127590605)) (lf 3244397))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (node (lf 62126769446959) (lf 1490998) (lf 62126769446959) (lf 62126769446959)) (node (lf 5973385289) (lf 1071947981182058534) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980596) (lf 1062931982679834646) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171593) (lf 7822239229252087496734) (lf 1171593) (lf 1171593)) (node (lf 2056381) (lf 131955623329876) (lf 2056381) (lf 2056381)) (node (lf 1144037465621446814) (lf 127553751547984) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1157564759124213952) (lf 1062958370958917680) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 729097) (lf 8855301941074556616748) (lf 729097) (lf 729097)) (node (lf 11953940565911115702276) (lf 1130484879725854732) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15503777959) (lf 1153012773199069192) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 140753058463824) (lf 3522875) (lf 3522875))) (node (node (lf 15503581351) (lf 8855392014166615818286) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192781) (lf 1044920335634071572) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503521126143666995246) (lf 7969741115451901263886) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3252619))) (node (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (node (lf 3557187621) (lf 112163071557696) (lf 3557187621) (lf 3557187621)) (node (lf 1827037) (lf 127553751547952) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 90165322580004) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46731190509587) (lf 117658348077086) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 1130537661385048152) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 140753998102576) (lf 3482023) (lf 3482023))) (node (node (lf 121506572181645) (lf 138550008840236) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 1130531059214909452) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 8707754990291166740488) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 9076870070726705397868) (lf 3293511) (lf 3293511))) (node (node (lf 1400875) (lf 8855256909476329340980) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1130512368188047382) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1071934784022380558) (lf 1974385) (lf 1974385)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p32897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19bc73d90cd0aa60ae421f81eb0d1608cc35a8e7f1d361aec74a85810c0a150c2ee466f808a4374036870b0f321d0438687610f02152c86c8e99214e075c72482a31d32152c61487070e1a1c2c3f487610f321eac3c0874106ca075c0ea84230cde08cc0a285050afe160474a854d0bee17f430f834309ba1b0a86cc54b008a437c38590d90f320a8c3a081d6a1b3153c2a5870b21b21e648738e7ea1c3075c8708738a1cf1d040ea82391d2a187c74d50e5846e0752871c1db0bf143662a587070e1a1c2c3f487610f321eac3c0874106ca0754211823321b21a32870c7e70e0a437e03690dd803e3a0a86dc77f2196075286cc5110c5a17dc28285811d29435e0bd90d5806a40e2869c547084a0d92868c4f908e542a68548742a18f431c237477b9fa61dea867c063219b054c72450cb8f321d02864c48b079d431e27c8e9aa0e3155435d9071218b14442fa50c38aaa1a44860c5110bf942fe2b490bd86c642ee82687b2a17308e40ea50b78b9242d6288865ca1671494200835ca163057c747417d82fa1982226c6890bde144a225c44b09121132857c0651fe542b61f88448a157100c1ae5093855a424a854c7610f761592853c54708560d92852c7990e150b0e2ad805906e90b0616082e10585428e32e82750ba1428615481d720ae15aa84fc23703aa031484ec73d21371f7c38b5099887a0dd284bc00d0012050284ac0090285424e29f804d03ad0a8602f8372853b0a8416c829ca123059c34a84cb06621adc7c98188a11f10ec1b7508da11a28441838938a11b0bf417b82f912910526242847f067a1b0a0a2c14900220512333c323099a40a2330c0ed02311746333850b0cc117362e885090b99422e25a83d88e931f3c3a450898a7a15a2843c6350cbd421619c82baa10703b40a150818ec21eea83fc28f023141f6011821b036141ee076811ea0f3045414d50778b06173a347c6990d2e1b7a345c68b0a1e1a3a83acee71dd2180477250738aba07aa400c3351fd11d7e40082d50eda1d7a838c5550d761a22837c6890d0e0ae4223506d87e619023e9c7e90fa541ae10280148ef301143bc50698552075a833c54b06c5419602883648faf1f143eb506384e20bd2830c5590a25417e2fd8704886b03d421a83fa8e5f01b4397905d8fd21c1a82dc7b70ea31f7c3a850598ace075482bc5fb0f6541563f3874ca0a741343c1477986c601b43bc87e70e0941461cf83851675413e101824e8f1b1f943c647ed8a261a6c31d849a8def1fb437b879d09d11a8617e86a0a09b1f9c3bc504b890e12641e846a18d261a82824c24f0bed411e2a6857ca0831a6c82050458a360e441ad50438e261cc2820c637093540fe141851d004e06ca81ec51b072a15a281dc6590d5d40e6076811aa06f13741a186c4a05340a4274503589760f42819c69909b21a0c361503182ce0ca40958188a01f0c84807502f8caa193c289502d860e1684352502b89d640a61a587a30f4a1da23e5c4ad0b2e1f2a813c3370d89409621786fb0e511ac626086b082471a5c35786b10c6a14c4289411d823a003409146eb800e1bac374501f80c6407a811c4eb0d7240867c8879a8e331f9438c501f8886156c1bb501d86821b1a80dc6090a7215aa80cc51d0361405e19e86c0a02b10ec1ba4ffd80023ff2809c27905e9404613882bca01f0bf41a54ffb82d23fea806c0ed028d1b1e34c86c697770fc424d47d98406089a3e1c7e70f851bc637887d897732eec5dc849aa017401c3da50098f321dd2803c7e90e5d401631a868ca00715441b9500181de0bd27ffc0ed0e6f00e414a811e8deb1bd439b408f82de023a7fec51b0ad23f1c1ae4ffb89360b7c0c04fed83720052392cfed0e493fe62e982549fef160c2f94ff58d3207ac2ac855d0d8d3fce2af83729fe303cc0a04fef81da05027f6c7fb0f353fae089810d00293fa610182549fcf12ec20c47938f2613aa7f2c55f06ed3f8e2af81ea9fc3080c2dd822c9fbf0fc420f4fdd8ee61c4e3ef87128f7f1f7c3df4fdb8c6a19727ecc4b507a13f5e25b83171fab1a5c3584fd38fd21dc27e8c0010a4216941ad87bf0fbe1dca3c7c7fb0f1d3f3e38e879c8e8f1fbc3a347939f321e723c8c7a50f251bee37d87909f9b1dd43cc87349f970c347da46c18d321b027e4c0010a360d6c2b48fc78ee21fa43da4fc58b0617223e4c7c90c2d3f0e2aa8fbb0d113f0610182509f7f153c2be4fbd8a0e1a227ddc50f0a2217ca7dcc5070a1217ca3fcc7010fe91f3604885911f691f263fc87fb0f911bfe37f87cc9f4f0c147d34fb79f221faa12cc2c505d209627dac20304593ece1dc849a9f631a5c18d85c50d651ea634987a89f5f1d9438ec7ef0e393eb60db8313044d3eae1f6842e9f5303e4321841a9f4f12c42cc86a49f4b09c47d1c20306260bd27d0c165096205da7cfcf990ec91ea625886a28ed71cb42fdc7e70e7117e62fc850d0bf51c0e381876a8dcf1b9c3d485048e971f3c3a54f9d81da00527cdc3f108351f2e30b86a50f963e663f787ec9f2f1d8c7cac7fb0e493e4e3ff872b8f4a1caa7c8c7fb0ff13e3e048822c9f1b0c4c1144f8b86961fe43fd87628e43133448147018e021c827c4c165094a0bec0bb4f8782ce1334191818889df0edc1e744ed9f0e2bc223bc4ef08ee13b27c3c3df15893e162c782ef0935) (ReplayFast.packedGroup 6 0x1c32377c7990ddd1dfe3cc877e8ddb1f3c376402d8fca00b23aac7ef0ea91bf63f786fc88fb1fec23e46f98f8a1be23c3c7c50fc11d763ef878684df1fa413747118fd21c421f7c7e707dd1b963f386e48a0b1ec4282475b8f5e14123acc7ad0a0911f63ca847c8eab1e5c23e43ef8f120fba16ac75d05a91d4e3ad82d48dfb1d6416a426f8ea609ba37cc75504dd00b637c802c8ddb1bf401640078dda001a372c6e5000d1bbe37780068de71bcc00350338d4e14c485b50278a22172280fc04b22253f8e02890c69f631a6c8364e998a4641f274ac05120cd1ac634b86b09d1f1a6481340f782da03da320c69b0c811afe34c86be8d871a6436146c58d321b120c0c1690301163e34e858e8d5f1a5c35746ad8d2e1ab2355c6970d55064e0b581928d671a5c35947a986121ea238bc55b0e2d3a1e19e90329d071a6481b4e7b80ca3f8a6edc4c11f611eee17482e3057908c61188e87227e012c3dd4743849a17e2149c3f1088908c6885823100f644ba0bec29302f91136317864c84631d0c73d844d22163a0c28d83790a7e08c480f8e992266012482a47439cf6442c118805506e20dcc21e85571d1e3a543a187bba26e376a3a1c44d0a7e012412181d50e861d843dd903c9cff0e5489a4e4989fe177a118d10b1c92450402b823101be376c0238ff3227d08c672481571d1e442c1bc83a51cfe013c743422b84560b6c1185141889a44e62b181f6a25f157c86c910aa0b300a48974e7fa21644fc226913905863a6429d91471d2a450473d90591cfd451e1d2914580b2450e2ab8372a2830e9402c8ff285870e9421d82c2856f160c2e3418f856e063c0a04fa586723e9289fc44d1d0e44fc22691391d0e14f485f513f86fe3a0a81ed03d1d0544ee076913aa27b09f408f513b8572051a89cc44d0a363a0a89bc0df221544962aa9124a0b308e43049058a26b00a481e8fc7225d44ce83490570ad142ee85d8566a2630ed41b9508f8ab6423a3c5c7ef0f1544be28d90aaa25b410424d80f507f543168628686a257090c0ea51298a7e4402893d1130486436a892c6bb0d0d448e03082b920e543b629890eca24305ec08c511f884e0d9288ec53f21c9446e02f8376a233146c29c86090acd445e2c191158d7617ca885c44d21f3158c0fe50e18f721c2e3cc870b00d93f960328fe4a1bf3f1c84450818e1a42042b350dda1021c32867c60f0acd42663a185050ec21ec2748c06321311036206849a9aa71544867471780c6110c1ba441b8976106a226c7171d22154422683791aa6436602c8372a19f0de41b94d539aa61c5c86790d88f57010c2a487aaa1b31c5c226837920063a42811c4cb20451ef63f487bc8e2b1f9c38a50cd843214841e590e08e731ce413250b18026036238bc7171d0d1f1e2ef87430ec21f1a6d4c18d02851c5e86690b11aa639ec73f854b00a243646ed823703aa1cf43ef8717018e01fc6d450d9a162037c6a950b1a1621132866ce91089a07c46a990b187023a0a3abc4f908e919be3fd875705a91136748844d0cde017c6ed80591aa6018c72480651cf600f487c8e7f0746154486f870b0f321d048728549211e3a62337c66f089936a60708da88f0301b42a5870d0e161d843cc87810e820d9409790c69c3318d4343466f80de19ba3b8c427221519be6a98e87216200f400490cd00c239ec0ac8e190a96437403690d90e0e1c2c74c87e90f3210fc3b887410cde431c81c846f054606640a247e38a56160c30d85ca8cdf1f8c33751138a860d8a888c5110bed442e2a5910b0dd30a9c863444d889a354c74886e9221f15441d38372a21b076484e80c68f5741a431786770f561d0a210c41508e9107620e8481084143fe02890fe8dd311346a98e911d0e07c473d86e91cfd442e80a83648dd3442c72480e10dd236a2885c54b00a20a9c863874301c2037c3b08da91bb61e0403f909f025a0d92884c363220f031c84d877ca20b14242fb51038922122c22246e9a0aa152c028823700fe075484f873b0e86060c3f487610dd21e041b284232106050c70c80e50042001a82ac0df1bb51ce682a8738a2030a9c0eb47e3882a1f8a87fd0d3202a41a233ac62f0ce943862c085a4a13315441d19098a1970ab485390c7202b432c3bf46398a9e0e8c80a444d9d2218e422650d980860aa48704639a1b243fa15ac63905e90ac615882b505e943fe74390dd21fb13f43bc50fb831a420a74bc61b21e11f8e74b85251d051eae3b087e28eeb1fa43d585048de31bc43ba47db8fce1f6a87cc1551d1d43de00980be889b3a4486c844ca1eb010c834c54920d13a6e00f835c889b113474d8e7aa1e3160c2fb50ef8c3615342fb4e9b9d0e43742eec54b0ef111368588e91089a1772614c5470ef11136743804521ba01b438687610f021c1c3f487711d3643742a9852b185243bc0f58e8306ba0ff42268e97080a38640a990f11c91113631a90ed0d1a1a24226843906821b12879d0b50b8d43c621f900ca1df0ae486650ed8c6a1a9c32e45dd9d2243642ee50eb8e3a1c9a874c20b05e9417682e8770a1cf007c85950d9a1623a4e2a883a306e517767498e911d0e177485850c78a96075a2eec04521ba01b438687610f02177474dce990a8e0d94211804521ba01b438387e90ee2431c337c3fd06ba3a0a2eec04521ba01b438687610f8e)) (q (ReplayFast.packedGroup 6 0x401c2fd904d0f860884764855304d23d241f480050bc217fc0f78ea10102031c7c04269a2e6407a110c5450f49031e14291a4810314b42be40059df23dfc68f8d1d04763f746cf91b1007e46bc38387050f861c243a887150006031c002808104420fa42fd85d521ca46347644221a00e099413485e105f20d2426986b70ffa1ffc3a386fd0e56088413f818903660a94280826e87d33f746cf803f1df246bc3828f7f04761c243ae87510f860de47b2860b07d209a427083471f06178435a857b0dc117862f085030bc546c67ee8d9f1df23dfc11d803f003201fc8d787050e2a031a8d7cfdd1b3e01b40af81531ee639d4748916f1e9146b60a98e74a357018c80151a9877e469e294835aa32b151400c9194a34b149c0d950c58a5243128d1c54300321de28d0c3b70b1d467e13882bea33b1ddc386806ca3373f740ac8d9ea3330564722519780be400a8cac243232701b482f81d4a323150c3bc518f9fba367c748815f1ee546360329002a2ef3f740a98d9ea2e73f746cf916f870e3d9289ec613070a159a387c6e50e1e027a85dd0bb06c544ce1ad8fc70acd42fe02491329fbb3f748b78ec9217e3de41d4913d0a9645ca89ed1772279460e0118215036145de8bb8ea122f714a47955177a17e07cc7bc513da17e3de48b78ec9227a39d4880873b200e460c7958ef91fba00ac8ba81b30362391413e8285042a3e046e88415228144f685f8f791df245bc7648fdd1d223d2402880df1c12439439d90071e5607cc7509175005639140d9803101da09f4142913ca2eb00a414181b2a203013488050bf9df245bc7648fdd0a7e42fc7a48059074a45dc8bd85650f6617ec8ba804d1cea462e21e910aa2f7146c79551758a7e075411c9174a17f3cac8b78ec900a214fc28d837f217d45be7ee81f11ef245bc1d28f491e56146c8c5516f83e23de48b78fdd03da3a848c6828505063e047228031082a3cac08f80ed1cea463c8bd8f48a31f0dfc0279164a2f73cac02b8ef903e23de48bb8f65072215ac3da8fd320da45ea8c6c1f11ef207b4750851d00ae46328b7d16f03e23de28b7cf2b04fa45bc0f68ea0a2df146c02b900b22de463a8c6d18d231f3fcc7a4518d9d4207c47bc918d070a3d928c6c53d21121ed43d99007209a06cc0008362a01700ac1bf81b3201642228b7cfdd06f20e947a48f2b211200ac8b787b4a31714f41bc90891eca3cac3d990df209a374406d8e0900960d8a8c4c27106720afa82dc26520b615aa8c3c47f089146161898fb4a30302d41e94fdd9fba3a847b981f31ef246041cd8f64a3033be48c2805900f63f7475081f31ef245dc0f68ec90ad61ecc2fd909f230146167ee8ea11ee63d248c28f79071207b47649181207a3be28c2cfdd230707cc750518181be38228bfd0070f6a159a8bec7b90ad53f76795802b0a523dcc77c80df01c238247b28dd1071e08541e3807f1fb945ee0708dd0a15700ac29490ab050645e63bb86f5036545de3049174a24f1534893510f80b2443a8bad1431efd45ce7a4917180b2400a8b7d007036544f67c08415023d415e015835d03660ff489e43d98a7e415a1e9c3d309060f62816c6bb205941662a58051047241628aac02922a9437e28d90df20d942de126855903d5104e85b906c881b104c206511f809e447a8b6c55d057240128b5c7b50ad5088e11185870109177e199834e89ff13fc2ef51078096407c11d9106a2d309c414b40cb859609a2064c20b0a25000e06580030191459e2148676a28f41348a345df8476177a8b2c53d0a3642fa8b1c50d0b8d45862c58085810a083a81dc5552075457e1f2856d20d93f7604f8fdd06b5457622b8b0ca2b713840d35159882e047a8abc3c5208945562018358a2a70cf417a5151896e1aaa8a7c71d1f11453602a9082a297155c1bb5129809a44a28a4c4b3083140f6024903ca28f1ecc83f5057a13e184c82b514182f6047289fc4b5079d44ee08780f6a26f14642b4506d804a41b289ac52506b944ce03f9132a21b152c11b910c800f001c0635133846e3e9a897c77f025a0d9a893c61f0af944962a78e18800f426c003511d8832444e24883d0884f109c558456d8eba1dca2b5c56d09fa15aa885c05906e1436e02c87faa19f13740c950cd8772023a865cc25184e126a12cc33904b1431e3778740a18b0f1c1ad50b79f8e41fa82bd05720fd428629e8362a13f012488e509d8a7e075283fc51b0acd41f62ab8374a0df14f4309836320a60fa280ace95202a3f8a836c3c7208910962128abca0cf0b2c53d5059a1b63a5282ac5190ad902860508014a07b3a542a5823721b540ee7dd8686a06f3ee4823502d9f7644927d3c0c7213a07527c2c6070486275a3e3c5810f8d1fee2a883748fdf157483747e98092427a3f3c53f21411f2e34987ca8fcb145c86747e18a7e44ca3efc55521891f3e2a191268ee301443b847c58d3a3e123d8c06122751ebe01f911c8f570aa43d547ad8c0a43323d2c04321c91e8e02890ca8dd30144374479981de41fa3cbc69320591e5634b903a82ef05940bb418582ce06120c5c167031505e60b2817882e705940b9417582ca05d20c4c1670311061e0b381868d6f1a5435b47898d263e9a351c6930d451a9634986a48d731a5435c476d872a4162391c76d0e451d863d287a28de71d84379470d8ec2) (ReplayFast.packedGroup 6 0x464a91bc56303f548ce9198b6f078a2dda91ac15f16f548ce1e583c9193548c60b6816f002948be10b8b64a45b00cc01c8b2102b22d72915c12d030d1e5625e83170f2948a60ee81df06ed489e04d81788b5316a42da8512a44b1a742c4849a827712947ee4135826a04ec00a522389961a540b284a50ea94886225844f07e211d290fc3f108ca1062900c295240148761048254a43716cc2d38512a433194432b8512953f13242658a9ea42f143c2838662a42b0ed41d6855106ed484e3928476a42315bc1b483aaa41f02e40c0520d8922122c224520b8316482639284e8a40f3c446c383811e6948160ed8252a4070c74357440987da115420451df898a477a8ffc2f904b647fa900c5350395095e26c86c284a7095c1718252a3ff080410f51fd83b60b028fdc6cf23e717b48f942c794320b1c52951f98672076c8fbc7bb04a147d629781caa3e70d0436251e9896e47a28f8c3f901ed47761888fd48fe347743f851ef8bae47b619884d30d7147ae26c8e8ea33703e48cd51e98dae3f528f3c4ad0d49479631d83fa8f9309743e44ff981823fe28f1c2db05ae0b640ed82510d760af28f0c5350a661aca8efc31d1fa91e5e2568796a3bb1e3420451db83ce42128ecc5b70b56144a8ebc3250d6d1e4618186490d4510be3c8842ea3ab06dc1398296a3a712dc18d84d70d960cf47ea86c30d8a16bc8db518f8636463a8e5c0ad239547460db8296a39f154c2be51cd8bae1ae28e5c0a3002947260db81f4a38f09c414d51c589160f528e1c6692383049416051bf83c20aea8decf9f0d4946ee24883d4a31f12dc8c751b98bda0d04128805d04a946de2aa8122a36b3e4435c518f8da6463a8d9c3090962164435251b1836e46b48d7c6a7045146b60db8298a34b0fc4223519b8c860a6a8ccc05d00291f262eb87c8a31f16ec7ea518d8fea1d84272517f8b7a02d4116517d80c63fba3e4c7c90d7145ee19886b71f26062a8bbc5550d0d45ce2ad836ea1b741043314fdd820205da7bcc22d011a16341de4f4985d208a24e3c9df06a2271a795cabf08be2c0a77cc33504a93b26205849a9d4319cc35b4e4581a609523c8c7910ffd37462ad90d89b530ef424d4d9f844e347e10385c68e9710542e845d5824a19a415f434983b6093a13fc06306e109b6294918284830e9c86d42218056031c7e690b282ff00d4090816902fe126a002cd1f1df2088438390071fa6466c72280ed04da090400283490e963f746cf8e751ba200d48be426da2f60012110c24106923de2002cea1000a09fc1368e091e9208840f78ec90a960d243a58fdd1b3e3cac1c085d51b521c1289ac05b1f3943ee2a581d484db09b477c4f798e961752136cfdd1b3e1d2c1bc8f2b003e09b475085291cea44d46e84e758e5e460a136cf2b04da3d247ee8d9f003e08841bc874b04fe07bc2ea8ec90e0a152c6d4c5fb209a44040ea81d706ca39d411982a3084636a23a5c2211fba367c02080451cea463c7a442219fba367c11080450e950886110874b84da3d22110cfdd1b3e08847ee8d9f1ef20e3429e85d50e0a17ec826874b06c942de02e90b6a163105439b4da9831a016c858814a8ea7016c6d4474b884609fc7ee8d9f0e9645dc73a815921f639123a5c27f00ba016c7648e75025e3f8a37ec01d0e5e42ea193c04100d909b613f805f0dfa0012122c53f008642740eb826d064e09143a58752a2df14fc28e86130acd44d606e827e9ecb135c3614e0980be450a37ec55706ee45bc37e4405880a44d23a2c70b0e8109fe1208fdd1b3e382401f8f2b003e01b43838fd322e6347c13f84fd06ba0d6c1fe90d71ba20f1c7b2427f84823f746cf8e09007e3cac00f806d0e0a17ec13f8ec921ca3be2120cfdd1b3e3cac1c98f64847b147400e853f007e1c1c38290070bf640640d987af213a075c13682ff047a09043378745043d44462879110a2e73f748cc8d9e9f030a0c0d6477b8ef63a527b9c43d06ed09fe7ee8d9f235a3f746cf8ef922e63a8400e827f1ef2382401f91af0e0e401c0638f8102be05647b98e45082a3cac86b8529230637428becf2b20af14a482b517384fe07bc7bc427f9fba00142ac827f1e9201942b1837706e60ed48b7c43d1a3d09fe795853d1fba367c1c6827ea17714748c150b980da42948be50818ea209927c1c53d071a00742f1c51d0bc53dfe2c5820e9a3f45dc73a4d1d8a22142433144378a3a14e4304917f23050fa600c803f00d9001621b83e91ba23dfc0028f790a723d9430384131e551bf67b98fdd02be367a2f1d08100d910de0028f791fba178c6cf4431886e10c424d43e9800a3de47ee8d9f07d2178e1cf8f648bc30efc1ad45d59fba01b46cf44ff806a05ec86b866107fa09f48bc835c87d30d247ee8d9f01ba382401f806d01ba38247bf80051ef214e438290a50f861ee477c860909fe159a1a4cfdd0442367a152c5390c0e42ea002cfdd1b3e00147a4916f1e563dfc0028f490a863f746cf827f803e1de2002cfdd1b3e0014020918f1ce900167b28fdd1b3e09fc110800484ff3f746cf83931e55001677c8f7f1eca3f746cf806d0e0e1c147e985fb04de3b2413f80051ba109fe79590c503de3a82137c5452171001606e80051c1109a62118376800b3f746cf80050443007c79540059fba367c77c8f7f047600fc8d787070e0a))) (q (q (ReplayFast.packedGroup 6 0x2d2a564c58320c10c9e6698cd721da333a03cc07915920c9c63f80791f9248c4019803118de30748558bcc9f930e6c63b4b6b8a7615a203cc32718fe01e4637839118ed052e0b6816b087a050a03cc32718fe48c4917801716d612640b48487029600cc0188c6f183a2f3463b83d120da0f1c3bb86f50366040403c886a82970c9c63f9231002e31ec5b58b3102963f24036522f8a3631ba916c1c3044d3f263838fd318de41b463b414b82da05ac0228043008231cc6218bf5087a052c15c8c6f18ee323c1e3853b1f910c9e0b6816f064e005290fd04b0b9515fe2bf86e6a32b094406c505b8a1a173a564c15f16610c9e19380751662057c63d432798de2dac17782e5064e15342a98551190e310c1288c73159201d45984ac980a205bc0b58381232a48e2193cc6f002e18b45b582ef05ba2b2401880391662089c60e8c93190e31dc1c991a3218a31cc3bb8e910e1a0c9c5fa4c938a561264243861b0b060f442e54ac98c5a14ac564861b0b06324c1d4904b0076345e0dc85ca95932f346378b6b190e2b240198b3118ee0e4c8d18d1718e52b26316852b00760ea42be8ac90c59324e295861b0af92b263108c928c5b18b45648c6e8c0318042b24d179d2205345fa4ac98c5a2dac64192311592086c68b8c1c959318b49188ac91a2f00cc01c8b311a0f05645e64ac9890e12641eb862d16d6320c1e585212462005c16e82ef045a2b245988c1d0796148474c873503fa40241ad83790702400c6394ac9983a05a4412801700622f340808169036a1cd48048ac906bd18b691882dd05de08b424c84870c5a2e041eb8ca71a2e2d1c019922f1a0e01dc6638ce3078e0dec4b14d078c5a48c468b8b47006630cc6538b81002e416c90f8d070722338a90fc62d2462345c5a380331866329c5c08017243d416e13687352012416a68bc62d2462329c00b8b811a2e30cc01c8be29a2f09b439a90a51a2e341c90f8cc7008a0e040364d1784da1cd4852839907d201b421b8bb70086345c91d824d18b5487e13687352012354c82dd0c519c52f8e0ac8be29593040c41247ad80fe027a316c2dd05de08b4918862d0f5a1264243807507aa2b2459e4b8d8c3e2d5a564c219079225ba3d6c499090e2c8401983d7245e48cc4b9462d8c5a48c400b87ad20b62dcc2ab8ac916fa183c28b8b8d249a401c1b987b506f215aa5c6c60f0aae005c01c8b5d16de0e6428b8b7722ae3f4c3da856702b614ec1bb8b7b08762e2a564c62d0f5a416c5b985572462126424383d516ee1844916803916de48cc5ae837306ee0e8c90f8b7b08062e3430f8ac8a45b1eb45bb861100d248c400b922f16ca148c916924ca0b71eb4918905b070e2dda82dc017008a01b43838fd3002e416a926d22f03622d92925c04502de05ac06c824d16d249262a59192a48f0f2c1cc835aa45b1cc43a88265046648ec0714b8986f20e7c7048cc292530e1c64d47c182be340a3d6c21924620b74177822d0932121c3d687c100720f5c4b983cb12511f0603481f48f7f46741ad47ad8c5a18e4384c16f02d6093406c463980d2038a316c62d046648c431c80170e1218143d68b2100662dbc9178b650a4209940d890070e9d1eb6302821904ca1d3c3de90070f5a3a6459a803318411c2603a8b4a8c7318b41199231002e1c2491786390a4606c4398875104ca18143088ce68e130bbc172862d04a2095491880390466005c3df87c10c0a1c245c4821904ca1d3c3de87ad12512e265b7838117111c26302806d0e0e1c247e9875104ca086482dcb6f0a4248cc1ad47c184662e14655821903de342c307839920b51efe3df8041008a05b40b592410f82050c916924382b22f52916c0410f8210f40ac8fd182be2f723e0c6050b022d845fc821907963f423dfc04506f22e243e087bf19952e261bc87bf16e51f06302821904ca1d3c3de87ad192e1efe2af82a08c7348bc5b28c370c0a09943a787bd0f5a3082316c7c1248a18b459582dd05de08b4918922d0c0a48bc0b7816b03fa1efc3848751248618e23e2c4cd24151efe00b8499091e121c24a87bf00da0114020815f21962fb47488c2a8f7f057c0a98c2b17da3a446108381184918e606c8b988c5b18b416e82ef045a48c43e0922d0b0248bc30285231d321cc43df85a507921d44921816f02d603645d6462da48a0b74177822d24621f04916922f090e123c24c84950f8a005c5b28b210a4606c439685fb0c5a2da4021826e8c5b16043028b650a46005c0d890070f6a1cb416e82eb248e2df42a986390dce18b4289852d0aee2e2414c8285128918e62a0854317162dcc31c9234a48f14e42b3839916dd491603a9230a48708ec132522da45e30dc2918b851d321cd4804922ca48305645f3523f81b22ee2916cb85002e12640b4848707ae32ac1e5882506b60d7c9168b4b0062040c5f3522d8726339a3e0d23105ba0bbc116849902d2121c01c83d70f8232ac5c28be70796086441281bd020224f23e0c48709320f5c91882dd05de08b401c8033002e06f491687c1166a24a60ac8bd08f8308640b483cb0a421eb44948825127a1f0411c900906b60d7c0848bc9164e07bc1cc8bdea45f48fc9178b80a47f085410c8c32a47b48f411d823718bd48f624c848f090e12545ce8239177148ee0b7816b01b148e606c8ba0a32705bc0b580d90466) (ReplayFast.packedGroup 6 0x2c8403c8215209625ba5b7d19501c528562958a1481ff1e9407f83870726325a50ac61b208d03fe3d280ff16e601145bd8b6f0f8301b43838fd3142903fe03c81210f4a024c316849905de0b74243801901fe06a43e0822707a2325c4b1c7e30e23468c65540ff80f204843d280930c5a126417782dd091e121c24a80ff044e432c8d18bde81ff03fc00c80790c5a04843d280930932121c1e88bb303de312c021806d0e0e1c1438885fb0f5a09bc4b14bb3808a126424383d101fe006403c81210f4a024c316806d23461c1c38887ad12c707bc0b6816f12c63fb43f1496389320bbc24782e5090e12540b7816b04a248fa435c60b07c903fe07f87050bf61c1c03c82150c5a04843d2809310d62ecc4b14bdf992630da5d9d1a31fa6084400c8499090e0f443f18cab142b43f41ad4963842a084424c8487184a0f443f18ccb04de07bc625486b8f4a21aa07fc079042a1e9407f886b808a30949188039248503fe00c806c812712640b68169090e05bc5be8b4319be330c00c8387008a2fb44b18215185e0f441d78ca310d6024c00a803917be03fc383806c81ff3f4c37580ff06b1258e5be8b4319be330c5f68387093205b40b4848702de2ecc61783d1075e21ac4b180150072070c5ef8101142930ae82e835897672fb40228387003205bc0b591a300da39d4685870709fa1c443d68bb3232603641268c5697db0f1c65147a580f204843d28b43194605bc0b68015002e2df466f87c1185e00e45b2c15917bd1f061c98c3e8f4b1e9431682ef05ba14ac3e085830c3607bc113921e939b273464f839319b527361cb839d19351f063169003074627345b286210f812d964e69003074648d44e6900307462d940af8cda96cb273480183a30932121c1e887a516ca01e417782dd078e057c67d860b03de089c615821512e1273624c848707a218b403c8b21167a2d2c59a860b078e2b5c4e1c62116ad1e963d28d530f4a126424389c307a233ca4e1cbed165a2cf43d2807905de0b941288b4b0472182c59e8b210932121c1e88b35078e270c2bd89cc98a7056c6294bed80f21e94316852b09320bbc0b682dd090e05bc5f68b690086348c1e88b7b00da1c142fd826f19d62e127c1c06d20be09ba691cbed16ee0e4c5b74bed8f4a354c5f64bd982b22f6268bcc4f0726311a679c62d0a560bbc0b682dd02de33aa5f6c0790f4a18b4295849905de05b416e848702de0f445f68ceb8b06186c2e58cb79fda089a5f6c01902da05bc5f68015007232dc021806d0e0e1c147e985fb04de339c6558be7078e45547498cfa996f2fb40b7816d002a00e45e4814d02b62fc47488c5297db00645f68c4f188e306c61fc26d1f9a43125f6c019008601b43838705200e17ec1378c3704da32aa3d2c12100f22df45a18cdf18ae328c0218019078e0e4c03687070e0a3f4c2fd835b09fa1e940ea8bed176530f65b48c5f1896441c5ce4bdd84a248ea5bdc019003e2dba5b2c15f193d027e821809e96bb15342f9446b96720dfc59a4121824210de21b8b3d07222cd221bc399073e326a1f4c51b0ad1048603c923302420fa45bd8b770c2649345ae8b650a3a007492790a50f72159c29b853b222a30f21f4c079246604842b1801921f20fa421b83af0c26336c65d8c9b19e614f4022851b09f201b438387051fa641341ae8fc907fa108c23543e98932121c0b7816d21f20f44316853307d200545ee85831a2d2fb6119923a97bb126424390f907a201e491983e90242158c5ee861317da327c1da83c715592fb603c8121246643e45ee8613196d2f7666d8ce71936182461f43e9a46604842ff925107d210dc87c4bb1992e3e0c61044378032158c24c848707a20ebc21b8aab992e1bf629e8778886f006421b8cbb0a7a0114870443782da05a40b783c7082621ac29e8015037a00e450a810117a90fa69198079024249442b1849902da05a4243849502de0fa466d84371856005464f83d1076a00e41e3841917ba21ac0818aaa886f1bf421b8043007e33ec629870917610fa603c8121246649442ff925307d2052c0a98bec87d318b403c9233024249441f485ff196f05b40b78015007230fc5e8814b029a2fe261fcc3f0f6a3f4c92a906d029a052c6004c3fa23241fc29b853b222a348a1f4c5ff24a600642c1861d0aae0fa438390a51fa61ee461f853324aa144c65b906d20fe101429d8ceb0c6a33ba92ac16d02de005401c8bd920da2f421f4c01907d201b4021804102962fc43848b94a4a7085485d86fd0e6200fc020875104ca08cc0a5923b172949462ff8b7b249a2d745b2801d249e42943dc85ff0ad5493e0368041249d2d76926816d02de005401c8b5d029a493e0a58b60a49b2dcc29e804516de007c870d0e120fd3e0e0228f82a20f01fc8835233966a04845a08b2100f22cf43099233082548e630e8555222d48ce29b853b0a7a2d4c59c911588760dda876c61d16ad0486090815f166930f65c58c3d0dfa10dc021803f1a46319c3848bbc824301e4090862c9f9301141b24ccf82da05a43b6c0390235048628d816d02d21db42b48e7f0f6a3f4c803815f16422c9c012826d06ba42cc59583fd169e00e414a81208edb14dc29c853b0eda1ed4667815f0ad6160c5a985ff222a2d5a3b6c16d02de3f4c803876d02be2c84593826d165600e400a4ccf82be)) (q (ReplayFast.packedGroup 6 0x7e41ea82a50b06146437e8001002e007c00d8c970a7a326c3098bb117a208949008caf155742f489b46fd95561bf465d4aab96d22aac383806d008a2df601f80dd17512aae1ea849902d2123c243849502de3f4c8038aab208a0efc05f8211044a406437e90ca96d30f542c180ad015e00dc01a8b690e0e01b4022924296d30f548038b6917a22ec461085ff0a3a06cc2e582890a6232ba5b4d0071fa6146c1ae86fd17aa30945b0c105036514661ea816902de31cc022853d0c7201b438390a51fa6401c3dc85190f0202fc01a922f18de2f342b3835d080a17fc1fe8c8b20662eda3c0c3bf18ee4114637451987aa0844112901918390a960fc81690f020a9437e8ccb192e446428d87b50f723f4c852835d00da0ff40208bfd02b243545ea42a587aa000400b801f003632ac3048c9717622f441129201195e14641528c9a8f0331cc29e8c730ef218e600f8c6e83f301e462d863900ba07e4653878116d2312c8d18c5e8f0301e431c805d03f2316c653878100b6335c29f8079007a01b438285fb213a2d8411c877918e52d8603c805b0f47054c607478180f200f463f8b7d18ae342c00c8f8283f307e41ea858300f218e402d805d18b61e046758b611986315c60387a3170234425b0cc5b0c721e0403c803d16c21d048528b7b00d92d8662d863903f21e0467583d50b0601e402d805d17022d846258bfd2126334a5b0c0790c72016c02e803d16c22e2c00c806d0e0a41345c48613189e30043d18cee97132fd48538c8e8f032e2466f838d197507e61ea858300f218e402d805d18b600f465b81f901a21e020fcc0790c72017403483d50a2614cc0fc4cb78bfe15545c58cc316e6312c5fe8cbb19a600641cf874521252e2e5b08019171632dc62b8c070f4634425c5c38d21712d865be8b6116d22e2c1c687a28f0301e431c805b0f02335e00c8d228f0301e401e8c5b0c72017402d83d50c3a335c6938cb718ae1e046034d278a1e0f5430e85ff0b0601e401e848f05ca0e3429e806d214a1ee42fe85670d86146431a8d269aa7123c17282eb092a190435386c29a47054c5b04cfb8a360d6a671c1dd0bed331e5ee85c6994f329c1c68cb7870e337a653ccc3073e32ea641cb99203e30da62dc07900d2302a61ec54504de07541218ba09867315c62f9119188d302e02f80e28f271e4c3524be3987a310a5dbc2dd090e17342e585310d5d2e062aa85f687ab0f546714b4782da05bc03280148c5b00d405f43d5981630cc653848709320f3c3168bb707aa2e040b4816f18b62d1c1c9803f0e5e084405f803517c5316e17782dd02d205bc0178229017d1cbe294802b0e5e06c2605c3d5170205b40b78037002a316c6058cc71905316e67d8cb71a46316c092862d176e354c6414cc799f6331c65b8d2318b6016c81e8bb69aa70bbc17280c1046e019c1278071138933ee031805919f532de65b8d53168d32de65b8059194e0dec6634d538726329a691ccb700ae018467dcc0b02a62d1a65bc3d517022c8601b92308c5b0f5406e8b8087ab32dc5a383d5176e0244316805b164132de1ea8bb7012232da1eaccfb18b6030424c848701220f5417782dd02d20b941168c83049e08dc41a89cb013624aa67dccfb168e024402b862c99f70304048863899e7090c2a28fa68bc70e7c29f85e299d7034403c4ce789a6062a65bc0530c59324e02f923a97130e1c5c44c3f8ada0d6a5f6cc7719ce09bc6274bdf89620c243524b8d89621a925c2c38520dd2dde39187f70d492c860a98c0a92e301e45988b6f164a01745bb82dd05de2e14116803d168e2c8410c8bdf171a2c845a382190932121c59e83d50c220f244b84bdf965a2cc45a58bb38c0a1ce25c2cb3117662e145a5860b16792f7688b812297672ddc03c8b6f164a0174596805b16520b9417582bb054e2e145968b3105de0b945a582510472270c4d84b8596ee28541bc8b848e7308e439c826e970b2ddc03c8b6f164a016c594805d165a017c59c8b310f4641645a98b4b0a9e186c2c180d10bed2dde03c8b6f164a017c59c805d165a152c5908b3116862cf4309838508262cd223ec3c108f92dbe06080e292c70e2c3b8486b805614a41368fcd06b51f0e025807f22111e961e3915e87cb1d741f24785a1761c4684087308243160c87740ff85de0b945ee4079a48a01e2049c0df049d01e617782e502de05ac3888b6f01fe2cf43d28cbb008a2dec03c8b77012608c409083811935048673a85291935024e03c81210f4a07bc04947118e2218b42c1807902421e94049861b0a9a17dc07f8b3d197601145bd82ef05ca1e141279249189d1e16316858300f204843d280930c3615342fb824d01c51c463d280790242024c3168379142903fe3c28b7b0f0a1e9407f8b73070e1de42a18b852496038a07fc78501fe0efc03c81210f4a024c31683c7192e0e1c4b1807902421e9404980ff078e1f0c3c28c97070e18b4435861b0e2121ae16e82ef044e05b40b4816f1106005401c81c317a2040451447c3877e18b403c82ef02da0b740b7860b195632dc3f1478581fe2c841e38b3481ff18b403c81210f4a024c24c848701fe2c845d98b2b07a22cd43c287e302de05b47f6478596720dec012816f02d62d2c3058543220e21ac59287850f0603647e987c3046639241ad4bb385ba0bbc0d4822701fe) (q (ReplayFast.packedGroup 6 0x22f20a5c3d50c36188400d814b06b20a9607f82a518e631dc6438c4318de2e84028837b0f9d0a96152807886b307c45ab414b87aa186c00d82ef05ca052c1ac805700ba2cc459c8b3d16962cd4592825506f608ec4e24359854a038459842a581c2058e59c8b3d16962cd4596837b20b1052e00d806f12e1006e0a585e100d2006c6058078803703741ea8163168e006c17782e5049e1c340a58379003646ac0b18b47054a48f417282ef049e052c1bc82eb1a2e273484782c50c720e4c5fc8cb3064f0ab44d6414b8e12177400d86fd064e07bc6128163192e2df40a543278bba1c2437e816307aa05a40b78c4b00861d141128c97017e007c1df806d0e0e1c147e985fb06b20d6c83483fd0a4a0c9a3a2c7090bba312c02182a50dfa0f5400d8c25003a01b438285fb04de332c2c1861b0a9a0374397c2ef05ca4122384c16302de05b400a86fd00360f540b18b47054a0bbc0b482e502de00f4031805f049e1c3491e8709044a02fc1df8745003e01b438387051fa617ec1ac835b0e5e0ff427e824503aa31aa3a2c15317f11cbe00f835b09fa14940ea8c628e1b154474b47098e1a1c2464d8bed003e1d12386c16902de30dc655801d0e5e01b41088707017e3f4c8d4470982d205bc3058709042202fc1df870d04de0f9439e470d9836311c00e919d234d1c2639c8c1b0e5e311a37ec06900f2302c15285dd00f2412c01e83d5003614ac0348b73003201b438285fb01c60174625826f1996160c30d854d0df918e60a98c008bbb17745bd85dd003a007c31c8c208dfb17cc2e3870d0a2518e600d85dd003e0a940f78c47207a03745d245dd8dfa18e40228163003617740f780dd00da1c148268c83008a01b43838fd302d205bc3bc87090a86084405f83bf234e32aa37ec63907aa006c29585830c361bf42e380b50b911bf600d854d07aa186c2c186390a560bbc17286fd0bee0374830824e8dfb153430d86fc8e1b160c16e84871aa61aec091463980f20f5400d86390e1a016c02e854d0b06186c022806d0e0a41342fd85f70be608cc87d8bf1214e319c35d8c6a8e1b15342c1861b05de0b94824854d0c36160c67180788c73011403687050bf601e4152870d0c7201843bc85430f451c3603c805d0bb91c2e2a1854b18bd18e61b08be3247a43ea2eec5dd0e190a961528c730c72006c637801f0f02153c385478198de1e0400f83d5054a31cc31c8045003614ac16e848700da1de438384fd0a863f4c1ad8c87077e160c30d8cc68f030a94639863918de007c385cc29191d18e61c38c76854b18e41528c6e8c731ebc02f8163168e310c021801b07aa1e0463d83a3142a321c61e87410c721c2a3c0c7af00c61e023d7c16324611e060aa8bf4854b0e4c63b4163801201e401a8d07001201e401a8163054a17849218159001201e401a801723222f9a384c7070e0a401c826836309fa150c0d88c368bc7037403c42a58036178c2a9800900f20f5429585830c360a9483045e38bc6058c004807907aa006c2958709188e312c1c080170e1b464462f45e382c6002403c83d5003614ac2f085e30e13160c30d854d0a260a9615286fd8b060b7424385f317ba354a2f1c017008601b438285fb209a09bc74a8cca8bc317841c08393197517864948c968a3314ac16e82eb0c6a0a5c33142a58b8e02ec2e4416382b2058a122c621206508f6294917482c7006c0048079006a058c7e841f98012400a0b1c0091d25006e034801b086e006c651839319bd006e00d806903f5006e00d81f902c608f45a341639946007c1ea816902de330c0228163185e089401b80bf077e1f020b1c04502c608f601a8b6482c7328c0a5c529003e05a40b7806d0e5e1c1c1088fd30bc202fa00dc14b0036007c64d401b8296006c0b18245007a017c63b823d189d09160b1814b189e010c63b853f232608f65d687450f5d058e0fc801b168e00d45ec814b803607e428c82a5001200d401b8163047a184c12287090bc6052c88c9240829700243dc90a500da01040ac8bc302963f422f1cc2117a2147465585390ace0bfe3da9007207d09163098037006a0f5417f8c2117a22e9428e803f00da1c1c85290070f7206cc2b382890a7614e46578cb3048a32aa17fc613006e00d417f816b0eee3f4c38687b500da41fc01f80410a762e545de82b9212d0bfe309916b0a360d74803856b0f724294036803f17322d845c842458b0618d42989060847b07e428c82a5006e00d460e8c6f245e2f3406e8ba1007e01b43838fd3200e2d841ae416383f20a9401a80090a32006c0b1806d008601045e48bf10296314a0b1c1f9054a00dc01a85190036024485287b90dfa08f40218162847b42943dc87071fa60f546218c4718662f2430985830aae101483f8c630a7614c463386350a25058e28e8707200e06cc80c82ff214a1ee438285fb02c645bc2f1909d163e181c100823d04891bf66108c1d1836146c309853f0acd0a9628c801b02da05bc5a382a5077e1bf403687070e0a3f4c2fd8781208a311c3d7801500be2e9237ec16d02de00f400a42a580362d1c28c81f902d205bc05f8211054a406439a90a500da010c01f80dd17390a961ea816f02d202fc1128b47183a306c30980430a7e01b438290a50bf61ee43d7909d20fe0a9228cc01b00d2005c5a381fa854b2e941198c928037) (ReplayFast.packedGroup 6 0xbd2633c5d30c49318e2cc820104392f9e05e8be698bf1d941a54c5b8c862cb262bc1b70b22190c2014c5384d619ba623c16d04e63e8a06bc4b10612311c0bb40d581ae0352627cebf054e39b2625c111241d311e3fc87a8988747fc61ec7490e3d30de32e829a9867042c0888014985f3ebc1a54c2589760f3a610c3230c723e5c1a54c1d862a41e260dc5830451303e18982e90516089a605d1231fea01741524c078a0e4412600d0b71fea01840c94bfd85d20b6c14c40d581aa00525fcc2750c812fd6139801497e33e8c13a851297db12ec5c5841697cf130c0c04ba58d022e925f1c3410d321a0433d8bdd81920bd25ecc27505e92f5628585070d192f460308ff4979b1ecc826901e9793004c0a34bc38c76144a5dec3b5075601641bb4bb78112083a5d8c4dd06861b1a5d6c11503012ea62f88512974b19ec2894ba187e6105a5cec20723412e662f791a0972b0cec17a4b91836e11ac14b4b8b89220f3a5c4c313022a02f40c04b7d8b2e479a5bdc1bf03f92dce0df851296d306dc0fe4b658626071410182288bcf179c2f585128f930cbc3e44b6180a244325a9c695204508f61bf823c969f01246794b4b8a52402a5a3c38521bd2d0e29e913c88270e442094b4186fe459259ec32f239914662648518967313449154b3589a645ea598c3011fb92cb618991ac804f009c7c04b2b809243924b8c30512e11f0626987c08f030cac3c043d986120f62594c02b234d2c9e02890fa8f2312a43c84b25872e439a202c02908090a262998288963f0c448f44a15898a480a4e6c3311f2a3e4426987c1031219a40928448938712841ef84ea92e312bc9134929822606023e7c4d30fd61fdc7ca8f910e06062c8f6823b201d1f0619886b68f730c24258871d1f3205dc8cd87a88f5f12a4081830902ed1e8e0ed90848f03133c750477789ae0cf43614745896a13ea397c4d31f2a3e440c482ab0d6d1c3626584e88e171b44747470982563e1a383c4c9094a13a237ed02503111bd617182d7045118e6268812d031118b6266869509d6408c3cd85d31f2a2004060818a8bc313a42bfd0210d6d14662298faa86930ce41a4449589ba0d0c361446b85d20b6421dc1b7045110de128825501064662201c3130805109e18981b708073d248d643d9896205e21acc05d20e50c9e2e286b085ff0d042f686c0854b0d0c8674289806e08940e542458a622b2211ec53d0a36422400f87b50f663f4c826835d08aa3f220fccfd3200e415a0b1c0552019052e096801b825e238200bc2ef05ca006c00b824516622d040a58b25167a2cd41c78163165a093c11b89c50036005c12281f916720b940a582ef02c6093c5988b25165a08dc11e816b2462018c1b58b29117a04b44ea423d96622c94596823705ca0bbc1278971166a2d042438495006a2c9c20c840313a5058e00b801b048a2d0459e816312e207e459c8b35071e2d1c0f78035165642ac59341f982c6091400d8b3d02962c9400b8b41166225c41c1903d165a07bc5958b3516822cf41c18361091e1254294802b075a42ac59384ff1652111c2134163848a006c59e814b164a005c5a08b311686184c1cd81631672012c29e8363228e2cd20b1c017003609145a08b3d16860e6c598814b164a058c5a38b2d07b22cd20b1cb41167a2d0c1cd8b3100122cd41da83d91fe62cb20a5c01b048a08f207fc0ff197e32ec1c78c9681ff03fc64f8383193503fe1be837b19b5005e00b814b00b2491200bc01b03f20de40a58b3507462d0c07f8b4712e200d4593803716562cc400b8b4b05fe446200bc01b12e2052c0fc80ff168e02bc0b6806523960f541bc8b3507462d0c28d8017006a2c9c01b8b2b02c62d3c298858321da172a07fcb3507462d0c5988b3d0c260de4596853f07b241fc59287b300be17ec07f855719260ddc119843d03aa013459440ff80be03fa0fcc01b12e2037400d83d5029607e45a18e9116522cc417782e505d62c9450a8b4b04aa08ec801908f00ca2d4c1628327165907e621b801b12e2052c1448b4301ba07e45928b3105de0b945a38b2d049e08dc4e24289803625c459e8b351662052c3098289168e2cb406e83d916490a2628d8009054a1ed488c8567169614ec83e843b16a5052e122801b029625c42358b350a362ce429e8b31167a44f43da87b3209a0a24152d0071fa6146c00b8035006e0d745938b6116550a26918803d06c5052e0a5801b16860916037924482ff01443e74163880a0a248bc414b80360f540a583a91386006c0a583a916620f540bf81630b061534397801b075208f606e897082ff006c0a583a9166a2ce44b8837907aa14ac0b4816f0aa607bc11e817f0c6a144c122865d0a3216b42d7862c848b119420a916d164e053c594417f965600ac29482f3093205b416e848f05d6125414c8b4f018e1cd4804835d080a0ff40bf8b26847b0ea400d8b530a8e0ea400d8b3507aa07bc595802b0a52154c1bc852b054a2d5c35383590eee1bd42ee823d04222c9c20a824486b300ac29491a706ba0efc1fe90f2854b2d4c59582eb092a2d3c320862f018e1cb42bf851282970f54295814b239e0f5450a801b06b20a94037801b02c51776015852903610a9600d82a486b30bbc1728251166231cc621870b248a31cc0288c8702d6014c02a8ba1187a2fd41218741225e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e52933c5bb21c9499617d8178a4c3498478e83811e81498e1bf8d7aa4c30e341cc8f02a4bf0bf481f520b862a30cc5fa920a9b8f085c10a8dc6a16b14c485a85cea4bb14b42978298952f128c24f8a96a4b70bec17c88289fa30c4c7e85259862e486435945e189961782693c27305da09d46935257862a2fd4619829aa4ab0cb491e403b837a00ea929d107017d49460578014a27709cc89d505b8a0e416a904c4cd2412061a927c3230695493632d8298a497128c25284a110f549263298fb0a48b115c2308abc9d93106414a841688231044764503d8ca640f2447c4a3094a127c4475243950625844b88866a4831c744b849b9865a26e28ccc33d0cf6466291fc2fb05f20bf441547258e4a062291ec4cd2412062291dcba50d8d454e34c827122a5483e9078a9a957311742308ab880bb016c02e8f80a46b128c25088fa950b128c2508a84a4672fd417a4ec3847608dc7614ef384863bca917c50f0a0e19727cfc2fd1f3e32fa740c45d121536c66d8821b1d0148ae27587250315489e22e8a94a43f0c84807906d116d2b3625184a1093e2b32907c4531529482e0c08015090203da901c4cd0646482a711cd6702b2388a900c29b0c6a30de8258c36a3ff39546b3814d1c4547de22b845d15fd47a62649028a3cf115c54d4bc9801e2f227d7c9711f5e41b28e7c32d0c7147360308446a33712f481786ae971b0c2438e8f9907b22e34048919a9f6f3edc352430f861e0d3a8dfc4c5024546ee3068eeea36f053c71f4be789b21b125e1cbc3093509ee31e827a92530c645f340b7897e0c6405b8928a2ab0ce48aa51a984863a9a8d3c039044d426684c81d2a3470bf435247ed8ab61fb2823c5070a66411a860c50f2181324e19c81db0662134c3d18c9305790c9e18d8326a33b0c6c17a4e978aee3a5a7e6cfd50b5e3f328cdc591045518fe31f83f904f5451e19a830d228d466613c82bc9a17076c19c8d0aa32b076c19c8fc098f73e547c88c7aa3270c0c5be5119a2321fe43c8517b8af618aa5aec1fb16ba094a65dc33d197545e62a88512a0470cec811425983b609628bac1db0692094c842c2e9210945be19c81db22de1cac3ff87c123da19a42e991f6a2df0cc42698ce7031245b6060812522d70d2417487a284970fd41f9827a8113092c044516583ce093a157c2af049d457e13b82f4a2ab3e547c885d505d231ea8a3c2030f9a1ff43938c7aa27b14bc115512f8c061a92891c59107a5446618084ab021205da3e6c30909621c747cc87cc98f70cc463d51178062046232fc5070cbd1f361ec87cd0d49445638e8176a21b14b432f5109866a0d3a883c037006a0a5a882c6c9190543f68758970843b0be410e4ba98bde2ea287dc57b03f943e628e81b2a1e7002408d50ef862e4864876c29b00720a62874c03103e9439e26983310311439618b8659097a1aca673c33119cd438608b8fe687af12ec1eb8491083d2ca61bc8b28a1bf082405390cca1ab14bc296829ca19f174c862c0c104a542f6288850d0d1942e623283f11fcd42de29885c88393072414e50a78aba1a32842c6bb210942960ed81f6a13b079c8ed805b04a533be26c86c6999733bc66550938d3a43a2842c249057942061f8846520fb12ec20b5079827204cc00a4f7f80c2093a5ecc69b17b12eee25d8bba811302247bf507389821ac42d68fcc9897130c18a8c4a9f7b18d47de865ca0df0fe424d506d85f20d2a82fc6591839415e32180f90811175626983311f2a3e442ea504b852e14d414d5049832244b2675c33b19d52e561388b9496e7045460e829d04ea2dca7c9c4d108aa3e4a823c1f703fa015c0f54c3d898216e4359421f987a087a81fc325069540f6087829a9f3f3e7c1a54cd384e2334a812c3c51651408e26d813d032540662ad8688a01b1a0c8cf500b8e021ffa7fcc3370da20d3a749c54d1d251bf626886fc9fbb12ac7ee4ff389560bec7eec10302ed39260d48e489fa30ba414682289f9b12548db8e829f570c4c14a8225030100be18981c3005d17d62ac85f4992719a40928c929f4f174c8f64fa186123e827cbc55303f93e4e1f686fc991f0cc42698c8f23d93e0e1bf8d789a170cc46854f8184e20aea68bc0911a2d31de18484b118ed3d267c887809d4301540a04e978ae2144a749c54f0d8d39d61748226971312fc5c44e4981f20a5a6a9c54f0d11349e1fd849a8263134419887810262323a145c28b05e9348e3fa87010f5d345e38083d89a2339bc0a98d9a998f331c02a8146805f00bc1134d0b8406093c7e080c10ba633bc6734403838a100a683c1fd03ee33ce02b907289ff00ac27f4cef9f2647b2675c139237d2fc61a08bf099c7133c59e4cdf867e3e8a5b2c5b716c9335e22a8faa99a704f415f40bd817a32ca5d6c4bf1759332e2699030895b12b41e486a4980313741a18c00998f09cc076829699870ba414f4cbf85fa1a8a65dc6830d8d32de0488cb3836e08aa5f8c5f10bde2fc2657c5bd045532ae8ff82f90e8e317a653c5910d4e08740d4829899470d042f882510aba2ec2605c6a7053530066058c011761327e353829c993716e43584c938f82323e7c981888bab1f042ea8188991712048dd4c87864630ba641c5ed1d0531fe0f48fc098f747b47fc8ce698ef1a943fc83d898e711fc8e24c6f85c20a5a635c69d040e) (ReplayFast.packedGroup 6 0x94463082ab01960e944d5823b0f6d075e13480590d3a1a6c289853518ca075c63482ab0c5e19dc211842906ea0e9462a42698a7631a40ebc2c30197055c62a402983da07540bf83e90f6a3f4c01485370a7e2f3c970402983da07540bf85fb0d361a640658029213e075c15180c504d2156c1b2c4430d2109a682685fb04de075c151909f092e1a6c24684850d32124c13486910aaa037c5dc426988460d9406f8baa818b07542fd906901be2efa014c0cb03da07540bf904d05ce0bb40628c4d06ca108c1348093057a00a2049c69d05e20b9c34c8555012617f2134d2dd0f6d00a60f68163179631340ea817f07d21ed47e9904d18d2434c62a814500f6312428d802906ba0ff40ce846c818b07b406581d502fe0fa43da8fd30e2a00cc17382ed04d20af45e780c51796312473f876f18a903162ab8c6100aa058c7f78135030601f40668b9f047603125e7c2ed05ce07b413482bd00661a7434d84850926144c6248535037e31942028bcb02c603b421e915884d31a7424b82f3091a121416187ed18aa14cc29a8c4918a231743f38c648197032c134807b0e2d09a60f681d502fe17ec5e780df04d12f3e0f68c4d00961ede06f8b9e819707b40ea817f0bf6032c06f8269189a012c5cf4269a13e01445d540cb81be032a0e7c07b1c11032e13481ed03aa05fc1f487b70ea217ec17882e7049e073c065909f05522efa065cc510c26032a0e7c1cf0d3a1a645cf823b18c215a62ab85fc84d301ec0f682ed05ce0af4529417f8bf6311429f912917ee09a43da8fd302fe324415490691fc631d42b4876f874a462a2b4cc7d18e200040198e7f1ffa42cc5e783fd191a0a5483d417f8bf609a43da8fd3209a1a7424b82f3091a12142b48c7d02fe31d43f685330a6a31c463c8c850fce32320bfc699164e3f8c83282330546108c8618c8902fe037c5d14569a09a0b0c74a8c7483ab07b40f987b303aa320462282698a7e15a428d8c7083ab1ecc3b781ed03e60fa462c8269198a0754154901483ab07cc0f687b307d231643b78269198a152c0288d13203607543a0877f20ca108c82c855520a9416662c90591a19415634d86990d0d406e0f98d1303da316434e8699046608e46868cf18aaa17f23f3c51f08020f141ab426983e61a7424b82f3091a121465282691a261fb416185150a6614d467b8d091a1e10041ab83c519c109a60f981ed18b21a7434d82e70d320bb4334854905520af43f085130a2a14cc29a8d091a1e18bc3f38d0d04d233a611985fc84d33164154854900b2074c39f878704d219da3f3c2390b0242623f0cc5905520bc4173855704a2343411c89ab06d20e944d78cf708520574604816317c10fa63f0869d0d361f9c28985370aae0fa480d8cac8fcf14cc29a87e50a7e3174632860f20a91f963f291371a351f8667492e125be08cc96b87e1193241fc3098cbc8fc31a6c34c8051164e1d043bf906508461f8467887e722ee32d2678c61319391f8602886990a3641fc5a187e10bfe40ec67852e18a7a14fc62652df8d3215ac2ff85f8a5af313496b8c4899d3406c67486130ad54b7682685fb213e318480f8c4c987f33146528381168914861e28521187e0faa3b5c54b16561dac2ee52b386224aca96dc217036136ae10b8daaa5b30f7c2cb8792a5af146c1bf9088a5ab0dec1e2852106c600041ad5113a226107a157c2e9055d4b4e2eb8b52a5a316f431352cf860e16643c94bf18d322fc2961c1031f423f3c961473d86263e8c63585f68e271c4c39e4e439c86366c0ae8d429c87057c0ac8e42a5934b2479f8f0d071e3d12966c1571a9d4b269648f2506f63d5a964c36107064b22965c0b307a5010e021806ca0cb152c83252c99e360df479f52c78c223bd2962c2851e2d06d601581b4985f30bc7c452c388a61c1a6b1cd6106fa358a810c4cd09d640843e052c18922120c20b52bf89aa469295ec4b3082e122624484faa57703841e9457f899615fa879c01121e54ae605a822aa56f0c4435652b582560ca491e52b38dae1aba7cdc4b308c63e6a958c79d255f1c747cc83d917be024489150eb9f4243ac0c452ad966243ac31c52ab84c241b2954c2fd04c216648de906ca54f16e436486aaa54b0c4436a8c9aa54715441b752a1a04211da94fc5ad23414a762df86550d654a6e3668e868ebf1a54100875f16791fc63c886490fe14a6619785e0970b012c5c24b9984162e6209dc301027546d617780170b220b7411651b1803a08c2316c3310c593bce18991b08f27128c3c944038a5a100a3e7c3210f9d3b0e26591b509d13a9621e927c9c0b4a5405f4d939ade0e446c94de588ae26226efcea51bbe381411c8de49d4b3b0c7798ea4a52f0c1c35152958026046a949c30502f14a468058f88a51f0b5c15f528d801e002405f528ba1d63e2248bc4cb099a132448b52898e3a1eba943c7f90f2d4a161918638a507018484152818e3a0f640488313045a0ba43dc4f8f8f720f641748f8ea4ff09d43298640a4fb018c1ba527b8e4a13aa93cc55f0a2549de2308ac2841b08342c75263a4c235bc9318d92a4eb0c5c359457f8afe13aa8dad1b50f3549ce26591d6a4e3132c192902a9f6309d47d840f181e2046a937c4c50d6549b61928b52a4d739ec0fd4bad862a2eb289dc3f52275492613a9248a4d30e647874b9582d6)) (q (ReplayFast.packedGroup 6 0x32a46428d1b0fca1ed47e98269080a054c1fe8be520f630320ebc35705e60744000819f0d3a1a5c1b08c7519a232643099137003e104c3da8b751fa641141df81d719910d8634e869b24f10d5e000819f03de1a7434d8cc51a12157c2d142f383a200040cf81ef0d3a1a6c29b835705e6168c68442f3833e07bc00081d10a6e0d5c17983610d3a1a6c29d83750b4714cc2894375800a346c2b587b51fa62c940a98cf90fc23032179c0010d3a125c179848d090a0dd4309853b18ea324464285330fd90dd60cf81ef0d363204684860b0a662b24686435786ae18443068c8086af0d5c1b0cca5193214ec65a815317f6110c15c43578a6e13f400f83c506b63f4c3da856b198a01940af815319ee3dcc60441d18002067c0f780290d3a125c34d8485168a2ccc59d855f0a262cdc28a85330a6a06ec0df8b4916a2183c2b587b50f7a3f4c59f83cf078a0d5c0e885a30c9228820e8c69715b619242ca893c800300a40e88b37167e067c0f7802903a22d1428d83610a7a2ccc3098b4308261ed43d98b231fa6413496a80010a662d22000c53d0d3a1a5c85092d500022d2467d82250fcd0d860cf81ef005207445a2836120a22cfa0e8c19f03de18040e8838719c107460cf81ef0c0201141b08ca5003e0dd40cf81ef03a10dd60228705209a0dd4689854706c50dd634e869b0d3215741ba86890846076c7e485430bfa34323f3c3bf0b9d18060228b410c011f8621f83748c031804658815f02b2054c6508bd317f610547ff42b98d361a642ae82b90d2118061c6853d008a2aaa1bac69b0d321574343427f8d361a6480c42698a360e6474d41d7844a173a021c56721ba010a0cfc029033e07ea0e8c029187e01b20cfc1d104fe0b7c24682e705da124c297876f04d215c42a785730a9a0af40eb819f088a073c1a7906714a5067e0cf869914a62b0c55e86731a55067e34b86990db61b740cf814483af0bb417382bd0a5e1dbc0eb837519a9075e1c5838719ea073c66e41d18c0200a45a2852f03ae2cbc59982f105ce0bb42a7854d057a2d5412881d116991ede21f86868edf1a7434d91788e2b15440fd4601805248da28bc0190a2e491a2b4c153181910a60a98c0887d30e6464c43678a2e180213fc2ed05ce0aec014848d092607ec027827f0ae215342a8844f06ce2d546348c1519aa258c68081cf1a550d9e17382ed05760d9c1bac2f105ce094463a8c4d03a233321b3c2f105ce094434c836717e63184155842b136629cc2eb8a6c86cf0aa41b38c11136608e45fb4367855210ac537436599720e045ac427f805207ec134c52f03af1a7434d8512839f1a5c34c84f90db5013e34d86991aa5013620a865c8053013c014817f039e013c01481ed00b200cc34e82f1092e0b9c34c80e101be093c047801501ca01342b481d6809b0e446018c5116f22ebc0269129004a01fc86341d798922dc45d38cad00fe2d3a0e7c02906f2073c0eb843d04fd075e0148379039e1c5c02a804f03da0d942ff826918aa14fc8a181d686cb0de41b3839522860d921b3c2ed05ce0af41bc8c5518fa34041548a750c12451467e436585e20b9c12882ed057a32d46248c71195a0aa43048239136109a61ca839b1939075e62a8c7d1a0233f465082a90472146c85481d283ab26444f5825b1541074615482391365073e027802902ff05fc1c28391193105fe65e837f193903161c28cdc809f00a40f681f30d323164640804f198a01442a5817f018a0a8c1548d13039e1554686826f0e821dfc345842306cd073e34d8699039e1a42062c0c518b2331464082f105ce0bb415e81d10aaa0944686823913b1074634d86990d0e073e652843f06fa33da062cc8118b20bc417380df049e03120bfc1f303da316460482a705ce0bc417682bb01be093c64080c5976a08dc4d9404f83e632040f68c5900520de402780c5047208dc6868e091769031606f8c5918120a9c17682e705760bc406240cb8d3a1a642b4404f83e607b462c802906f20bc417382ed0e2e344c15e82a9009e037c062c24f1359013e0f98c8103da316411c82371a1a073c5da402983da07cc17382ed03aa17ec0148c591902013c60480c5198a032c16183a51a260af43f08ea4818b00a40f981d50bf607b462c8c81209a1a64028854b164e3f8c832826f165608cc15180c50846430c68640cb805207cc0ea85fb03da3164640804f18121a6c34c80cb176a08dc0248b2b03a241a429b82a306ca344a065c1f303da00a464081d50bf6316434e82f1092e0bcc24682e7090a073c1288d0d0a8a08e40e980cb05521fb468940cb9a1a329467b8c81090a124c29985351a12343c20b84010c0a18944ef404f8d3a1a640269101054e09bc29b81d119d23432014c1d5209a17ec0f682e705da05fc1f487b51fa600a415d804f0a7e427c06591010d36123434c8493172e301402981d7182a09a45ff844700a21a441378555182109a634e849705e6123424287ed0a6614d45fd8c0d18261f9c60141d7980a12342498669055243fc22481d317fe08e48a58c108197427c29f9129172e032c60a82a91fc6074c5ff8239074a382460840cb8d320b0c5ff8051164e419413782330846430c608404f83da00a40ea904d17e6032c9708c4d009e0d8a065c02903da2fcc17682e7057607540bf87db05e2075c2ad855718d2) (q (ReplayFast.packedGroup 6 0xaa450042458002310434b827d050a0a0c694874b17d5074e8578cd8819700040fb8d1505be0b9c1a78c950d3642bc66c8cf50196184c1c289c9157e29f412d862b0c5225a42db8ac8819734540008c9505be0b9c1a7869b05da33d43098385157e29f4315862903b60b1c12282988127024c63690af0d36123434c849301961fbc22240cb9a0a33646a980cb0572109469540cb9a0a055c60c40939a0a024c60c80cb19b2354c3b840cb85ce0bb40e682bb04fe0734000848d092611243fd81f6812707340008c9501961cec39f90070f0e024c38b8d2b0a920aa40fb800118821fec21186770a02460c0708b8e8127325468280cb0e821dfc66c860d012634946a9901f03a5354e1c18cf49657000434d86991aa6341a306c1cd1a0a123417382ed09260af4222816302ba2faa049c1cd0125032e0658cd90a962cac0e9c0df1781032e38b8d2b0a920aa430681d30196349282cc3f108c6105a0bac10302e93fb6116822901063fb23d1c20306920ce417a87a3002e016c2c88b210451017619c820304e23e94623816f236a441c00a805d22c933be19b8cee8d7b1af4343505585d20b6c14b4785842a1e12055c0a524a1028605580a0a0a314cc5644b21964201e2615c01f185601b26e6c00d21292ace8cc8ba888530efc1ed8429156537166e690511b8a0f146db505187920f2c7874dcd9e9e37341e38f1ea09f09c42ea50439f2a4a12654c3250996128c65450258f3a1c3280dd14f0f394066069833f1fd1391619f8e44a02b480c333823b1d85403e26b86be9fff0cf43624ffd89ba3b7a7e7c333233d3f1e2658b3c9f830cbc9694fb79bce46a477e4f83866a3f027b9c0b1044d3b9e0958ab09dbf1b347474e9b866218e274cc4a3252d1d7e197875e9cfb0cdc3604e13860a3f7263ec21b042a3b9a61dc21718f910060008c2d1846100461d4dbf81ba0f4237bc6f70d4933761788cdc9b5b0e141cf8d6a9a470b7c1788001044d346e0699022809b013414b4d199e363cfc1c08d909a1b0c2c2ef4d0186562d4a67ecbc5027533ee7db91ec99db0c8c9554ce981620602672c6cd064d33760008228998b0cc47614cc39e363cfc1bf8f5e996b0c1410c817898bb1b341888c5c996305647094cad85fa2df2654c2fd2051316619b8c5898930c646244c91871a35b2646c457025a48f2606c341181931be920879c98d30cdc60682db1ff131967e7813a98c312ec20f4c5d866e0d3a62cc30b069d315619b86d118a30c341a74c4d98de0d3a624c0b11f6930fe18d85bb0d5930560598bac982712f4608c6d50b764772606c5ed04a93016188834e97f71b543ca4bf7898602cc0c04bf3863a06025f2c3411f812f6e18591c697a70c5c14d4bcf897a10625e5c27106660aea5e2cfcf08ed061e0608186977f0cbc7614bb9864a17825d7c4b709ae1b2c27d4bab80f60eb25d3cedf1cfa086c6d64b9f866a413a5b8c52325b52d5625b84d509f52d3606f8df89693085c3b54b4581c236fa5a0c33d22e92cfe10a8dcc96673b441c08edc832f065c0a04b2fa4c20e2c1d083971e092c9626c849a96470df41c48d70957b0c2c7fc4ab7852a08aa558c4cd065249ea556c3991f052aae0708db695530e3c1be8d7894e70c4c0db8cc31f591dee3bd8fa094a309c418991d093bf4a1c4b849ad9f322f7c2c892809357097c80749639a462f7a435c30b04e21ee23fcc0c116711fb6944879c8fcf13e478d47e586121efe38e8f99095a0f623d6c3c7078a31da3bdc7f917bd1dce32180f901ad1d7695884e88d13024463b45cb81c2371411882151dc5161e2c1858704a91696283850d0b95140e59585030b491836154823903a51806183859909461a922d1c5310d4e421a2b4c21500460f2474c90430f59159e1e3886a8a2f08645d9442987be2aa2210c37b0ef640921aec02b06b9104e25b92b282632ac455b8a51026223c2021c53f0c26010a202c0e116e90fa60708b70819708cc065437582be34121abc5590bf90bce02590a083af1a6c34b865c83a315bc28941c1956e175c559419f998a32941bd8ce0808301040cf8cc106f633720cfc38f06fa32f2020cc99193a0e0c65040298c9a1b9c3e84001833e01041bc90af008200040cf81ef00522cec1f48cc4808300040e08041197907060208c79033e0d840df81c10a6a14cc032855f03ae01040e881ef0d3a1a641ab840505e60dd2202c19f03de074402083610a6614d40eb855f00ca07040df835708510dd62b4837502a6304a1bac56b0f6a3f4c13484050a2e054c1fe8bc522822d8a1abcce119da3394209860f17b615ac7e3840485e717fc30786090be634620ebcc9d008300040cf80410a6a0d8464c819f008214d41b0800103ae33240f78cc518ea184c0e880290d3a1a5c1d782f3077e0f1c2e7822516e90bce28d801f06b61dcc3ae83eb09c2057c0ac8cc108422f5a0ebc19f03de0004020853506c2331463a861300521a7424b869b090a16441e783af19320f1455690610c4901060e8819f03de00a417981d706ea0d8428a85a3008218342b387b51fa60d5c0a98bfa80833294604801f078a01043df45a380ca157c7b9855f00ca44c2209c485092603b47b9915886eb075c2c882f303a200040cf81ef198a31d43f287b51fa632641abc01f22ad075e1ab82f303a2075c29981c1037e) (ReplayFast.packedGroup 6 0x80c11e424584063fa411ec24f1f6a4144113422189b21afa0fcc71d1f323e847d486a283a70c5c35741cf89ae12dc36181230d8907060968f9283671e3439441ad89ae17e2091c5551faa160c091419f80be0dc20cbc49f09d105fe26a82928263133439284e681cb1a348a98686810f161404383bc80b70c2c6264027804e04c2029c4a309961bda013c0270ac600040fe80e500a6009c02d90af01be00040bf8197199a30e428e80e121122e1c3da90072175065e00086090ad61ed40cb9007184e42ec202419780021ed43d99007209a407c5cd90bb01c22d6a0bfc001183e322463a8ba30a3a2f3484440e5804e42bc0bf405b8d3a1a641ab4053804e158c00081fd00a6009c02d80e5039e114400082f105be0b9c34b869909f20384347822701be066c12a85d30c3a01344b3896b12da22ac2518cc481cb073c2ff8233215e158c0008497091a1214249827f01c209a43c290cb070a08c2062c4a90fe1020e076912080b703140988027010632848578001185a147434d869719822d2c844827d00b61ed47e9900706ba17741fe86650a6230ec67c4083818a04c4013819f010614740728c9921121ed4803815f166e31c485d83e881cb147434d848d0d32124c11080e5035a08f466881c10056147434d86971fa6401c1ae85dd03660ff413e86650a62065c66441ad8a3a1a5c59d8b511696422413e87b51fa60d741fe85d081cb147434d848d0d32124c07281ad03831ed45b587ef19a906b68558bd70382055c5ff40e5a156088428e84850d2e124c29e8b4b211209f43da87b3209a447c0d681d301ca2fa20e9c1c1180506b628e90890f6a1ecc8268b4705e606b45b18b5f038303b401881f8835b036c5cb84ff1725020e0008497091a12142498c232196146c29e8231183e2d0c5a38e7f0f662d9c5e3904d006a447c1798bef1736020c89a419fa15e04c2062c0270262067c85780c51981067e1c4839b215e32f20cbc21718e904c60009139004d039620c85d080b70a1467f40418082016c49e85971289016e2d08599143d010651189490b3628fa013c02700821a5c029869900b615dc36e8093834a1b6a02dc0010d3a1a6c289855303e9013e295805a809b00041228c1f16da086c6424041804e07c40298093009a013c17682e7057a1c5c2a780e105e20b7c00082270d3a1a6c289852d0a5601040e980e5048a25a2072c1c118e9013e2468493009e039434791ab088a066c0a240e58d3a1a6c34b8699034a3a5c36e404d80aa000416f84850d2e1a64176849309f2013436f84750532107c01881f101da198416381968127014c24682e705da124c04990d103e20aec0279171089d024e24682e705da124c072804f01260aec857844681cb037c173848d0326124c22482ed057e090434c80410261016e31085c8804f014c00082df05da016c0fb819f01ca0a5c0708be1000230c464082f1092e0b7c24684850d2e1a642498b7f044e3fec10a80271292252c410873302ba053c08184b10fae33dc60484f90fc2250c68984cb09d21e747cc87a90a4e1132072c19f00b600040fb8057190200c40008c3105e2125c06f80e1176a023c5bf807f002a008c10a80e501da06b4604872d008e1b920cfc05b000207dc6188c81050a343c652828301be03845da8b7f19c2067c2b483610a623422141c001186203845bf856719c1067e0bf819e84ff320463c838518e909a65bf8b79070a2dd2122c00104d2091461a4269842e08545c1424584322d9a0e9c0410926121420b8401155d07066228c79190a1084638419995da27542eb8ae6819707044e240938d361a642a7868680a7014c065405b800207f2029c05316b20dd402d8093009e34aa049c2b900b6014c00082df05da013414c8a1914020aa41558c6d1832154c752836519b1016e12281d3048a014c0008c410d3a0bc434d82df05da016c68a85530a2614b4295925d1a520d946908c9504520a1410b893a80b7014c5ac80930a7a0004620851d00a62d641c6805b003a42240af81590f6a1ecc6828beb200e413407680c703663f24694827d084610540a1846d03320472122c2a3000231040298b59003a0b9c34c82ed18da0af415d871719b23f8c39d9007018e057c6948d05048a10fc0d991250a3a345202dc0011882014c5ac801d05ce1a64176805b054609a413f8c6d057604fc0318cd91fc61cec80380c702be34a46829125048a43e468a427f83c2016a134c2e705da0af403082be80b7014c5ac805b00c2024a02dc2831a56016c13f8cd880b70a0c6958c6d0d3a1a642a582690e822c9c88082331832016c5e0824319e23492134cc6d0a960a0c69580011882014c5ac801d0d361a64804815f1a0a09a469480c70e5a17ec59391011832016c21f8bc10d22090c2aa8d2484d31a5c34c8fbd009e0ff465c82691a290a0e636803d00a641a43a0877f0506018c66c83651d290a0e0298b590127054c60c405385e2123417382ed09263254049805300ae016402a8bc1049e31b466c8c19057608dc1538b2b1a56113c21589ae8127024c06582b9050607c4163c69b05ce1a6417682bd0576153c3db404d80021a6c16f869705da013215cc00118821a6c34b827d050a443469442838196024c00082df0d361a5c1768283009b14b4026910c8507013c695800105be0bb414c81f118da)))) (q (q (ReplayFast.packedGroup 6 0x2aba5b5c5a116d51a3e18981b704e21a3a387c32504be3e2c59e40f381e61c3a5bfc4a300a62dfc761446b84be11ac4d54cc184be0c84815470f80c2051a073c60524d9008638e8f99061212c47d0817916fa039c010870e997b1ee46524cb989621c6c3f58cb517bd32be0868fe6995711ac92f4c6f98de270a652c7270ffa1f048738669024a3f3a650c333209d1f2e17e825f0f95327e38d879b0fd60f6425684ea992b053c7c44c938d063f3a644c311233532162ba862a990312f481786aa98fb0c4436686ae98f30fdc5fc44058bca1012618cbb107e213741528c31089131d6341838c98e3034c1524c6d863233a209ac4db026a064a633c207040a36a205cc0a701720052631c6bb0245313696083d0988b04948d24c4382ae3e1a620c6d51a1930ee1f884bf0cb2045420f4c39867a403261ac5e907d130c622784651c1130be1a1868319a530b62e291808f6b12f43da4c2782a234da611ce930af914767cc871d1f4214743d44c1f8da61e525afc4d516bd30661388c929813097c1a54c038cb2376a0e7c341039d2ed65da864317da4b042c8868920692ffe32186a50b222fb25f9c4ef0a252fbe34190ac97d716447e54be98b2e2f7a5f0c30b20c5047e0bd91a7023d2f5e329851297a703540c94bcd8672076c12882e9192506c67ca8f9103612f1e1388bd2978b16ec36491de97830c243c94bb58976035c3d480f90fea345c88e447b8b5a144a062c45d0f2203143fa847b0ec2139a5d1c2c90596283a5cfc05f0ff52e7625b86b29647371c5914b9b899613344904b978f5e11745e24785866e0c4426087849727057469a446b8ed21d843b18f91064a132c251846b04d12e3e0698252970f18bc8b34b838a62161428942b5856a1aba5bfc59118cd2de60a8815b1a892dd626a837696e30c5c3314b6d85ca123c3624b6b8136310c4b8409f80fe027a5b3c4b308d213ea5b1cf911f2a134c0c491c30f812d7e1f884630891070e0e18bf496b73b143538ec6800f011c03f800696b309dc8f8471196e2085c3884b51870e1de25a5c31d24dd2d1e296852b0d5500360068009028d2d0e0b691cb23691a46348813a848b0ce4101824f03ce1a5c18d8245239605b48af424586361a5c19c8203236a404c1224b3b85f640a259bc0b117592cbe0ab815d25163e1a595c33905d209e40494b2398fa36ba564c5b925952afe19e908492d3096c4b444218da610820bac4ab02e92ab60b58cde95530e5c554453987222ab2157c2e1055d0d9e29c83669277097449d45678966159a202c6c9080905fe231817e871b0d041c642a7801a0a9a557c333202127162599058810700d4041496d89824a720dac5290369021e1e6808685bf0b7c66e496b8b622e724b4c3211955259e1758d26928714ac823493b860e318a410c2752079100e2958402861f0ccc18747f186363f323f7c4d9203a0b9c14947e189b20a4c36147b789b21ed618883370f091e3613c86408f0b1b3415c8ede8eff1b2464d477187ea10620e7c6cb039d1d2e05a8cae8e8311b470582371d951cfe34b919c8e4b0d0417a46f786323dca0d8cce7047647b204fc023013e06c2372c2fb185d1a763ce89c284d3128c134464585f612bc0bb45058c8e191428246918e3a1e74141451d8c861472347c2990ee60a5a306c4d70c191a1e26b91fa8ccb19a40e0460d8d9e1d12156ce57055a3bfa301c71d0275173e26690308b1f128c65f456b99ce433c8f6456989824a9a2b3c4d508c613ea29ec4a309d1149e24f92b48a3b03e47cd4501848608ec75144ff89961ae2273c45d032d125e2518f9e891b13145f94483899a0c1c96c446d8ba63edc11d82391bc111ae35c860309d511361c89132884b10942268e37072638aa226c381070e38b2212cd391a6e0dec69d4421896e1d142dc91c488131b847ea44058b4e1014362847f09163f5416d858e880b0b5c1718fd50906163a200cba5202d0fa633f8220871b17b436343758aa2446a0ebc1db2021013618581d7009a0bac8e8436586ca35240ac8e1086cb053c0a98d3a81270954564824e809b0bc40eb833506160d3c049804d044a327a026c335009a11ac7d1409384060dd47c681c505e2013419a8c47006e10dc5f8830b06ca024c1a7437585e202d40eb82f1044a0a742988365066a171c06e858686cb0bc419a820306162f645b285e701ba2002178c2031f59075e101804d06160cd40eb8c0f236a0bd20ebc20303ae06dc7c642ed965e498c5548b231ad5075e0eb852b01c22da20ebc335009a164400b820306162f6401a8c47086e160c83080dd173d074606a8254809b0c2c1768001052e0cd41a780270d3a1a6c34b8699034a06840cd804d03ae045c08786db06ca0bc41ba81d10c490dd634d85e685e31a741788497090a1a5c2e7861d086e0f421b2c00105e23374113861d086d075e19a830b0342066c02682ed0002075c14c404d85da000414b80f905320bc424b84850d2e1a6432d853119ba0f3c1b2804d132e209c45a8c7b0e363e844bf4365a4a6441c94a436184e2476a1aec4b31fb211a4248841886af0c8412d8fae85e71c747f942e784164a7a163c52d1fb50aee22b84e88573048c36142ab8992065a153c0130022495a149c67f0cf2144a141c4570e0d09fe0488fac84d30bf48de834a836710240d98638847b) (ReplayFast.packedGroup 6 0x6dc80881e3220d457e5e281a6a273380475f82371ddd3e7e4398ac69273117444647cb92e22cc449c422f845e2b122d0c25b0b4209a2117ca8f045e06545cb87cb09423e7c4438889099613ac3ce8f99234632fc16685910c86419621388449f3f12841668af914562bdc26584eb186326b43ce47cb8f962e5e4be8af713be2212563c2cb12a91f2e3e589db106a2e5c4e98c311f3d1f2e3e58f9b026a0b348ab47cb89c21b8c5788e830f962bda4b7c2cb14e908be0ca822e90e70c848b2422f845e2a3c83289cf227221cc2528ac722ce25ba89cc879094a457c89c5065845e2a3c8b189d909424194413888922cf0be412d9270a2cb096c8365163894208bc54789d9227222148afc5bb22b2132c57c5159859a13ac3ce871d24ca02448abc22b036e28aa89ccaf909963302117cac5032a2a3c11789d9110a41961ab897c845f06545479139045e27642708321110a2bc417d82cd04be28ac1a586e50ed2040c3b08ae108ee11448324cc1910a3304578422f892a19e433f8e83068605ac18d813522721fc468986ad04ae12f42c58d1d18d60a3411747e1880a1f842d9913d174520be166882ea29f0b2c42b5139826a0d0c3648405227230fc29a87e0826b0d0c05680a301ba04d289ec3170cae1ab2505c1031415185e2cd86168f97174c3e551399f3608aa89bd1cb0459185e12e86169bc3128c6f051338bae2a32898c4a309422b6a106c3bb041944a6619848c99e3072c01c8037091930c609e8683186100ce7cc8cf0805f00cc0189055005d449618492d899e346cc67851218bae2efa749c4d91d25441e60d85f69baf375c72982371c9d3ede2f291068c1f183c7b347418e823eda88fca4519fa227a88ec4611391441e19b87e0a20311745654c1b840e306a87fc4e1244211140928451026143e681889b284af17e45c08256a1bb3f5435684bd242d36a626c86bb089d1aa635485af1b51436e3418aae964b1a6459250d38942127c56550d188ba299a5e7c3f1179d433e295913ca19311fc8645013a1e2404a865c4d91975431e0a98e68876311941d850c382320d9238ac71524420d640fd854f202d42ee102808ea16700c420c5013a02617da855c05500b246921d8d02f06d215cc1d84bd189b22f44749c1fb1d26405a3c6c3f70f1939ee0db8d528e2b39ec38a50a78746429a854d0af0e29429e1d2926aa14308b47c585c69bab053c6ea507b86d607840334b59826e2d620ddc22b045a06dc0dd82e920d641ec07b41eb83d6405a38ac715202d1e3633e878ca02f07ec80b81f49fdb41ac7f6509994ee4ad448f509589b23fd473d91cc89273b8c77283951d9d09ee17a849304f611226cfc5311b3d388e8d584449727388c0af8b92a0eb141c8b14d459ace055c6a24f599eb241d2844c33504060c347e58f8b0b0e171a7acd0891eb218247b050898c0a183c7ad500182da40026cfcd9f0455421e0db8bfd1f59421671d8d85029a39a27c9c4811f2645f42224f8b845a14cc113463f99ba3e2a249c4930c7e0bd283fc4a30942274283dc3f70c7e31ac289410993462784084883a87430e841ca8d6c8fdb1fb4273506f89b216bc2e08bf1052640725c5c4811715419e84b9038a0cb0fc43718659097a105a5c8c3131721402e8059272a0b3043c7f350518cb641f2827c3f1088a018c85649dd864a0c844ee504d8c86109a823c4c124b140f65d487eea04f42043b990b898eb136463a501f8946129443450178a5e15f276fc16d20dd330617d8cc081533b7c0548014a027081c11647258d32080c392500da15e3ada7fdc22d045600e48354fdb899a48aa7e4cbf1086d2e8e7e48ba29fa731ac1de4ba39746293a362cb810d893f265d18fc89f9b04fc09b8014836b06d41184fc9859a28027dec2cb14bd3ea61658a769f3f0b2c4d94649941e2a943248a949f370d0c2d585b705261f8430e8bb08e5f0c94397879a9f2712048c34f8f84e20b127c5c5c30b62144a76fcedf0029322e6458446851700041454c91a40e14e46488f0097a70cfc5e94f7385960b3450240c5820a031277fcf571cda05546c8496ba44a25aa76fd06b219919061fb86409d97004c1fc8da89d8f17043314ec588ba2c1a752c2cd14893a5622e8ae09cff09dc39f4e0b859a23525a5ca15169616ec3704de185fa49c26edc36b0759347e113822b0a56347a6e3c3bd21b536be09d8a389aa741548d7829c9a7306dc7d6822b0d4e2ff217fcba505fd34ae2ea879a9a530cc40f18b629a4f05a4101811f01de1cfa57ec45d15f92c2e8fb8b0a9a4b179c3134d2188d20eb2079c0f3049d345e17c90289a2b09dc00a4caf87ea32ba689c5c10b5e144a687d1f708de3bd2684c2f70e1d0ac6158863d214d33fe180817899f3142c81340e581ca0ba439e4cf7898e245c67ac6d123e51d6e26688fe8ddf1bbc3ad4cf18e3a3e3a5f6c46917d933a625491a299c30b3451c4cdf8a3e00a266ec69b20251e1e33b82df8f0e1d620e8c2cb14dd02ee19f816b0b7a0c4c1018b65230a2f6416f80bb0bce311c0e8455b820643aa1d5c3ab0ab62ef2611cf4d1e9e14ac6114cd9988e3e940a34cd59312277c56840e597b20392669c30325b128de51b813b1125225e252889697ff2ffc35149fd90aa2cc44fe499f824a19a47e7899e99a304ac5374ccda2aa1e6a664cfcf2506)) (q (ReplayFast.packedGroup 6 0x27240d08ac303361b5425084e109960cbc2748ec30f361e742e9871d0c4e18a42dd85a7197611d4644855308da03043e288ab12e2203265dcef5036223c2495c02d034224ac016842906d2016c36a84e103363d5c23a8c1315f211dc3ce871d0f36310c64ac1b11ddd310e4578971102124ae01681a1005a10a41b484770f3a1c7436a8c43182624aa621c4e108ea3d5a608d2b514e9032e88e9277065e2d4c23080ca838f472c689822d0456081c83581c70a252fe619690fe97c3216c4b8895888530da402d84290f6d15be2b7862893bb22e44b8881c914723147e08918900b128426584eb0f3a1c7449a8fc1114631bc4024935916625c440b48bf93da232449a883f099a31ba1b4c02d034200b402d88bf033626c436a8af90622277425e84651faa169c64483690ade18a42e9812308960494647890293bb00b4250805b117e26c436a8af917c2132c74a84e90f3a1c74495832f13ba3b0a5f0c6d50622304c6088c3f0b763a5424386270c56174c860856f0aea3b0c2fe8663063e3f4463549b187be2bc2461c81f02ea24b245fc05b005a1284461819b0f6e3bbc0d088bf08ba1c84275879b0f3a1c7457c89b113c220ec3ca813b134526c60d88902917f00b40d0819b00b6128423b8f570f361e742328f910e3a26c445f89dd8ba615ec31448bf9d8647b4167832f100a3f7445f49b1834212844d849b78eea20fc6868cfd134d26c64838889256a33f45318d0d145d25d65148cfd1105230e02d88c3005924ae41a89711255230e36a87b789421edc57847dd8b1a0bd23dbc7b713b11f3e7a88ee3047637e23dbcfc115f11dd64db92b511911d9e7748ebd046e37fa147c8c3256a26c202dc05b051e0f6c55a428f805a13643da805b0d9a138423a8ab91ead016e01684d90d9a0cdc36186791d1e15543b384d90d9a0cdc36186790f6e121c74785550f6a0c4434b825721e214242c592b70cc60bd4146828f00b51d9e148921b190904d6166887302691bbe0a7901a8dd701cc83d46bd89763132148c6d11f6d0a2e148828a88a70c4c8ea42ab88a60aaa356c33317c119de2aa86bc8c670c6c7f041d78672075a226c51b08990176189805c80870e7c02145db870e464229ac49f1a2d06ae19083231189042e06e9128805b2b1408583db156a00b4562413594462cdc4ba40998d9210143564097859a28b2016c10b151e04d401684e11206025c04c86df03560d5617e8af68357025c2508af713b22be42d087cf12fa468c25680b1078a36ea04cc4a115ee27642d0897d016202645d680eb859a28aa04cc3231d2a48f495a82cd024a297c61c8a2a812f128404b8af7110a1f943938c42812f0c8c26684e9247a1e7438e8c95110900b64ec8a8f021604d437789dd09da2fe404b8af9005a0be44be402d8d2a1284211890312fa059c80a82cb040221cc74a87630ece30ec7ca8f910cde28ac7c38ce723da49cc0758633025205540a880c30bb6176433b87dd0eea1bac0d58355013200b204bc31d09c216ec0588b4b012e08ac1168535040e15ec03d83b10c4a43043314bf993ba128457c888505f60d5c4be8903202a0b346f08e948ddf042c270915b098a13b408884050d9217a474387e117451ab618b87e12432120435685b324360a4c5fc44db859627da09ec2fd05f621ea09acac5032a1bbc0858a8f09da04d444284db1976119457b8af90fca132c3fe813d23ad32ee2508e9515ee2be43f29024826b0b345cb81351f36455a377c10b151e065437784a109da2be465d888513b20d5c166897d1bc3499c515413d8cd242b409e8fbc99773a54386879d0e3a22147f98ae08ddf042c37784ec97cf055c0c447bf86121efc3ce47e1862e486435746ef8d923a1c1a187e0845f2a341ef8a7e826304c40958a5e8443165c8d1410b8216276204bc4e101622d2c2dd8220812b1ea431783d917be025c04a85930b3a1bba085c10b09422b12085ca8f045e40ac26584eb0f361e9c381887302162f9c0d88de115ed2f9e26584eb116a2f9c48f410b951e40ac26584eb0f4e1c0c1668873021608bc270915f145632ec4be515f9f822bc2815c10b15f132ee2dd81a7156f2d2c0588221956e1232050cb590141042e5478221099a0c8c0858cbb20fe13ac3cd8f950312049438482cd136630e44d14cbb821644c45478221099a13ac3cd8f950f4e1c0c439810b09b21c24815915f1d0e32ec30e897d059a45648ab80b11109457e26684eb0f363e543848a5ea05713ac3d3870309c21b8c7438a75135629da705c2cb14b1042e56289d90442133425084eb0f363e5454787090f4e1c0c11784e110e6042c364915f1d0e2532085ca8f0442133425084eb0f4e1c0c4398323059a1e6c7ca87090312049408589550d060cf48cf89468217088454784a1099a13ac166879b1f2a1c2418d8cc10162123452f810b1455088611788f9045e2314547822f0442128470588b50b42247a705c91f17ce1c842754be785fa1e747cc91a30d46315c70545a186421682110c4a1151e08bc8b38321116a0be412d87212055044620286c9044204445f35167951e136411784e10636457c1f48cbb0d060cf48b18e0a8e7b081410383bc87d30b2c470411187d20b5c8df81a6821705a419e868309b232ec34c827122a60444085873d20d6156409f8f8ea2cb202c59888caa2c7) (q (ReplayFast.packedGroup 6 0xd341438930812b03a406589f103421b447438094819703a4250840309421334275879b1f221f043348f9521ce049467380c1066203a43ce8fcf03421c7441d835906120f640658b8d16fe02440f980e281d303a426684a109d61e6c7ca832d17cd03a607484d90da21c2c1488e870aea250c31540e995f2133425084eb0f363e541968189024a3f6c7c881310f8247b41998669047e06847e782d4804f0f6c133802d004e016c07483c3033606844628095861e0c2c0cd84a107fe02547fc89b6861f114c187840c88a7068441d8c5501950c3e0c184a1061e1dd21e1c0e9005a04c421440e988ee1e747cc871d04ce00b401385ff00b612841a384231a1a0684229840d1076059c266897106b22f7c7d083d90f521a4c1e183cb0eaa03a476c44538336240c7438af908ee32543cd426787b6099a206c19b1189099e016805b004e099c20684298336240a206c6d10942060c0988775094204c4201c3ff0342025623b879b1f2a439c673804709420cc476185e10a821e747cc871d256a049c04a8830861f068418743ffa56a26d2187c4770f363e548738ce7008e12841988ec30bc215043ce8f990e3a20ec093809506b104c6250813084cf00b401386d10942066c1338451223a49dc265832f0afe13ac334879b061e0da623088f2861f3e5419790e7024a112c8578b6284cf00b40d084770f3a00b402d8267061e0c2c1b4430f83360c3a1f7c3090c290c3e4678cfd1021099e13384770f3a1e6c01680270da2016c250830f223e11dc3cd879d061e0cb47ed8f91066647b411f82d58d2a059c3b0879b0baa09ac16a8af706120c0c422430f86661b44185830e850f0afc16082e904ee09e40f181e1050d0da638e819b188624140198810861f09c42ea88890f722bea133c02d03360c3c01340e984ce0ffc31880e907de1d321acccfd13490c3e0d088c508ee1e6c19986d1069a27c419885d516c60ba413b827104f2078c0f0883b01960a1e8ec9136819711dc3ce871d0851009e01680270336128418784511572447406583f109b20cdc7478e87212a0a1c6228e0922710c3e016835909b2009c74785d3066e0684187805b03360d3c23b879d1f320c2c18681b50ba20da21acc02d00b6009c0d0819b06b20c3c23b879b08063bbc0d88af8880711dc3ce8f990e3a12840da92b50616098c418803313690d6623b879d1f321284451881d12462fa448e430f88ee1e7438e879b005a0ccc74385df061e343416c830d033608ec2ea911e847720144ee4027804e016c11d428788c223cc5588a528477138436d84d908a22ae4016911d04761aec82783f12286111211dc3f10db60cdc86590951d2608e606f820d8ece14046f182391bb9009e01681a1004d07ae3ee83bc839346d46078fd3081906ee07180672395010632d81170391009e016819b005a01041f884e100b61b6c013846d037607ac10684e10db61aec23b879f0e321e747cc833709b212844068da917f204945e8842700d21f3c0b0828711a90836016802709c2016c36d8041037607ac35d85d308da0fc426c84a1101a36a45fc813f026e0da418691cb2026141c28685590b8e1eec11641eb8d760fc419b84d90616203422941bb841a138402d86db005a0cdc26c86c708da0d6421f867f2196010401381eb00de33cc1a680df01c21d9c6eb8079047606ec4a185c70b0a10342808dd4837701e411681bb0e7a1032098c32d026108ee2e6823b0ac63d644ba41eb83d6004400490c2841b138402d86db005a0cdc26c86c708da0d6421f867f21960104185913b080601bc03a85a7002a17341068293037e341c2b1823a88db00b402083f108ee1e747cc84e100b61b6c19b84d9004e06d4185880d08da1aec229cda9088a1c545e8806f01c23a847f78ff100f2004c229829b05ea10442c6820e8e2b0c2c19b9163027e436c13881e30bee162c8a9816f24a601e2236c02d09c2016c36d833708ee1e747cc81b50616010426c84a121961b1c33f846d087e44ec45584038e2a100a455c4a1219611dc3ce871d00de169c13192b51189100e0f580e3251a2da42018fbe88db11b4771480da15201bc6e8914319dd1f3e3d486a30c2b0c0c40345d1894211dc3d086ff256a29d430b89548b4f06dc8e58cb31b3e421a236c4d921963d4414786050c12308a213c8d719fa206a1b4c4770f421bfc3ce871d126a185c4528cfd100506ee8da822b037206ea11dc4770f421bfc3ce871d047624d41b4861904ba22d21b4c5970b3622da11dc4770f421bfc250832d256a1f1453a83690c2a08ec30c43698b2e166c4ab4263906225c449341b5907633f44d28be91341010601684e108ea016c36d8337068e01041868ee3036a098c2e8811d1ea638ec1438a2a86b33b8c26c90cb0d8e3d443e7823906b23ada131c1b704c6306c8838507245e171c213426389b2432c36387cf1a0e037468f41b58422138423a82630e9e401c0da811d107638ec0818cfd133906d6108827d036e06d47874041805a138423a805b0db6009c2e6836908da174408e85cd1e9e3d4c71d8287008111b623a833709b2336c6e280dd01c24a343e78e931fea4584356436980b6173427084770f3a1c741b4442999fa25c4492436988ea3d3c6e28f0f0122271c2cd88c280b70da402d83db88c22ad202dc02d08520da402d892b07b6) (ReplayFast.packedGroup 6 0x17ca0c3c1db23fa0af40928187055d17ae19c90628adf17ac2b745d184061bda088c111120514062e991f884430ce40b48319040602c47da8f8b19ba47642f38c7e82270c94490410d8226043410fc0cf01a20052088c21f099a044428082211386171e53a82cb1519088608886170a0213343cd8f95206229d43d38703043e171c67689550f3a3e64266879b1f2a40c453a84a10442009c2708319040602c437b8fb5000229dc2628ba30ba23eac5a546b781a21a760ee82528c6318c406780d1241518c6129921d03ba482a2e3c21f0a021636266879b1f2a40c45274501822214040138617099a18c4191879b1f2a062c060865b1f0e049419c811102d2087c270858d0d2e0c7434e827121260bd42e386e10d06432c1248f8e8d3b009c30b81110f3618c426683231f2a062c060865b0f4e1c0c1668947255628f22c6c4cd06461e6c7ca818b0182196c3ce8f9909c21b8c74391550d3902de05b858c8b8f13148ef85a50fc1163618e8697067205a40588fa51a4e123205bc33902d2080c122873f016e033c0688d14858b0c6410180b11f6a3e2c2e385832329044630b821f004e1384318858d058a17b408842c59f7a133425082c509d20b345158c3b1d290b1619c831d098a0c8c26681690f363e548aa8f87031604940608ea504e2424c3238253058a17ac33e921b24b1191e34b8169063a0ce413882f50412424c0f481e7243230cc8e3458d8c62009c2c68c751f791636013821f0c2e18c432384e10dbe1334250858d09d211445d18e95175a04540708e428b1b191c266879b1f2a1632323c64715f11a7658e8797132d196e19c81690632080c0588c4919ba3e2c0494647a2aa1fac1668d0b1832290c3cb89468c670ce4129921d03ce3faa318c21f151d028619c84bf1f2a3e4463d856b05b608240f38feb0142060230bc21f22b518564b889908ba30c6c1a08203188e17442438017236a16440568f8d0d6610dc0e28651175117461a0820320de46147c680ad038a3f222e6c2f91005087e0d0821e8b4f1174518440d88ba2c121ffc79b0f3a3e5438e903117c10e9e5988971128d087e10f890284cf0cd418682030b9a247a10fc40d07fe087c13383a7113a4a6c44f4575827e04dc30b43a78942226c42b83df1dcd099e10f84cd081a009c280879b1f2a40c48aa8850843f10341ff80270aea0e9c2e885a7099a128410f861509b21ed44b8834d04cd174626685a72536174230bd0ef002917464cb8c6f1635169e266899518de2c621d3c0270b4e174425083a7025613b455843a794f21b341d34615899a1c6c38e8f950f3a40c44e18a748ba3009c2e8804d14851746266813b0e3a1a7458c45a784060c3419a804d0b4e173612280cf01a22d0c39f8277002a472c0dc82268b4f133458c8a4318ca270a2bac4cd066a1284280879b0f3a3e547c88c7b0e3a40c487387c104062cc44b881250cd224fc7e7894c8a0313344e18af0881b2214206890289c72cc44b888a48907132c25084830f3a1c74598804d11a91036013840d15f2009c1ff840d09c613342ba8f950a0216368188a5e8aff1b5488445758e3625c44be4501a2aa009a271c4cd066a128410184830f3631ec3ce871d1662138c026842889c7138c0268a4689c7091406e86328907139c5708c1315ed11b618484a1193d114e5988971129510a63cd879d1f2a1c748188b3114090ffe013842907fe114c236889b1032120c414446d93be112c26688b488a71a64250830d04061c8427684eb0f361e747ca87cd113620642cb8cd32062005c42486ad10ad112e4ef830925b22642214c02707fe103626c8cf487ff1a7c01383ff172d100e1ef890087ff221457c914712050f0e1ef8882874f0cdc628421f94f20e9c4cb409b92e2026c10f43a7a1fa40c216fc71d1c25016e598893c805b266c5988832804f2b144ec802d1362009a016c02700b600b457b82df033606841d384e3110a1f943938af912061b448188e8714bd0e9e25088850fca1e741acc72109d10b7e0d083590336240c442832f09961f943fe87270d6e1ae4873903114be19a42a085d9024a05447e780d71456191c31782df170d0d6626584a109d21e743f28884869b11744c1430f93de1e5c49842d592461e5c45c40958996241a013c02d0342009c04a805b005a066c48c891f1032165c3908bc0851f2fa440c4131884e0fbc5be89188197268409d8838804f009c04a805b005a128426684eb0f3a3e6406540e989420ffc266818320620a3c5f488308197275c4ed8be9034220d2013c095005a009c25084cd09d61e6c7ca832d1fb603040c48125019603a42288af91d2a136419b83f1215a42541069071227103a62288af91d2a13645f74027805a016c013809501d204c2143d2b514c1099e95a894c81d31edc26684a109d61e6c7ca832d031204947ed90cb0d06174c7e780e904ce25ec49f8cd312fd099e34190cb01820cdc18682c1057e156413b90130dd6472a074c7a10dfe1e747cc87970c2e2bca065c6b50f6d0256016805b004e10a407484a1099a13ac3cd8f95012a27c43688e8704cd025604a845101d2128426684eb0f363e447ca90e70f820494334844b0196099e26690f8819706843cd8f911f2a439c09291ed0ba61e7438e883b12e2032c31483a71dfd032e1998f910f8219a47ca90e7024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c07c8645110d0cee138870d0f3a3e6462d858e84b3035c01384e5059a338412c84a108ae0c945dc86731d86174c38687a70e060c942508a3d14020f7c7e092ab134646544a342598942115c5dc86730e3e1284386879d0e3a280446a8259074e0654424425991aa0cec386879d0e3a2ee4334831b0b76164c42482fb02f2024412c44e581ae12840138ce1059a1c7c2728593832a2352272c2cd145a128422b870d059a1e747cc8bb90ce219ac26582fd00a61a8c2c9859d0dce1f4432687ed1089138e0ca891488fb2a8450791931549114e20382d108f910be339842e87ff1e2c38e845709420fb4081817524460f061e08406857f19645e3428183d23e0a12cc22d04560ba410281b920f20afa11dc92f12e220da06bc23b01ae068455340d78476035c013828104b2065426584a107fe0f7c16a84570e3e139446d8f490f350b564748ee714990966140823b01ae009c0ca84a107fe0b5412c442983ce01bc0fa425987be132c25088e9066240844e18fc11fb62d4c334879b137a03042e98f9521ce049412c43ff91d61c7c54c4281834208ea133c79713d108ee06b84e3154e009c44f84a10336245c316845709d21e7438e823b04ce0a0402683ff13b90a063ce871d166210a446c426783361284140423b8942245c316845709d21e7438e8b3112e23e6411d823310022fa436a831104ce114c4ee8c8d059e3f740bb883f130d099e250845709d21e6c7ca82450ff2099a400ca41009a264a11dc4a1122e18b422b84e90f3a1c7440083df106222fc0c5823a9063128448b862d08ae13a43ce8f9910022fa438e8b3112e20c3441888c9134e1b5464682cf1fba05dc4f1883f81f220d632c91c6906312840c58920900324740c589ec8c5b245c2508b111132270c637879d131a1c745988a3b009a0a02271c0d70942009c27084cb09c6069c316845709d21e6c7c887811496217c25084cb08ae13a43ce8f990e3a25c4598880101a620245f4895b048a2a92404ca0d12be0c4c12287cd154520062508a8d07be3f044dd462d8996128454c886307be270c7e08c6f0f3a26f44ae8f99067e034c5f48fe9153a174c1228d011499138e250819b09c61c7c48144e38336132c25084e3112620541ef89c31f821e6c41b8f952062455442a44e38336132c25084e3100245741ef89c31f8231bc3cd8f9513ce244c316903112a1138e0cd84cb0942202441889c318de1e7466688b10e3a013427148318336132c2508911199a20368ae84e89013132c250880907be270c7e0879b0f3a23047ca871d2042439c598899e9013128448889e522ba132c274925525321e7409286690e3a3f3c51b48059efe336236aca4713e601344cc43ef87de2df2236c4a10daa04ac8188ab11f2a0f7c587846d1125200648984a109d21e6c7c88331256a1f148f68a6d10aa03042e983df1f8231bc4d7880112a11b565388a6d224a21522bfc81509c72cc446844ad8f022382241ca910f2e256a06bc0d7032a009c06b81a115362a9c25082d4821717ac323820904a6034408542d58e3e23b206bc02701ae219c0cd889f094212b206bc0d7004e0b5424184a1153e479c274879d0e3a2cc4069833f02d6490c1018fe9141e2d941898bd90bcd120e0cd82d581ae13840d38027122e1efc14184830afe1e7438e89711f32128427182d508a6266443583fe89c70c343e68afa89070a0c3ce871d12e21e6c7c884a10e3e1e0424188a709c609c41858d0d0f721b5445b4483861a1f3424147bf804e2ba22bfc3110afd1eb638f878110111c7e1988c8c8de70c4c0198a9081af128401386f3004e035c35c84a10e3e245c14087bf09c229bc4898a9b20624ad43938b0b0e3a2fec6d7471f89420a0438f82830f361e747ca871d1d362cc44768c4111a91c7e54d83330daa301206bc4a1004e035c379c7ad0ddb20ec44a818b1031035e01380d70dda1c7c25084cb0de613ac3cd8f91100a1e040cd8a4e900b066c54d46ed8942245c376828185022482376c6ed0f7f0a0c3cd8f951f221e0474d88e08ddb29bc4898b1320623e5423640d78942009c06b87bf0f5a1bb23dfc4a10f7e0a0c3ce871d12e20e9c921886b13291efe66a8b1281af1ae406b47ad8336219a38fc19b154d1bce250819b23ce2a943df84e881af128401380d70ddb12b444c883f03162072256c8190662323444a40d7804e245c06b84ad12411416019879c895b009c48b80d709420a064f88b1503170cb464640d78942035c0c582831225062e3ce871d166204a648f89ad11a9035e40684a10662323434a816513ce2a6c58988050f5a11b418487fd0e4e1e7465287c123da439c0c584e9147236bc2a085d9024e04a4061823f02aa054438f87230cde035c3fb82810a0a12b437686f2901b12841988c8d09d61e74402c71d1b5e26b458946338ec632e483644db859a136a25fc20905b612fc0c0863301a23faa3eec2cd14411bbe25284cd06462cbc27486ef24791f3e7058a828f6f129495a479f9c16292201fc03f18551dd625288788ecf203c59888cc804f009c562471590f22cc4510405b80b62092385c4a315b5026e2cd826101351bde5f48a108d8f06f40fe411180f6038a013c111004e1b1c06990231f791bae1658a788d8f044435cc19b151d026e17c8faf05a6026a30bc1db0692094c10587bb0d0a) (ReplayFast.packedGroup 6 0x30041588a9b036e0b1414781b709ba0d0c1898699004e138415280cd01ba08bc7d68cb31cd239b417486a708de072414f42c5825e292a158d15b01ae009c13f84e10dc6125474190bd170109fe06b915b004e128454584c908ae13a43ce823504fd0a3e66381f484ff1bcc42f42358d9230fc20284951d06155490c42218d320d046238203062630348dc80cf1686472c916923281d3128416a83df1531032e0d0819b009a035c62e80cb0942115c26484e90f3a3e6411080e921320a3c57842218442035a065c19b01ae009c1108c5d0196244a110c3131ff104c605b8131174508464d4818b11b504c605b8221034204c406b8c5d01ae066c01382350942132422b84e90f3a1c743cd8f950422323495a8b39059e0304844809102f229d496c88588263035c013823503361d6c0d084a102621e6c3ce8f950e3a27f4818857e846b080c18683370d3217b43688be516da1b0415887248443068405b80d718ba009c06b8ae918aa03a40cd82118942115c26484e90f3a3e6438e823507be0fbc21340e98942115c26484e90f3a3e643cd8f95031603a2098c4a113862032065c4cd08d902de06b869909c202dc13880cb009a3e945568169034d032e0658a8e825309c419e8b2d24321a040f190108197068405b87bf0942035c0138c5d157a066c06586ed0942115c26484e90f3a09f409440cb8942115c26484e90f3a32340c582cf019620f496c883881970c4c01989ee816f032c0988221016e0b12098c0cb01ae009c0988a8b0942115c26484e90f3a1c743cd8f95042203040698b3922c908467cc871d040608441228c0d04fe210437b88088263032c0138ae90336035c62e84a108ae1324274879d1f321e6c7ca8203061a3fe419e813116720304127908903ce472c5a182770e4904c620181308197009c06581a109422ba40ca82a6836b062c47640cb8f7e032c0da42f78276219a0dac4a10992115c274879d0e3a219c5988a0e8197066c25084c908ae13a43ce8f990e3a035c0138c5d09420bdc186845709423fe4065818b02620f7c46940cb81960f7c0da42f782761bb2153c8ed031626fa13fc13b10ca464c434426782ca0fb47ee81750206114a11ac8171662234a085c2f905ee252a06bc2350216035c2508027162a132422b84e90f363e5494281951241096613881b7052e415c596423b816206dc7d69055040a30cc03781e1239108d6085889f0216035c0138235162a1284264845709d21e7438e810b12e2265a11ac6eb1d4a2c5425084c908ae227c274879d0e3a09c41898f8901f24742085c0d70942042c22b8bb90ce61c7c13f8259046a08ec0ca88e08477096406b827f021608d425084570e1a1e9c381879d1f322ee4334871f047621cc3cb8267054e0ce43239010854f0654462426783ae164a11dc25901ae09fc085823509421c7c0ca88b4846b128422b870d0f3a1c745dc8673046a2b1c4b88856846b128422b870d0f4e1c0c3ce871d177219a41928235047621cc955897103ae20e211dc23b054e132c91f826725b225fa153c4a108ae1c343cd8f911f8e264211ac4a108ae1c343d387030f3a1c745dc8669046a21cc4b881d7107508d62ff82350476099e25084570e1a1e9c3818325177219a413e923f069609943a787d303ae48fc25084570e1a1e747cc8bb90cd624cc40f858f0d4a0ffc2ce864c846b08d411dc3170942115c386879d0e3a20a41ff8f89107e260a11ac3250942115c76185d90e1a1e9c381879d1f321c743cd8bb90ce619c4335827d0d2a48fc1a58235247e12844bf88270d4a05947c4859d0cde03ec0e8c6f90eb1042e13f80d7004e074412c80d7004e08ec18a84a109c2042c3b287691f321d8438689890f2e2c4c58581151069042e11d827109c20a9c08589e71312055c0eb866924e642443fe8f990f2e138c82f8b0a82170c540b4832509423b0c2e982670d2e042c4f3426789421c343ce8f99177219a40eb8267125d08ee19d823b13ce22540ae81d70c8a19a4805423b89422ee438686690f3a1c740eb823a8677128415387690ec21c3444a83571bc90a9e439897884ff096406b84a1004e0a9c19d81d10e3e18b40e884a108ae2ee4339870d0f3a1c743cd8f91064a3b0c2e984e51366080c72287ad05f609fc0bc44e58942115c5dc86730e1a1e74272879b1f220d1c7e386d489cb499c42b83ff14cd0cee153869704b2035c250802709ca115c38f870d0f363e4419d86e702d23e940ca89191f8e2312373c4a109ca115c386879d0f363e441a386e71f8e115c34b84e10dc21e542378d031f4a20ec1ff89e08dcf128422b870d0f3a0d1c36ac4e10dc2226c3ca83ff16050cee250871f067618b60ca8902867716ec93384a108ae2ee4334833a89cb128427284a10daa18b4138869706261e8c4f3462d84e2132c31687ff0ec2270c57e865916591b56192870d1d861e6c2e98f910c5a46544f3462d9f8e2c32272c34709c2499c2dd8b0b177219a455b833b836e32cc5c886f5015a40e48cf42a784b2035c0138ae9054e128422b870d0f3a2ee43398a771f320bf42c78c570d490a9e2508ae908ae1c343ce8f99177219a438f833b01620a9c2724593832a231a272c195123d0a9e18982fd0b1e1a943218591238e0a9c1168ffb05c61eec030919e867709c4250870d0f3a1c74189833b036e)) (q (ReplayFast.packedGroup 6 0x4f401b802709c217fc3648405178a032c8ef8a150a622e942008cf10bd204848cd910108de3dbc7928f771eae3a7c29d802b0899099e01b8027009a06a413184a3150a0b345114263816e08463cd8f9504c506a60d48a80809b0684016c13d006e009c026802d04ce21e456882830f3a1c7413f8f891fe603e4108427f84fe2a0a147c67b174a486c89e427f8d320c5c5ca86cd1ffa12542c58681174a486489e853317f9099e01b802710f2129413f40d781ae210c082887481af04040818a1a805b0134270802d034e04f43668d0c805b013409e8037005a210c166885d06221b342ef405b8bd21002016c037004e129401680d7016e1e6c3ce8f950e3a2cc402d40d795021bbc47a402d894a013409e833d0d3200dc01386cd0622035c56880b70f361e747ca871d0ece2cc4646818b16720b3c01680c11fba286c3da84bd091e31f48ee864f0caa091459585a517b9035e252804d027a00dc01380d711f22b4405b818b0f3a1c74016404d806e21e49258027006e2b4405b828f009a2b6c3ce89ad0f3a3e644b9878915ad013601b8adb051e04f4133924b004e00dc0268ad1016e1e9c381879d135a0a9c4b98873046a273a153c03715050a3e9258027006e09fe56880b70f3a1c7438a4267809a456a131ca83250a23e202dca07250a1d9a026c19b2496009c01b813d15a202dc3ce8f9900b609c4131826710f6203c300818b104a0134419426784e20c2c05b879d006e1ee456d42638616492c05b879d04c61ee443b880f0da244240c5883284c72b6447d86d12212062c4e8405ba496009c01b813d15a202dc3ce8f990e3a1e6c7ca8767191a062c59c82cf005a0304634826304ce2cc40bc8a23012218043528beb00b5099e01b887884c7492c43c8b31143d08be22b84cb065619cc11784790bc1092e252871e843b132c38d871d0e463e443ce87f723da44bc275413d827a092c10e803721a6068454187dd019a382a125d131043908be3c0812f085d08760138037043a2b4c09e80b70f363e541178a87250a065447e422f834204f210ec13d006e1efc38f819511f106a61668a1c827b00dc3ba803710f2009c01b81a9027a2b4405b879d0e3a3e2407c82cb1fe61c5452c8211857e2b2a09ec87915a22b7409e80b705961e7438e8b311fe63e6422b832517723b0c3358671043a2b6c52c82110d4609c462d8972843b288c02986a30b02337a108c325099640a438680530f3a1c7465a41a9806e06a40cd8a82835300dc3ba87bf006e2b7438f88f8830f00d470241299d0617946418495068605ac34c86350c7a30fc17a820f176e061a06bc31119ea11fc06540b789920aea01bc037032a02dc250802715d2132422b84e90f363e5494289028197101436482ff0b663f5201bc129019600dc05b80d7004e2254165821110ae1284264845709d21e743d38703105221cc11783c310761e8437f87470496166c95582610c320b4c10e856303524292125c4a10992115c27487a70e0620a4439889b045f441441d4129816e00dc065802701ae2ba4141879d0e3a1e9c38181290c8a03e41658ff309422cc44b88211045e3fcc4b884a1074e260c56380d316821e52117c263124a0afc49641298c8a03e47f9897109423e7c1d382bf1305032e44280b7006e009c06b828f019604a42508457099213a43ce871d12e208bc5638995089608d606985ed240908be2508457099213a43ce8f99061d04a625084570992035627487a70e0621cc4be4037804e035c05b822f15d20d1c11a82a7051e00dc0e482cb13660d0c0b5831b04e231ac0944037851e05ac01380d7016e08bc1a3823515d20a9c18d824b105e080c392803701a60d0c07982a4806f05ac18d8725040613741a18cdd04ee328c6898fb5045200dc5e980d5055d092e06b828f09ba05ac2508027016e08bc5748457099213a41a38235054e1e743c5871d0f360c6c34c826716624994165809104fe1c9415889fb097a092c06987f11f6a0a945e486a88563080c1a1816b063633747da8ca31a250a9e25084c909da33020e4c34302d61a640e4423589c21b2461f85bb080a0c6c0d38235092a437431a85130a5a18aa117c027016e08bc57b428f842202da117c22f15d109fe25084e90f3a1c7459889a2845f1284264845709d21e747cc91a30b22163c32182cd20ca1284264845709d21e747cc91a30b221f948ac4211868e456a0c3cbc9054904c65c085f70ab22aba05bc0b7151d0336138905e816f035c06680b701d206845cb40e98d9a3162066c0cd032a035c06681a101d204c4476821117461284264845709d21e6c7ca8b3901820d04262831d03b6094c6318186842312841534131826203a406681a10942132422b84e90f3a3e6423e413181d203340d080d7094204c4364831d098a3f542d98405054e0bfc5d1413181d202dc06681a10942132422b84e90f3a3e6424140e9819a06840138a9a819b02dc2508027019a066c54584c908ae13a43ce871d0f96210425084c908ae13a43ce871d05ed033627081a7016e035c62e8b96819725e457589df10fd02de05b8131019603340ca802701622eb490780d7042203a425084c909d21634476421189422a2c1108211256a23b2066c0b70262032c06b915b068605ac34c8027019a072610180d3100a0a92066c02723ce09fc06b915b0626) (ReplayFast.packedGroup 6 0x11742308977204e25921a1c6c9092a13042b484050b7218d43318b470c550a0e2fb8557088909a612d9028809b01345154257862e1862026c04d13b1016e0db874a809b09a4016804d00b606a605a80e58b8a32ca02dc02d009a065492d805b01ca221419081a904be0d2c3b4876105062ba20d4c4a5068e07548ae91e916190396026819500b630bc44285bb09820c84072825f0dca03e457086591fbd039626083471606075432c844d0dc901360d4804d062616d41a18699068e05ac27086e31d0612542aa80e51d06065426e83430d3205ac6178257229e0c844b7825f0dca040c2ecc2cb14cd095e5dd83b704ad16ee19081030dca0b2c12d825f12a516d6026859b035101360d485fd064212942da84a1009a47dc1f284e904b61e744ca841fa512260a026c04d083d12862648ae8883f129419083e509d2128412d879d04e226547cc80cb19d6164420f81332275013625284511bca21cc5da8769009a2c4a2dacc2f1f79128619083e504b62b1a169c5b50c5509a613484a105a60d1c27086e1064e00b2250c2d3005a16ec8c0446b9f8e29d43c0889285a71764316846b06420d1c270898104b61284169462d88d600b419085b9132e439412d82d28bb3176431681950996496c387889a8c5b176426582fb0e1e0c844bd825b0dca05741f245d98bb217f60ca88848bb3132c01685b921ca0c844be8e9504b60f92235c195113d09a61348af885a71b940818ae484d309a41698195005a2274235889b06260d1c27085bd22fe081c31685fd0a9a1b7c31542d3805a09a42ec832105a6132c17d870f15e10b4e189834709c218b42e982d309fd18b636f92d08bb300b405a85d90b7a32ca2ecc4cb05f61c3c5794269832a48fc31682690bb22604387897a84d32be443987631f223f1c1348af28c5b25f457c85ff04d22bda311c4a51d8613fc0ae92908c3319643ca8c3d0dc1177e65b92648bb3132c4c045a1894a127c44642698b4209a22d9c22f14ed125e25192a9127d0f962528b3a817b16f405e4269864221cc12d87630ed2125c1348f910ec2147c25184cb24e61c3427584e70c5e118432683e50fa916762738a248b3702d42de83d28b27314c2ea458d8d0219ec2d483d28ab3156481a457f8646158e25892a88ab30edc1e990b70d79153e2a783a18ab20e841594559871e0e6c1ce8d708a9f364c6c2453b80c6050a131c00b04c513b603b80710029123e247815d02be3502247ce4102b2365a243d1ff16f238340aa8d3483cb068418d81b71a72354c056848704e60792243cd39036e2cb477986510cae081c28980e11f2e47220f2c11b21ca196469c8b2d239609d40378d1303ca472215cc487091e0ae45b644e580120462094c49b0d523de202dc6c900b60c5c74180990bd204a2271c317194d10162dc86c9080a1dfc64082d70bd21b042a7862289b7033c90e441f81560f4a1f7c31720e61964872896d083e034c1f7441fa4723ec45d443ef88a60a9418b8bb104a61ec420f43119a1a09c4188865921ca2f6c876923901da42741f78252885f13040eb8403085e49d2250c6e10f2911f623e923289071964840447d8982196408b911288130c5c204442f862e0d0432b842e88a7114c2d685bf207a0a4c236c65118f1114e26092751732411c32b85f10fdd113607c8fde885f19442178ba920220b9c0f49218889706247ca87632555107e4b6834109821a5c173825504a60ba417781df17ba40bc1f9841e885f130463182e71749109e38e87652555100e2d685bf174910062df9046851f0c7426291e119e10526170809385d209d404940998d9230d404c405b880a1b2402d81490d020a3a1ffc5d704be3bf20e2c31b040608a47da83410d32311c0e284370be217bc5f8848724b10fbe067801487bf0a4c63c43c3864630221d3c5b70c5507e618481f886773e9c313430f836e3eb4843877320a906c6192871b0e3a06c462f42ff974a1dda17bc65124350ac6158836e85ab3f9412942d380661ff2162c0870116038a15fc08701c50aee18d85c10a5a1aca153c2a71ea10ace7888f4d072e361a158c19f04fd0abe10183391cfd0a9e5548f1484ff155c857825284cf0ed42a883ac84c7002406c4211824a2d7a09ac2b317c504a624a81290d1900b601680e9006e0b2c541402d81d200b401b879e81d304d40d480e9027906a601b80270352084456881950e16098a108c1a1035300b401b87cf0336492c0138037005a2b4422b8a59256a23e209ac02d006e009c09a8195033606a410884db140d084634882cd10b904d609a81a1005a2e8a09ac02d004e00dc568845711f204d41648a58826b27dc3db8842825f04bc09688dc8197128c8d1404d8ec202da016c04d032a00b2026c04d019600b401b8027026a033447c8ad121a6099a02dc6c9080a1f84283805a826b0134065802d02d204f434c8037004e04d410888f511ca23ec91a88f7016e1e743d38f990e0618044d588ad1f4a22ea108c135009a00dc0138ad108ae29fc94284ed242504d601b88f9006e032c09e8027009a00b4568827f026a17b4108427f959a099e6468323150508465d680dd240904d613f8f950ec61e6c05b84a3159a2a1409a907e8197009c01b8267009a032c0d48457042213b423b427fa50a26e431c4211804e00dc02682110351032e01684c5063a))) (q (q (ReplayFast.packedGroup 6 0x2fdc05985ad08f21ca47ca80f91b9e1f8438c86fb0f36058400c8537085a2d4423b40cd89c21b843ca86c91a1d00ce02684e10066069a04cc8a911ce384c4054033809a00844ec8033013200b418b8423019a47dc19e8bf703330cb4211818b025a11e437e8669233e4a0c8084099809a008418b89d9005a108c0a284e1182a2fdc05991f708de03e419684c9031604b431c84791b461ca47ca86fd0e321bec3cd8161085a11dc00c8387185100ce21186c9099202648fb88ed116a00cc4854099982a00b2019c3210a690086019804d0132008455e89170d82066401681a1040221fa0ccc1a10d820d5448a8815033200b2100c4e305050666271875c8043276402680990066080401b8199122600845678b0f0342224c27184a3099a0c2c28240218332244c016844d09c600845754199834200b46728c03083606642d0825d177e2c4212ec1a1005a3394601841b0b4244845764037877e00da100c04d13b202640198913005a113412e89790616116c228820115fa2ed45874201894a2bac1828201065a059c34987890fd61fcc3fa866f0e921c04135893b1c9205da22dc45b15cd138e270845116162ed4589445b894a1334274879d1f321804575425d92f21134573825d08b609741828201094a13340b384e1162a3f1c890875f0ffa2c2c13587470f2a138c872445b89c21b343ca8d0e889b068443f441f96121134450403381321bdc01381a100662af4952841f050611843858af68507133414184a309d24ad43cd879d0baa297a141c6e5099a13a495a82830f35107e01392a51d2a168426684e90f3a1e6c95a841f0506175452d441f899a13a43ce871d0f364ad414185d50f5e2142141ca6119422bea019c03313b1087626692b5043a1fb45ef894f0b32299210ec853104629d422d884e83cb133444784e90f3a1c7495a8a6912ae384c42c4033804e068414181e5083e0874387845d061621f456f8ae500661ff48f7421d804e1c3c251832d099a117431e887d15be2b940c4830902a208740bb463d8e561ffc393871d08ba1be48f78ade883f128c26684e90f361e7420f85d586160ccc13885d5080b1ee444441e5804e068420281e515ee106e6018e9483cb068420286f3004e079419344058c7a2bdc2288027080a3a5444287fd07e21964252871d083603e40bb830512f918f631e86f395e62bec37988868c7b009c26686ff090643942c8863d094a21b4413888911060f843e4463d8dfe1e5487292b5099a13a43ce87470f360cb40b3863d11062bd44bd8a5d0d2a080418283330b2518f689088891302298c100830504ba18f237fc4cd0b4213a43cd879d1f221c7437c855523de25f47098ade8df32b944448e13130110160138e95090649dc1a6d1ef15e10a0e01381a109b20d3405a91b5080a1be422882831d291be6251832d247a0494649841fa56a2974010885085070fc425d896b0505101601384d90f0a0cb420f83f1097625ac1418451110e1294202428387e213648288293050633ba20fc02709b21e14196888f1d2a101691e92b5024a107a1a6c02709b21e1437c834d104e25ec2028020869b1be401384d90f0a0d3419686ff0e1f1184385c8850e13409c55a46ff8946133491e84e9024a1e746498f990c02304237cc02709b21e1457b441f992629821a6c4cd111e1be437f834d09d21e7420f88268dff223c2668e9509d21e747cc860115e11be644784cd1d2a2b8c44384e90f4e1c8c2da426984d2241a061c0c3102d1bde02689028c8f009c2288e810c8e0da237ac1a110311bce25291208ddb448449042698bae240204cc02d01322ba206ac7271f322ffa058c6ef105502664ec80b104d22a3c04c859b01aa305437788848dcb129444e40d58dca035204cc4e10132095c5648c2d0b42035674a84cd01a909a605889d9009a09a4489465f862e1dfa134c65f04d11b9e25184a5103509a647686e70b363a040238321116a1c8448f830704d1173619085cd04b622ba2e6d02907ca1732373c8ed0b72439404c8e811592248437386eb894a127c40946e7985a1c343d387030dab21cc45a43558946225a061c8030c02206a023c4a3093e2432010c4a5065a133491e87c509d2011c061879d1f321e2401040b1809a2764058915a81cb02d465940b192061b5457480b1175a03945478af1065a133412f8e9506aa1b96251849f15c50d561aa902881cb009c05880e48dab240c5748a8f0daa009c60a8af1065a133412f8e950dca1da43b0853d032e2b8a36ac6d50dce096c12f897a8dcf2bc461d832d099a3a5437287630ed23e547c8876103123f1c0cb812515ca30e43848a5a8dcb41b44be46d59876489c5508c3b099a1b543cd819715111b5619684cd1f2a3e440c48fc7152604940958c3914951b26364825f04b622ca364c8eb04ba22a222dc45b0d9119b6305861119f500a633680288d93128c30083e12319141628284e88b7716ec12b46c1a54a00b235cc15d02ae43aa039c57300e60eba340c68503c62aba33dc451176919ce130849f0ccd197e60a915a8cab0c5c64d464789760fc4840921120a2194c2d48bf28c7b09c4271462d8a1e197a30cc15902a6385a2fecd4f029e350a2ddc6c90f2916d670989948b1712446304569837e4932098c1310b161ab22aacfc7113511367098998809b013435c440592fe) (ReplayFast.packedGroup 6 0x17bc2f8868d0ca600b4211868d0c762f542e483fd032213840b583bf09762f0c2c580ed02c6051c01e841708e60de401f80bd027218442e341399b4230ac79640f3805a0034030842304fa0064270808502661a2c0c180f308ae066411980039c0e3ddc7a2804b0a8e000c84d877d25920d8a079c4bb02661a2c924833f08e601ec0cc83af00e6161c27740738ae615e4289403f9bce35a401f8ed8801b09f400c833f00c2108c2708085026603cc006812508de47dc03990391d0612540c685f10cd22f543cd868d0f1e18d428c8e831a0a2ab414d83171f8a3dd47ab92c715bd04ce0ed8349027204cc10481bd002901ce0428061084647dc270846f1a0a09f400c833f01e62ab4016808500c2108c8fb84e108de09f400c84c900e60d564478333841e13a20c0cfe50302094a16dd24508e60aae7378f4508563dda039c795062e1a5c211833f0466130435886af0b5a066432892191e8a14dc15582db032639bc2158f770cee01ca16dc16b20910aae7a28e07079a4b243e18dce810b0214016426b97520fcc135418d85561c1c43e408584fa0064270819b0dc231c40c6827d003213840cd86e30dc20fbc030842304fa0064270819b0dc61b84217833f01e600340ca83172072302c04241bd837a43a482a42b985d209d45d4825085071a6434b86da84d740b493f8ba884bb077c2b981fa81e70ba407940618336018211ec4652172008411e42598f3a1c743d785b4847b043c00a423b851a49d2111c30b2211083e3ce871d15c22214709897c8403034c26e8235181a17b41c682a505d20b6c12987b10aba401414d41b5862e16e461e86570ca2179c17382530c4a154c90c419981a60cfc7f28b8f0303093c7dd8fb90aae0322098c0d3067e05ac1018313203202d45ec823c822b122c86483d101c2161c1d7852b0b9103361018313245902f678d8c2b1b2102de5fe824e816313b41d6406180c22ba2042c4c124ea2e6432b865124322ea45d880738aba2e3a030c27d0032034c81180479f7a2a3a019c209219900861f890e0803732c46a54019804200644ec804d005a115c185842300360cb4096863903161cac23c84a3094a1ffc37e8669008e0ccc13881991f9e2abc8e382971b9a01840008143002605b491980330cb23054443403384e2127c252830b00e64a9401981a10aaa2242039c49d111e24a4042404788ae006c196812d031611e437e8669093e128c0168423028a011c9528b0500e616cc58e407386160cdc3688c171cfa1b0c2f4848b184a40d42d4822317b1011e0c584a5094600b421184e1008e44ec05387950d9a01cc19686390e561ffc0c584a5084611ac44f40a783422272023c32d0c721cac3ff818b093e128c0968457084613842378e6f160a1b345818ce3160d006e016830b0036011c95280b104e2029c5c480b6814f02c4138802d008e4a9400d830b0846029c05bc6e7016e247c05cc79d0f722062053cabd04e20c2c0b48bad022a3074053916900021ab48b08223041e143470c8aaf03de1892058c02d008e4a9455e81a10dce02dc48f879b0f3a4abc7c884ad1039011e00d802d09c2011c05880b9180602f205cc0b1008e006c016842309c202e405ec6db1a1902e613884bb06161a5c872865912da16442d68bdb21da0a640878cc901722f2c841800f041e005c35640b983c2078c00a8b210772137c5e140b1808e2384117892080e72eb405c811521ca19642d68b73083a11cc8538072808f006c02384a3016e1e7401680b117124abc40c40b1894602dc3ce8f991232180445a40478036247c3668794803700b4185801b254a011c05b879d019a02c413880bd123d033655e801b8036115c0d086eb0dda2462058c0b1121e08bc46f40b185561e6c7c884ad1241006e058801a817b1ee437a40b18342242c9618818803700b400d8033123d02160c08c370a220212019c3370d320c2c26086cd0572477409884031cf9006e21184e108de051448f84570d9a006c7374019803200844ec804d0065016e18a8bf6806700b401981b5064208040c5863909463e543b18873017a305402d80b0817b062c06680bd111d080601981b5005a08ec60a86e7016e1e743d3871d1f321c0c10085bd04b2413465f42598bbe206a11dc033005a011c05b87a70e06166c100c0330daa06d601688ed0316407c60a8a96806700b4616802d062e30f432c8033064206d40c58639093e3e543b18873130506d60168317187a19640198457099206a437585cc83532b24016403391da062c24f8a94803300844ec804d003200cc0d481b50402062c37784a3110d080622b84c90dce02dc3d387030402205c618891a84030c8412f89ab07ca206a0dacb37036a062c251849f059608ec53441b58626011c05b879d0f4e1e2c38181b512120b2c12c8a74836b0c4c4d582cb121a096447141a9805a06a480f818b016e23bc405879d25860c2438e8f9911ce05dc0bc86a50d4603e404885910c860f5a0d4cb37152e06d2019c019035200b200cc02113b2013400c915b006600b460a80cd865a18e47ca879b0ec6062c15584a3152e21cc4c24033805a00cc60a804680671b2405b879d0f4e3e64381921f11d622a430088ee8033013427081a70066008421189d9009a0334196842309c21b843ca846f23ee13142048317099204f4096818b0c72)) (q (ReplayFast.packedGroup 6 0x3054001827d003213840d3830b066a00cc0a2913b00c200ec1358041009e077412681308077136c35b80ab002a045c03a803a80cf4ad44284061a2760a0c36d90e50cb201842c890ed05360a6400b828b04120054068818100cd00ce2708003001a30540d3827d00320cd418584bb05060fc40448191006602ec28580410ad2013c07982eb03ba48cc1dc8b248177064405d857c8067064419a830b022a06f406f806f01c248c40199233002a208407940bb8322114c19a908108ca42e432985590042043c5d480c9086d022614186db21ca19642c885ad002e0184876829b05ea043c104801501a201bc0ee8b5c80c343942c8801712da0ba404980cf01a2037423e400d9d2a02ec001827d003204dc1a0800d04e210bc0ed81d71f0240b46e691e3213a48c40b5400d84fa006409b83410176000c2708145027e1b8c18581a1111e05a43ce871d1f3200340df804f03ba018408a8b7b01c2022406f803317ea0a62044d03307a5018644780030af2435407c80610332030a030cfa103ca240a027c1bf03ee07d429680df00c10036270827d0032000c05d8137028a04fc37181a106160d042378283009e07740ef800d00f2022406780df048e48cc08a92150af9003613e80192452077c0ee8003111e05a43ce8f9909c211bc04880af014a03844818bf5001a04cc2be821d05da21c2099c27d003248a41d981ef0532190c0bc408983be0774088803300f215f408a9233041617241e9404f800602ec13e8019026e13840a2813f0dc6068444781690f3a1c74185834105060ae409980c101a2037c06e85e303f60bd4849804f011231cc80e920101f206343e282cf065205dc42b418d8006240a099c27d003204dc1a082b9000602ec2708145027e1b8c0d0888f02d21e747cc830b08de094c2f88fc5026615f40888bab01220ddc48190f30536190c0068179911e079495a92971045003638e8175001905a60c6875b09d104fe1a083170d9a064c0d38169189602cc3188ba917b20824044912902220ac40334137800602ec27086e10342245c2d0833281771384141827d003202ec22986e3061605e48658c93157e04dc09f81970bd505e613e80190176138422986e30322068418584d90506000c0bc8475039215f4295925d21aa09cc83390f3200602ac64541c98322068418584d908a604540de80df00de038486c803317ea00541fc8445088e419c900417984fa006405d84e108a61b8c0c881a1111e0d04141800300f606f42bc817905d209d485182b91752144c0f78ef923420a74060859101f2240c26687c509d20b3c194879d0e3a3e640bb86a510b105e613e801909c20a0c05d84530dc601ec0de857903220684447830b09b20d040e485110cf20fdc1ef8cf90c8608040bc8448840309f400c84e1050602ec22986e300f606f42bc8341061606440e4851107be190c33c8cef19f20fdc0d0888f074636a40bcc3d3024a024410084cd247a13a416783290f3a1c747cc81790d462162100c88f000620440018200841f166463b420186b21e7412c87b91219072632e8bdd186e333c14c41bd86160d0408a8b7b03f6077491881bd04ea2fd45d484da837b06441a08bdd05ea19e41248cee833308740f241918be219fc67740bb89c21b6c0c986e104fa006405d81910c2e1a040ed80df0afa07ea0c8c27109820cd40c8868103b63e0426d82e70ae9065e05580788177066427086db0326130413e8019032e02ec7df857d224e154c2a88253220636fa05dc27d0032138437081a10332065c36d84c10616000c08a80bb01be01bc070803307a60f445fa903305320a6c0f6906704a63f0c90640bb89c21b6c0c9827d00321b8408a84c103420cd41858283000642a40fd81fd05da07740ef9231037a136c1738bf5002a4864289829b07f2190483384470cd2131c05d879b1f2223c43e08abb0a4e29520cbc19909c21b6c0c984c10dc2068413e80190616000c03d825d03220b9c90c851318f209d43348299076a07bc8628196837b3eec7fb823b17b9066627084750db6064c26086e1034209f400c8283000601ec12e819105ce496490c85130b2209d4320801708722f0c33e8669057e03040cbc19712162cd444887b714d5065e24f8199099a2cd43e2819706521e7442d82df12b1066604a820f032d064603d825d1fee06420c9c5070a1210020c8c4ef0be505ae1a082711682454c0ed81d71f02082489a9200828f12ec83e92c1028e0f3a033c06f03ba019a0b1c3250c45051e1f985a8827344543ce413182620052099d2bb03f504c60558032822b01d436340d38c3217f205ec1591c7d02ee0cb84e9094a21ba05bcadf0206220a030c1f103e602da006d29307b22612001c02d04fa00640698003026645aa001c00d017a195413e8019017606540698c8300c2108c0c1823309c21a2c0989249022a491423982b1000504c621184c923ee0d5208ac56f0b52321469240bd817a00b2079c2e90ad2032205ec27d0032034c030842309c2003413e8019036a08040cd86de810b46dc736403f860a12940bb400d84fa0064069819504fa0064042806108460cfc00682a5032606648b5868b007e1e5405e802d08fe0cfc0988114817b108c27082da807f108c270846f23ee0aaa006c27d003202141118061084604cc006879501e61a6474184950392) (q (ReplayFast.packedGroup 6 0x21020bbc163014a00ec0b4c0031485058e01d809902c605a40d084570992128c274879b1f2a000c5078003250a23520b4c03b08ae13240b184a309d21e74001802d255e21220b1c163005a00ec0018ac91485058e01d80990006058c36088d71096092c523416380760264001813f1196284c1258840827f00ec04c800310921bbc46a4099807601340018099033608d45d140998336026401d8003141d026601d804d0006065422b8849148a1294117816317720264500403b805a04fc05981770606128c22b84c909d21e747cc86a50b2206841df82cd007504fe0bc81770606128c22b84c90d2213a43ce8f990d4a164409f81690da2189c2f6818d9032062c41d417982f206840c682cd154d06360bb84a302f206540d0871f03030b34476417982ee128c22b84c909d21e6c7ca8691027e206474d889e827f066c0b440a5805a4a9409f80a482ef1a440bb86c1014d05de0b481a9059a2a920b4c69102d105ae166884c82d30b3443340a5805a138405281a68113022454640e7a2662a4a01fc2fd09461334655803f01ce1e4a0a4c6990682033462381c5043e16442e08149002e3e8a09fc65f068504e622883a0819b02b4066413782da0aba00cc27d003104d60eb916282670c8480a41318d2e1aa208fc11f0239049e23f8f92822f0c4c73d411582da3b2a087c69b056903ce591823081ab09a445e40c9819236c410c8daa81933a7459f8ef08187133409c84e881771ecc1b3403f894600fa05cca2b0f222b82052c31d0efd027618e91df0b5a466a04cc6690a01024e8f685d3179902261f08a7a80c30984655405b899a13a466682f9099a13a4333872f04c229d201fc66d195500ee1e98a8280533e54873400d8d320d046238313016a00348da8724801b0c4c10180b5008203341168f8b00760052001c00304fa006401680b505e1000e016800300c23054049802908ae003413e8019007e47dc16590d118ea3064762403f8c8e244a014c00d04fa006401f84cd01261bbc1918029094614f495a9203191a48f43ce80c1024a3e64065858f012a022402d90df18660d8453c85ed0d39025628f8bb91d86150431785810f0d022642b8c19011100a601f80930dde003413e80190052025460a805b0132127c583865f160902663778095256a480c06090df18660c8c91e8125240603041b08098812b227432f889e8113215c44f8c75112900a6049803f0052003413e8019012a3054044849f059630645334089805209f400c800d007e024c04a805b06464ad45dc9203247a19a4060812521be30cc0448099836a29da04ac6ef09c202542d085bb1139025619186ef256a2ee491e8669024a462442b409380522a3a044c33903ce3e3a01fc003005223b4030803f09461c84033c4e90f3a3e640658591259501860148060807f0034001803f00ce247c18a877f1241019e001803f182a019c24f890a80cf000c014803f001a09f400c8ac911de2ee433482cb03ae238a01fc03f00062484001800d0cbe241201fc0290006138435a803f04ae247a01fc4cb0dd613a43ce871d013220647f9890a8053068401f84a3001a00a4033845101122af4049867b1052227c1838bff1f323292049c271061624e465e8ec48113019c2288029007e128c00692a51d2a02244148857060e03542e740898976118422b84510946138c1f8902703f2022452940678052133401f84a3001a09f400c830b09d21e6c3ce8f9900ce024c1388abd1a1a45543dc8041105a4a5c3218bdb21da043c00a81e723b6427402a861f03f5024e006830b1ff209f400c8335007e00a404984a3256a29e2049c4cd094613a43cd8f911f2a1e7495a8167066231ec87391ed0f8207fc093885700f315047cc87a90c5e3e64349830917be1ea4337851f0b020742033c4cd094613a43ce879b0616019c1388abd22aa1012033c4cd09464ad403387ed14cd019e2518066805300fc001802908ae3a041b48819204e244a014c03f0946003413e80190616000c03c802904e2024c67b80b909d1024e13e8019000600340208abd04e2128c185809509d21e747cc87b910063a643218bdb21da043c7e68092805300341858ff9007e01e41fe84a304fa000c04a84e90f3a3e644708921116a20641958e9917be3b0c2f0859f0b2a15040144079801a000c55e8819121602543f6403f834200341858ff9013a0034952827d0032029402080c300f21b9401f407988ae02ec589403f84e2133419a830b09d21e6c3ce91550e3a22844cc803f252603e404891c722d2412c32980010bce427403c8bdd03d22f2c129812501824822061c4cd0186139c58240c38f361e748aa871d083d029604e800d254a029444e80c30192115c27140c9a54a22742528286818709f400c92a5113a129402082870177114405d804f047a13b46ed40bb88c22b02052c40d03c9027600692a50006247a049d1db0029022639385ce80c3000c8ad400d801a00b2027c3f520b1003613e801900821384001800d034e0c545fb8c33016609f400c80d100de038a019c7130139003613e8019066a0c2c1a7800d182a1384001827d0032069c019804f04e20cd418581db03ae3e045a08569026a03442f1404f89c209f400c800d000630540d38033066a1b6c0ed81d706223e02020c209019e0ee4052808e807703440494033801a) (ReplayFast.packedGroup 6 0xde0ca8033000600fc46a8027027a02cc0d08003006600f401b908d00ce0224165803b012e280a01dc03b02ce06840018033007a00dc846808900ce0c94265869500320ce40208ca900a614f410985930f35010601e803302d100ee0018033007a00dc0338089059600ec00c84cb000225244a089370a7a02843cd403f806e019c01e80890066000c01f88a511a6018446b403f806e02240338325007a00cc001803f00b6128c0cb8a3e807f00dc033803d011200cc0018945007e252201bc067007a0004013813d0166006402080330986000c0ca8c6d014e00dc0868feb0b22077406582530946174c46b8ccb1405019e01e80330006009c52384a3032a031201ec027027a000400c800300660224033828f059627e4013813d008202cc24684291fd5000601980030b4e02240d08033000602e406a8001211a027401d8195018a0c94386879d05963e6401e8053012a32fa01ec089000600cc05c80d5032a031416584cb11ae28cc01e8a02818b000c01980890032009c46c8323240648f48b680c4813b000c01980b9000203540448019013a0c945dc8ec30cd2174c16591f9126e27fc9548a02813b000404480330006065404e4001800600cc05c80d5004e04f405984c30032065400080370672164406580c481ab127c2518a328197022401980030e1a1e747cc80cb11ae4ad450140c58112000c0138f728173009c09e8ac9004e04f40ca801900ce02240198003013a02e402d849f1449016e04482f9064a132c01980030032016c814826111a502e6013813d0032019c0198003127d027601388d91482252c08586731469025e89180528113000c0d08033141100f600c8ccd09cd00ce16681a10066031401e8097152900f601e80330606062c251869f099613a4029879b0b223e440ca802709c21b7c19d88ec807b00cc181818b018a009c09e801915422a54059809700a616442cc8961006f0c647da4033954a06a40198003174500ce0ca8089006e009c09e801909c21b8404b8aa50166010415181710466027450a91df091a14dc0f48643082a04347f5803d0065025e013813d08c2479c0748a7c80673c946e78b5b1c0e01fc012803303b102264768a910316009c27086e1027a000c50a91df1a3a485c2df851304f22a5400c8339099634ac273404d8b0613ba000c5d10002047a00cc019033600640d3804c80f3400c312401980f2231403c8019119e006406a802d011200ec05c809700f2206206ac0790032235403c818100f200b404492a51209022604b8089065e01e401380d509fe1ff43018810812f006403c88d5034201e40c0408980f2009c490407993b213340b38019005a0cb404484a3012e04cc184871f0fda2b840c98a27204e285c23080c31d8613a495a92990f8a03ec3cd879d047e01e20c9c133011213343f68ae109460c240cc802c8267221400c8089012e064c251871f005a06840da8a27141203a417e813308c2285a0dac1a1034f0b34547419383262114062887c8327128c0d081a7144a282422e8192834f03141668a88833304ec080872301861fdc2288bfe831706840cc40978112128c00c802d034e062c04b80b982761c74391879d0fee02e20d3c027034e222204bc027145d02260168089012e06d457b86ef254a2a3a0dac019145604ec38d8f910699025e0138af88113221400c802d034202245648097152102260da81a7099a00640168089037a06fc07482cd1452285c7e3846107c24a820dfcae71a12289a0dec019059a04b464785d7145102260d0802d037a06fc0749133011229ec8f68461254106fe0d08a8a837b06840969133191d06d60d38019005a06d40de8ac9012d06f60d08a8e836b133400c81b5059a28a400c8fc70ffe1d842ce41b583422a24899849f08ba33120d3c1a10032009c752819881d302cc0744199804e2a4a0c9c2fd0265009e0138192832f125c516411f863231b41019001023d03a681a83b92172119465784ed1bb63faa053cc6d021a196a013c2cd151e029c016819b0342009c18680b5001a33940748197148606643e6884883331c9c46785cf13f1065e0d08885004e029c01680b504060c34116859119ca1294180813b16ee2bda074c33701d217c4140402798ba009c0c9c0031455009e01681a1004e064c57b80c5032e2bc41f0888515d21c2457041978d2222120c9c1a10336009c57b84a315e21c842758c65259e20a20c6d19503b62aca074c203061a3f2c8da863e814f029c074804d13b200b40d080190f0a136451388cf0316129442240e98342221405380e90d221e1426c8ae8814f006451580a703422212053caf7014e03a40cd813b0e461fdc38e879d003202e6251872101722ba4274902707b5029e0cd80a703420632053c691014d063625186910319009e01d86d1004e2ba20c8c553058105e638e8cfe804f47ac01382910aee0b4a0bbc3f52449058e16c928e827f282c052c101020a218204cc5e90c51019e05a85c506363ed201dc4c9005a115c01d80990006058c0528177094613a43ce8f99027e02cc0d08067119604b495a8c8d031648244fa831f059e276406086a30bda095425f864880cf00b409f8457099205dc2518066827f04fc01d809908ae13240bb84a309d21e747cc8163000600b446a8c8d03160b3c4ec86a50bda164431386d1255e))))) (q (q (q (ReplayFast.packedGroup 6 0x33c27980a2819f0eb455a810d04be0f740d1811d084a03740dc836501ea087c08440cd875a2ad408e8425021a094c0f440c3831600ec1d6805300320aec8c780870af9028e01d818b075a2ad407f8c2d0d2e126c1628130811700ec1d6818b00320aec029918f0afa485c043c0432391017e1d68ab50186056c78f8f4f06f63d0a01dc0530076062c18d84f91faa038c11280ad0d5e164400b84f10d2e021c20881a3093603c42e090410cc616bc289843500860a5c1398967086206ea021c55f0aa6039a01dc03b0116017c02180d11686033c1018c2d0316014c18d80ad019a3e2c7da84f90b5e371c357403b808603440678053034a005409b8ba3008603440678015026e00ec0458053021630b40c58697014604540a284f901a5028e0218203063616bc21d403b8116017c02180d11686033c101810b185a014c0d1818b06361a5c08e803b17ea005489a80f109360ef42c28b9d01ee08a2045c4f100a5017e02180d1019e014c616918f0316118c23482b101ce0aec2be850d077a13c45a1818b00a60c6c34b84110411010e029804308c611a40cf818b00a6010c18d80a31686067434b80d9011613e4278805e8147062c07382bb00a6010c234918f0afa1434616831b0d2e003c1de80dd09f213c48da805f88221aba021c05303160c6c104810b0086028c06c805f03fa062c0518053185a0c6c34b80dd09f213c48da8fd50b5e0ef424d904107f6119c074c0e91569028e0c58053063605bc0518205044e1cfc27c86af051a043a021c05303160c6c17182e50086028c0458f8b09f213c435790411f5a198a021c10b03fa098c02980d900be069461682e501ce080402183448403062c15d805306361a5c26b86cb1faa16bc09083bd0d7e126c14991e480870804172804300a6068c08d8a508087014c0c580e7057630b434b86631a3a18dc1de8042841313e435741fd8026004406c40f789220ef407b82951a39074e03981fc803703ec5c9848f003618140e941d183a2006a0dcc1b90fb2098a100c18b06361abc0ffc4f900a5055671d8e1102aa34ea00cc019076a2ad20fcce211c4a386c6e98f851c4d07a607e80a504be04220f3c3dd156907960ab8e6a83bf226c66183dd10f1077602080d701fa0f7466141d99346283c1ff8a4483a7014c8c781d3025a2c320e9c053231e24620e8c14f02ae054c69e41c9947a0b3455041c589f61abc20a8470838727143538566837f36140ab8d48837b12441fc90bb002901e68a18078836b2e9c0da8da7042e37020dac21504323a2a073c3af01ce2ad20d4c351156906862c68776833716ac2f2862683330ab4753419789021222020c041032e38e41bd8e30832f0e140cb412f825e39ac72d837f1cc5065e1c88e2a832b184c7bd4149895e1e2c38e8fdd020611541f682d107821d52065c6d316a9023e02f914a801b0c4c34c8221019a0d0400682030292311c10f824f011e07745a180ca811b023417a416b84fe4362097c16b07220e1472c412b825604bc52b4193a07609420c5c4b700a504fe0d28052820b151489540a5827e029442040fd947a040408240e981d234646bb837b1b0500fe07e803f1c5a053c72d403f86fe0e4401f814f1cc5043e3578fd5021e3b1a0c4c5bf08f506062e1908a82f30a4c8b94171867a48ea073c0e7192214e46d6416b9cd639941bd8e5c825704bc09588f482d3018c90a40e79922039c1c9837b1af9039e6b883871e09000e00180e71381059e1778c66811f0814051808f0776428209ec2cd147904ee26b82e30406081c3628f6482734a1439486fb0e321c9c3c5812d09a20fb422a8cd7094e101c21681610ce20d441a98778820b28f4082888a826712dc0e9411f9df646ec77b410d821a358c6b3410d96660e5c1c58ecc82170674029410787ba2b1207ece6b029e38f207dc0fb1c2a05646a640fb82a6053c69f401b8036057c0ae8d3281d301a468c838707263c3206acd0302be2d5a065c31305ea48cc0e180ad017103162cb877a818735cc6c4837b1afd02e616c8e7480030e4c00040b38d2e49d4872912c814f1344096855a8003000429040a180022e1204ec00107c5025e0008ad4812b00041f540898002263a033c00107cd0186000888080b7000458b405380022bba026c33109a614743fe87270f8206243348210808713c424d40419c5a00fe71e837f1c6d00f63678e868077002c00480cd01b100de8358fac806710641d683f50a7500b629582b6804f007c28d80428033153c09c801905660e4c78e4019873e49a2003c4a92551000e89989ba8003000c5158007005a01040008451176a001c020911915c1001e57b802d003200040208e950d2211845748ab50982420403d83b1009a0b9a000c027099600cc0038037007a0b24000816a804f00dc013803b094a04ec38e879d09d20b34547819b1735001e01f8041099a006411984a50602030c274810701fa1e6c3ce800702f101060008884807f00dc01d84a506020404061403b8002009c164885a806f00dc26580330075001e7ca8ce7000e439a01dc03f033600dc01d916f003100fe166800110bd00f60cd803b8002206201bc0370602129400c80270276040438e80c30f3a13a42508d1b120d00de0138001113d00ce2528c6509d10006013813d000600cc000803708ae118451c80e91431) (ReplayFast.packedGroup 6 0x4f61cb8ab482770e6455a4139872a2ad209bc393156904d61c88ab480d701ac55a4133873a2ad2098c459156904be1c58ab482570e2455a4129870e2ad2091c3851569046e1c18ab482330e0455a411786fe2ad208ac37d1569043e1bd8ab4821b0e7c55a410987362ad2083c3910f49000600f8000811712f4045410580920412016c61b005904060c587e081ff062c92c40fb983e014a07bc13300a503be0c5927481af0c4c09a40d18d9e403a067d10b25460062066c4d30d71004600884e481730e3c55a4087a15e07da032d0ad07e2388a02fc45f1569015e7ea8b710d55010e10b8523046e09943a7874d0f7a17ec281404183d6126a01fc78d0cfa410490683b91f9900ee23681888067157c0328b748027153425b84f9168e13c4234857d0c361aac640840b2449003e00981188007000c029918f03160c6c34b81a501c200cc27c84f11faa0c9c35785af0076003c01f8795039100fe029803309f20c9c8c786970636062c00180e109e21abc7ea85af0076068c01f822700f62ad42388115216201bc0db81dd242e0dca01fc6970636062c029918f0006038401984f109f20c9c3578fd50b5e00ec00791b503461cf409d90411a2601ec0b382030bf21cf455a8471022a10c4219856100ae41ac01880b7008100ee8da83a903e601d4037822720d61cf408a841108e1003e01980030636062c02984f90d5e0c9c7ea85c10b5e13c407091b5033a1a5c01d81230086118c234864f082210548858ab520c20ef4007801302860b0401f4043807600cc001831b0316014c27c86af1faa1704070918f0086073c09d9111044e06dc331404380760c6c0c58053006613e43578fd5000603848c78ff70bf20bc490b403b8636062c029803309f21abc1938fd50b8213c400180e1236a068c34b803b044e02e439e816708224104331804300ee03c414b40438636062c029803309f21abc7ea85c109e2000c07091b50d2e0c9c01d82270e7a104482086631a26059c06f8471086210cc2b08057005e06f201dc03300060c6c0c5805309f21abc7ea85af064e13c40d1918f0d2e00ec0218567022a1cdc02f805906e606dc90b405f956a06dc0ee40438086000c06f8053007607b41298ab500660c6c0c584f9064e13c40d281a3231e442c23881c50f2a01040ef810103b1010e01d8ab50636062c029803309f20c9c7ea85c10b5e13c40ce91d30d7e0a4c0bc81c5028a00fe01f812f07ba04aa01dc07b000500ce6168053007613cc5d7800301be03840d281a3231e062c18d8697006601d4037807b037a2ad40b38fad045a089c0f981c303da010c0e48ba3048a17e406781f909260f7406b404380a613cc07091b50346062c18d86970062046c0788013025100de02981a5151d00ce01b8053007613cc5d7800301c206740d281a3231e062c34b807500f62ad4885804300662214083805f02062b8202fce371c760df47164043823a03c40b38fac806f014c01d84f300060384021805f010e00c40378036810f017c32c841c80bf000c070803b00a613cc02181a30636445c03a841d0d4e08b4037906a808746d40c5831b0d2e004c1fa81288077014c001818b09f6135403d8ab522164b22019cad7160602dc5508b1b123204e4586401b93b2175c57c400380a6062c18d803b175e06740218087083a2f3c20c8771032e1a9c00180dd0372006a001c04300a6062c01d8087083210740cb86a70cb21dc45e78003033a068c8c780e3239603340198063156a0434212805f0c2228f4080889a819b010c029803b010e069420e8659179e463c5d780d1090d006e029918f0ea6087c2fc801a8117193c5d04087819a022c0218053031600ec5d7918f027e030c06890e50cb2105c1f980871a2503465d181c9019e080c8fe81db0672064a067c1a71412097c4d140cd8116000c021818b0076006415d8053231e13542b389c507e2070c8d28b5f0dae19643278fbf00e60dac5a1922501860724308860b1ce6055c7b840c39a8a057c0a98e548007000c045803b014706fc0af90c68117022c0218c2d0316014c18d869709aa27141f881c30cb2059c041822c8117010c029819d03460c6c6e681450cc2196413891ac8007010c0c5803b00320aec029819d175e463c20e8bcf08321dc432c8197034a1a9c05280330ea6051455a91ab224e091408682a7084a000c02f86050279010e0c5803b00320aec02981a3231e010c2a8857d011648547f2806321e6472405180a5a10a05540a8815b1a91028e045803b0086062c00c82bb00a6463c2a8857d242a018c1ba81a321e6121c0718fe5027e072430881f5044a03ea045c03b0316006415d8053231e010c2a8857d027e06745d78c2d06361a5c26a836b09f6022c05180a5022a16bc5ce81171a3902965a191cb0282038c0dc821f20d60d147d6827a814700ec029818b09aa13ec00c82bb231e010c2a8857d06d6067461681a30636047405191cb023606e407140a380a613540c58697022a03bc1038ef2811700ec029818b09aa13ec00c82bb231e010c2a8857d06d630b40d18697011604545ac8277040e3bcc08e408b8076014c0c584d509f6067418d91cb038e038c0dc878d0d4e3fb2021c31b0316022c35786b300760eb455a80530826006415d918f0afa1534021819d185a068c061811d084a03f406b80a5019a)) (q (ReplayFast.packedGroup 6 0x14a0afcd1102be4b320bcc52b0edd05d6690805282cb00042be40ad8aee0e9a017c02f015a038a04cc571013100e60fa81fb007247d20aac19f02a905860c183470445046608c8004819303246e289728037006c578415b829206442be414d8266046c05c8d6a829300047df4119826602e46ba4105831203ba079c3230895031e25a83a909f603842458fd8812f025c05c81391dc9025e76781091da5023622a84ab02060fb42678165025a0cc474d92ad038206cc39387290cd61c743c587190df605d42038161085a052429280250232056c378864a80c315b40ad405b8002449a020c08d008101468878043808605e405c811b1e0d010e7a78f1f021e3d0a00ec01d00d900ae10d8972800b025c78b4001800214ac2bb857901e600140f890af00c204bc021802b206e0142015c0010af2001485781f10a56010c030812f01e615dc01581c50d760146028860509f2016a028c14d1b1500ae2978001046214b42bc8005215e07c40df81a90e661f5c09780f30a2a18bc142864d07fa1d5a002c0f30a5e0004118852b0a5a15dc2bc8507035e3c4c7b18ebb0056031c39685fb00a243641508d891bfa43d408281a500090146000852b035e14b47b1852f04623c4c01580c70e5a17ec75d85770af23cdc0288b2703be09bc0f341af835e15dc2bc850703b2436480b4105820a362c87a813d1ed2423c7a841f99d563c540828dea83b314bc00082310a5614b40fc873b200e076476741f9800215e40efcecf1d463b6c08a80510dd23f8c77190691ca60a8c776843f17a906be28a852d0a5600042978231042e06bc39887510e5a1f6c2fd85070af207d486c80f30aee077c11c82650c0a3ce45938ebc83bf3ee460386bb0d6a08cc0ef80531d563acc08a84f91d6d077e5938f3d1e760aa42a48674835f076496281ae81e714bc00082310a5614b42bb85790a0e077c0fa90d91ece3c6c75f8eef1e7e076410b80510e5a2ecc2fd80f31ed5079e1198c071ec1077e000857903e242bc0ef406180c23b3a0efc1df1e35076601585dd018e3bac10b8f62835308c410480c7037d069635d8fb882cf017c2ec8166825f06947878d6d025e3c020d2c1a5027a046479941a59af204546c2404380863c4a0a6c21f1e2903ce5938233180d025e6c6813d1ea501866b281191db5010e79b81191b110006295852d0aee15e4030800115ae025c02d80b9078a043c02181a90112016c12089c51605025e0ec80610aee15e40008ad70a5a025c079814d01c2080a0a6c0e1029903ce297852b219e03cc4c8414d80b605340d240978af201842bb805b03b2025c0f884f90421025e0ec80610aee15e40008ad700b614bc29581f501c213e40fc809683b301842bb857900022b5c02d852b0a5a076412089c51e56079c07084f903f9079e0708dc483b315e42bb90a8834b016c27c8d6f03b204c458189c5161903f676c84f91da1025e7838f2d023613e478f40439e8613e47a540018aee0184295852f0a5a15e4283809700b60f4c1df80dd01c203f405c8001021e06946b482111aae34c485780431abd069607080dd045a13e46978d551af6010c0ced0af1ab903f61e980e1257203f46b08d51042e264207ec05b07a60384965813301fa05360948133042213e478140fd80b60dbc1b989c502f60a7407e8e2f09f238d204bc52b0aee018402d83d30a5a15e428380e104520dbc1b991ab138a05ec0448e5f1c6605346b94089817204dc6d084f91b290186297852b045e025c1e992cb257202440ce806118ee1664044419d8a5614bc04b92b925960f4c1178579034a06740f38611045a038411a41e78d120f4a0cec85f105209842cc822d1df5025e117857903ce025c11d85990c2225cc0d190cf10f202440ce84b1061223e411f8a83190e499211fc57903ce069404b423b8af2079c04b822f0a5608ec4b981a3219e1a2443c423b83ce025c0d281e7012e2a0c1308ed501723bec27c8ef0845f04fc029857903ce14bc295852d158a2bdc54783d325724544117897c846b3b6409b8d68845f0984116c4f901c206e2114c229021e04a46b942299e0e04dc6bf42278c52023c073422580f643ea0a8c11b017235ac69b91ab02a2351a111c885120625f42bf8a8e84433c6c6c8813b1ebd087e08c81371e71068636781a0843b251c3ca8982843325cc656899484270bec92742118422043c0948d768423360c09b8f0c837f06fc79d8d8d02323c5a046c08d0935082e28785070b4a015a104c231236200ac6b641bf837e3c2c0948d74837f04dc0df420786961d9438e8ff31306158c582420583ce29fa101c2031e4a3d5c09b8d9a8407080c78d81331aed080e05c813d1b2108067ab8f25026e04d40878d9b1ede443c7a241fd9e5a07e61e48dba819b0c9406641b983723b4477181371acd07ae2bb8b7a83d31a2418741df9b22046479f41958c2206520eec6110001076602f81a91add073e3108018838f37ec09c8dea838b3c6479e81191b1d06fe6c0810f1b1903de17b80f683770bfc2f28ffe837306e409980b91ac106e66b2813d1d9d06d60019074834f151408282430f8d067e829809c82f705ec8794193935a1c9a01dc03b0cfa06220bccf37022a3c4a0b3c05f152903ce07980c9023606d2036c37900d902761bc809c812b0de404a415b86f20d6a0aac37906c5) (q (ReplayFast.packedGroup 6 0x14fc3f48183229a43648a1821f088202ec0b781a880b7009403c802500a204e40f24051a21e055c0288e5b022a398a028c031000a00040858191207245347df817e804b001401180b9023600940188051221e055c72c805501da005403e8b4f04f23c22028c1090172008c095805901c236e403f8b4f22863c9a012c1090172014408d80b902ae057470791ab1c55008e0028023004a016c02f80b90212046c7578ea90aa20904040819100ca057470e4065806240e40ab8e4c80bf001402d8eab0272045475c8eb30aa20904040819102ba387c018903902ae393a02dc05b1d5604f46ad405b817204cc6ac405182ba38c2012c025215e04aa024ce2d027238f2012c0050aa60592011c023201a008c0128135009242bc76040498046009409b910f0339010e2948215013d009601190af1d59008e0958129004607c47564023804604a4095810f03e23ad2011c129025607c475b40099bda37d40878df8800b00240708025000a008c02d820080130014004812902ce4a8a002c023001206cc021805101c2087c094822f0aa2188430f8b8b09de022485791ab08923a5c31a806b000901060ae8e2c804700240c8810b027e008c05c811b0092010c01281310082017c0cb8895153605f4489405f8262017c094806502ae3962032d14d04b22bfa024c023026602e4070812900ca018c0248c271a8d0196801800880930024070812904ea05ea011c02301c200240948551009206cc1238051043e032c11780cd0c4201940a384ef0c6a3a5a028c0e102524a8c0044049801204a42a8819104ea059c3fd927d21e60292011c025025e008c6de81151b6900960048043004a038c0b3824080470024021802501c607c401140258012037c0948167173d008e004805f01c600947558deb0092008c028407982ae396a024c237009217fc0f98231042a1c4439c8f130c363c52012c009004a01460f98230804b009400485ff042a09b429487310e6a1d44804826506be08341e5861b00a1002600c812b00b2033c03c9143001218a2067c12b0032016406f80e1048e08fc11183d3215e033c6e891430922122c1dc8591089207e40d98fe721663e720b3d10f04ea032c0b38203019a187c004827b0aa20014857808900d706e42ff827f04fa3ab46b78f2100d6069c28b8ded01ba36da13fc4231b0a3adc05187ab08863d5213ec1371aba365c0d382a11a5d022678f80891e9d059e13a80cb02ce3a1c066820082cf04fc0b3820084f7032c13a82c70a5a087c32e86372356112213ac191254642bc887900304ea07d2040c081047509e62a6816484eb046411d8295002109762868507176205c47f741f79b9a07420ecce61021e39b20c7c1650aa61534129874113a9053612283708193181c3098ed6801300240c780c88013097400481ff00320534353800903b207fc85790d9245e18b41f88ec903ed097600481ff04b9027e1e3809e84e73d347718df9213e3ada138cdb7026a372a0a6c00903fe16440a68203040a187412e823b0032037c85781f984a606440fc8ddf019b017c066425da21600620fcc83b13de258c4f0414d801207fc00c81a921b100260df81ff0aa214ac3108081029a443c951823b200646ac00481d10892064407840c983fe04aa02dc1ff025207fc09580df01c207fc02d818f019237140f682531bbe272a0c7c62103520592066c191021604fc4858a95111a2c1c0668b0482fb080c1028b15019a2c4a0a6c6211f7d04ae0958270825f09d4139404383660f4c1e886210916077a020cf0300be01041228ae080833c0478181091e0a3b3402d8f090c1601040a4817f1e5501060ec8f030252017c10f8f0102123c1464b8c990c42010c097811902fe08ec12e83f1215600c4076817d0f32063c020412f95960f240708db2825304bc0a6812f025235bc0878d7a825304bc09481371e05032611580c8825707e4084812a83f307e408d80b91e0907e678881151e6902ee78a8f131e2204ac85781f90bf602ea095c271025604e4780416f836605bc7d9427790321dec48f411987e20962002c0050232366409b8f2284eb09d408d80b91d9909d676d81151d9d09ce76e8ee3021e3b42138c2711e1e3c0c0918f1c84e309c479981171e9909c608781351e81031e118810f1d11014e063805284df2fb402940fd81fa014a135cfd700a509a68a8805283430684029403d807a014a044c08900a5097695f8052837706ec0294259a292014a0e1c1c300a500ce01980528027004c0294257a27e014a068c0d100a5065e0cb80528197032c02941818302014a026c04d00a509563f3805284a32e74029424f96be014a126cb6700a5092e7b2805284931a1c02942478c1a014a122c56700a5090e1ae805282ff05fc02941ad835a014a11fc42100a508ee4e2805284732ebc0294235a57a014a117c74500a508b63bb805284532c7c02942239fb2014a10fc4d500a5086e2348052842f119c02942098966014a102c6d300a5080e367805283fb135c02941fb8d96014a0f3c6d900a5077e27d805283b313dc02941c589ea014a0dfc4f300a506d625c8052836712d402941af840a2a320d4c1b50b4906960298fff0b060bfa0cad0bd0d7d047e08f81950c1e3d7a0d1d11b05a90076594905d0039067e2a181548243014c25a854d024213bc2fb41918346) (ReplayFast.packedGroup 6 0x353c09b801f1cae077473b815f042e00b46a78e7101ce009c056402d8746399c2ed8e79001e00b2059c6131cad02b67f28e508127086c04940a3843e085c117409980c6420a04bc0490255024e03d857b0031015e1df819e809b0eb4094403d8aa20592018c037008200c457c824913b20c841a3805715c2011c026803d045a19945744057832201341228ae9250a1c9c38e84d1025a00c457c824913b20c8444282cd1456026407d8af721d60f6407c809100ae2b144b8897d033602b45eb8a7280af00c457c83470342011a018c04d00622bdc02b8ae10f2a03aa02bc191110a00c457b810b12060d1c0268ff3011a0b34023871b15d228ac7ca809703c6439c34291c0806300c401cc191110900c61928347059a28ac0188ae10216240c01c8f95032618cc4be404d84062be40f38a8f064a081457b8191110a0b34515803115c201344be810b1206064c01c404d83ce081457b820315f22a3c0c8888500622b8419286331f2a00e4020c10b120500e631c804d15d100c654782cd14560bf47ee871b0e3a011c7c887650d1e40fc4be825b13b2042c0498902805711c40024025805636ec0878dc280273d9c7a5810f1e59003e0c580030fc6003c30f8fd505ba00940098038804b00c400187e3001e187c2a68097004a00e62bd80048063000c3f1818b001e187c7ea82d705b209a42a68097008208a403280cb048a015c31a8039228a00c201cc0e903e20af45d140358c2a2b5a007c54d02ca01ec2a68165006a085c11c821f0322062c34b800f075a17cc1b5858916423b7c91283f108821db40e8400f807215340b28035042e042c11c800303ea003c3a180e2801f085c0c8800f03a2438c946909721ee050201cc18b0a9a059401a8217021608e410f819100061f8c34b80ef01fe0c5c32c858903ea3b7c3a180e3251a061c8b4814103a100d62a6816500061f8c0c5803501de03fc18b826b0cb2162403d803903fe06440df8967052e061c1d6808f01c500e613581ff01de0a54135818b021607441d681bf016605b429d40358a9a059400187e30046042c01a81f30a5e07bc0e5803903ed00d600187e30a9a028c0b2400f806a003c05f40a38316008c085823904521a5c0e48ba300f607d40ed85f503c206b43ef858903220334067816303a2030c05182510c22103c1ea849a819f37340a1923102ed03360c5811d1a3a0744128814305ba03d491240c78af603c410b80cd018e080c03d82250512033a078c2030c5217a4066813f177a00f45d140cd819a01ec078807b0af6092485380e681e3080c0fe81eb037503b6946914a819f089c07140cd818e03342db85ab019e0a4c2bd83aa81a3052c6688912819f031c068861b00f60062066c20303fa077c11c8247018e093485a905b019a0344116824b092a186c83b82e105ae2ef42998127053d033610181fd03be06d41238239027e0934124866902160334067881910ce0c8c0e08895059600f442b40cf951e09240d58af7019e23e44628b6b1169033e0538ae9007a3ef2066c88d152a2c144c18acb16d62782063c57b040618aa05dcac712c102e61668848814b0c8c089409f85f60bf444e409781ee09aa044cf3f1e8e04d47864081826e04d46ce407f9aee0434794407d9cda04d4738407983b2399a00ac3b70772144c1b6801480d7086c11a4065843e085c0ef404983fe01240ff8065021e04d47a3404984aa01247af406584aa017e78681231e51016e44d826110510146777819900a23b8202cc1351aed01460878df101fa36ec758807f16c100ae1e4802a8093045c79f4041831608145a34031804607fc2a881650c4e382407191411d22034a012c471004701ec0128023027e07240ff80311ad218446c840318436064408e81ff0062184405e40318436064408e81ff02b238a2012c21b004a064408e402583fe01ec6d081591c8d008e0ff917a8037184c083400987e203c2002c0230036001401280df221e0022012c023000a00946f68df9026e34ba012c01b232e04a2011c01b004600c42a8804105420092020c01b221e00c601180050252037c6f981151bd5008e00d8005017204cc0118129232e34b2011c11b0172006c00280df221e37a200dc0050032006c01180b90212037c6f740238036006400280df038d006e00c8005169a006400280df1c0604d46f64005800a010409580590062006c011804904e201fc5a791431eda04d4790404981c20012020c005221e001400d8023025e0104781854b217e2aaa020c12f000a07cc018801b021e031c0218b448063010400d8ee31e1e001401181f3046201240188f328093010488780048083008c00d8f0f000a04ac86c81cd018209cc2fd87b31dc63d3429f851b0aae3d4430485648063172c3b54005818200c40028019025215440718041010205ec801404180324a8c094403183a200648d581288037030400d801901c6009405c813302a2001400c81290062055c6a34025800a006409480e3004a028c018c55124fa020486b4025803204a48d580a48037009400d8041022a009400d803102ba443c71b4031803600940ae8048803700940028023018200c4028812b012e016402d871701da005403e805f02723d742a487e90306453486c816b2286087c12e801b1eb5017e018812b00b203b400a807d004603040028c9d1e22)))) (q (q (ReplayFast.packedGroup 6 0x5140a5801a8017002c0088003002a042c485803d1305005600980010436022c0c482670012038435386bc8023002c0088015084600042ff8013002e4a1401e82cd0e4e1c7400c89950b62290c03d81b70ca6074a00fc04b14ed0066000821b0366064420e8c4d01f2024405a925b02e620a200bc0010436004c0d9801f189a038400c852b002d007e00080130a6201ec00bc0010436004c2c8810b02ea099c00c837501c6024405a88b71f8a25a40d188c6802b000410d819102162ed440c800104362ed4009859103224a1401e872710523e6405a86a10c861af2008c00b00261644085890b250a1c9c7cc8b0517be0152005c011002a002c00f8b0503fe06fc00085ff027e013c01086530dba1a6400b807100ee037c07080a90ab1005e00980010b22005c1338b8317762c4a010c1b3189a08ec07080b5015601344c580630085004600f81ff0016004c0d980010d4e00440458c4d020a0384133401180060044010876319da260a010c011003e07ec7c88ae509a60b2c59e8a6722aa274a00fc00b002a00040d98065003e1e5457f401f836600040328009160201ac0138175052a3f940fa401180160054085890b0002086c00985910322042c0088915023203e413b40118002042c24188fe801717fc009813f0322042c00080230436007c0df803f002200840e1823b07e214c42d184491fde1984041800b00ee038c2ac80d9031a1b7201fc01f0002086c00982431fce107407083f30d4e443400c40218002086c0c88011003a485200fc001043606cc0c8800900ca009c0089214802b005400f802100470b3451840218322000410d8bb500420b3442340218002086c19180130b22064410f80a3023208ec1f886430b461a8422487eb024a19840418f95030a01dc5b7401f8322042c000890b04362ed41668806802b1a7c2ff80130b22005c0d9813f0322042c000801f1216086c5da804f102a087c051823b00420fc436e85310ca61a64592801502de02c200fc001003e086c5da80010436004c2c88017032201ec00c8175112a05e41b5821f17760ee411e401f80aa0c8c00080130b2231dc3bd8bdf01221fac0a78f95030a03040884013800200fc10b821b008a2bfc000803f0436042c022890b0062085c0118013003e0094942803d00ae064c4c14057808a000401f81ff004609ac10d80e513090116018803f0002085c10d81ff004609ac009801f004a0bec0858fdd0e361c8c7ca87f7008e4a148c080450f12247a023cb1305f63f7439187f705961e24537868f1311009617d810b12322c0c7ee871b1f2a4a14586401f807e07fc000802304d6004c018918107a602440234013827e06444338031007e0644000889b03fe00241df811f074646041e9802500b6037476c8d691dc2379c00f801280ab06444464053859a28f417d813f1636171c5818c191fe606c44f5405196321a3c34181d703a9012e4f7805d148501263478160808b042c45a403f80020f4c070804d009200fc0224047827e2a944b0820f154100fe0d984ef00020f4c070801900e602bc12b8499219200fc09f8046809300041e980e100322e2c0d984ef032209bc7f380730ca618d40418011049e4852022d21502d205ec0e8403d89a200f2021c261018500f609680f2804b009400e804c805b064c9424025804a07fc0048d90804b054c034804d004a07fc00d40258002086c10b810b032207fc6e690390179007603d8000800b3e5457391cf1d3627b2000c005003a00140ff8001005a4a8c012402d8442020403f4001800a07fc012843d000100ae00e80e2804b00140ff800901d100760ff80088027007404e84fd00c10026050807b000200240158013021e02240f98e8d01be0384012401380560004004805f00020024015801301be3c3476c8df1009600b403387830bf600c40b281490aa63cc48348eb0805b17fc30582791e5d004e0008009077e004c786402b9e3600040048f3f1dde045c7af81f3046203846e4802b1e7e045c7af82150ed607c475f4013800207cc00480df006203840f881650352004a004c055087a0022015c0df1c01000601680df005a00048a2802b221e18a2015c02d000200148a2813f058600f401581ed04a61d0416080431ebe3bdc7be860b0b8d010e016800500020b0c1608043189e26ca021c1350192171a015c001007a021a004c14d00550006016801b0012025c08580df000200c40ad814b031d00967868f3f1dc237dc0218dc2801300c4004401380260f4c11580251c023afc1188eef16923c6a012c10f004a3a12004c13f005a037c07080050092071410f819108a2052413c807500de07c4160844f04a61d042488009037a0f4404281af017627ac1308050805b00b4022813b021a3c6a022c0591b2100b60168d911b3a01142a88210808b00b46ce803102c900b60a9801b9cda006c730401d8096055200dc01b005a0efc03c80531a9e007c2bd815f0746399c0228057003a01b473c8e4b0e0a07bc2fd8e51164e08cc0904079803604dc03c910f1a9d015e02280570059009e10d81971fcd006e00d807d004d006e7388da50036395a03ec0b31ce1009e070807d1ce2353c013801f077e41142b68094805b009c01680a180f60012016c027005a01f48878078805b395c1d283a91cce39c405086131bb2041c06d8da4804f) (ReplayFast.packedGroup 5 0x4fc36e800300820b341658ae9002e3082007c0050216000400480110026057c00d821b001e0342009c10b00020514009821b001d004e004810b1c8602640264011859a0014020800315d200f494287270e3a3fcc10e400f80820c8c16680430ac60034053804719c10036518868f1305002e00682a3000a002c34c8041000e0b34007803d250a1c9c7ca8f990ec60864109825f003e26b46568a20801f01040c88ce100922c4a006c0050016010409f82cb174600647d4802d14dd002e0fe8007021600040c58003047207ec10d820b00160514006826b0202160c0ca400d8012064408e80d2801707ec0048239000607f400381911ffe003c073808f01da00aa002c00715ae002c02082cd147a001438d871d1f2a1d949428213161a04fc00082171636171c11c8050800b010400086b5000a087c10b800d0e3627341f88052801b001c56b800b8c8a03e41668a3d059629d45288034800b1ad40038ad7027e000401282090436002c4c880030dba002402681df0066001438d864501f2390a002c6b500823e547c8856b0009002e0038ad7008204fc4b883570e3627ac8aa85c6800f00dc00a8013000e16e400685910322004402a800b004233a43f5904311290046000800700f6004200ac0010126001e00680070322226a006c007001a007400985b9002a042c0298918803b004c2dc85bf027e07f40fd81a50b8d003600380130b220644000801d018e003458c80b70ef5003600e800d03fe0004063800700750076009859102160004013801d007e240c2bd802904360ed2014c0430ef62f7c081814f0fd600a4583404396264a1439382f3160900fe0138007004a001c000821b00772ed458c4027803a0004051813f0dba004600080a3042e073c009400d83660004032800703fa031c117821b0049002e0c8889c800f0034008800b0026164408580a5000e02d401c8d2300450036165801100160ff42ff80130b22064434c81fd00420c8c00380b50b62060401180b910ae421c006817122221972011c0210646001c0c8809f05960b340818ff30ef61c7400f8765078500860c8810b04ee040c40c40078322027c0108829000e2272010c3fd0206081c3bd826113290066165813f0322042c53b83e9017615fc42b40118002004c2df8011059600640fe823903f6069410b8a6e80330b2c166800b0022000c0c8925b0026042c57480a5002e0d2c3b187650e3a3f7405c8819113e215c694803a802f042c130825f116a265c4a38955183224c2008c0130b7e002c0c880030d3e004400b803d105202344cb40178322042c45a80a51032109c70940118846042c0fe81fb034a)) (q (ReplayFast.packedGroup 2 0x2bda006c007059a00040058217000a08e40068adb14863ea404d8683067a432c06b8994801b001c166800b000a01040c8800f02c200343478a20801b003c02083230ac6000410b82390d320b342cb80c5004603e408c800c801f010419180070ac60b2c1668a5914022b1c2cb81e88017003c005800505f6) (q (ReplayFast.packedGroup 1 0x34000800b042e001409f81910216001c00180110dba002412280651c86057c06a848520720474017800f1f4a098a003c00712fa026c56240118006) (ReplayFast.packedGroup 0 0x188039006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32897 : (runProg 6 (evenMask 217) (s32897,get4 s32897 0) p32897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h39 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u84 := (R (R (R (R (R Z5394 u20 20) u39 39) u60 60) u103 103) u124 124)
  have good : Claims4 f s32897 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R (R Z5595 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2150,(R Z6262 u104 104),Z2150,Z2150⟩,⟨Z2841,(R (R Z7151 u64 64) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z5167 u39 39) u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,Z5719,Z1316,Z1316⟩,⟨(R u109 Z2314 109),(R Z6472 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,(R Z7505 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5288 u39 39) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),Z5841,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z6648,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3337,(R (R Z7733 u98 98) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z722,(R (R Z5487 u39 39) u103 103),Z722,Z722⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R u49 Z2682 49),Z6853,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3651,Z7846,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5089,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1120,(R (R Z5622 u60 60) u124 124),Z1120,Z1120⟩,⟨(R Z2188 u98 98),(R Z6362 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2877,(R (R Z7230 u88 88) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u72 Z275 72),Z5192,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1359 u92 92),(R (R Z5747 u60 60) u124 124),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6544 u98 98),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3180 u64 64),Z7559,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z510,(R (R Z5311 u60 60) u124 124),Z510,Z510⟩,⟨(R u29 Z1555 29),Z5954,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z6688 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3456,(R Z7750 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5517,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1838,(R Z6122 u88 88),Z1838,Z1838⟩,⟨Z2754,(R Z6877 u64 64),Z2754,Z2754⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5116,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1165,Z5649,Z1165,Z1165⟩,⟨Z2230,(R Z6400 u64 64),Z2230,Z2230⟩,⟨Z2942,Z7274,Z2942,Z2942⟩⟩,⟨⟨Z300,Z5229,Z300,Z300⟩,⟨(R Z1410 u92 92),(R (R Z5786 u60 60) u124 124),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2363 109),Z6576,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3259,Z7612,Z3259,Z3259⟩⟩,⟨⟨(R Z559 u76 76),Z5437,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1594 93),Z6002,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2586 49),Z6760,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z925 84),Z5541,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1931,(R Z6168 u64 64),Z1931,Z1931⟩,⟨Z2778,Z7004,Z2778,Z2778⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5141,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1216,(R (R Z5685 u39 39) u103 103),Z1216,Z1216⟩,⟨(R u12 Z2260 12),Z6436,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2995 u124 124),(R (R Z7361 u64 64) u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5255 u60 60) u124 124),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6608 u104 104),Z2435,Z2435⟩,⟨(R Z3315 u124 124),(R (R Z7659 u64 64) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5461 u60 60) u124 124),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨Z2626,(R (R Z6819 u88 88) u98 98),Z2626,Z2626⟩,⟨Z3613,(R Z7808 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z5569 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2047,Z6212,Z2047,Z2047⟩,⟨(R Z2811 u39 39),(R Z7106 u64 64),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5061,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2159,Z6272,Z2159,Z2159⟩,⟨Z2847,Z7165,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z5171 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z5725 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R Z6480 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),Z7532,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z478,Z5294,Z478,Z478⟩,⟨(R u29 Z1510 29),Z5852,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2507 113),Z6656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R Z7737 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5496 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1826,Z6090,Z1826,Z1826⟩,⟨(R u113 Z2719 113),(R Z6858 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5099 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),(R (R Z5628 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2199,(R Z6372 u104 104),Z2199,Z2199⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7237 u64 64) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z283,Z5211,Z283,Z283⟩,⟨(R u28 Z1369 28),(R (R Z5753 u39 39) u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u45 Z2335 45),(R Z6552 u98 98),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3198,(R Z7588 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u12 Z517 12),Z5422,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1565 29),Z5966,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R Z6708 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,(R (R Z7758 u64 64) u98 98),Z3463,Z3463⟩⟩,⟨⟨Z883,Z5521,Z883,Z883⟩,⟨Z1864,Z6134,Z1864,Z1864⟩,⟨Z2763,(R Z6951 u104 104),Z2763,Z2763⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5124 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,Z5654,Z1187,Z1187⟩,⟨Z2238,(R Z6412 u98 98),Z2238,Z2238⟩,⟨Z2965,(R Z7312 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z5234,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5798,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2383 45),Z6584,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3292,Z7625,Z3292,Z3292⟩⟩,⟨⟨(R Z563 u76 76),Z5441,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u28 Z1611 28),Z6012,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u49 Z2590 49),(R Z6771 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3531,Z7789,Z3531,Z3531⟩⟩,⟨⟨Z929,(R (R Z5548 u60 60) u124 124),Z929,Z929⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨Z2782,(R (R Z7015 u64 64) u104 104),Z2782,Z2782⟩,Z3826⟩⟩,⟨⟨⟨Z141,Z5146,Z141,Z141⟩,⟨(R (R Z1226 u8 8) u20 20),Z5691,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2279,Z6444,Z2279,Z2279⟩,⟨Z2999,(R Z7370 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z415 1),Z5262,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6616 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3319,(R (R Z7663 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5470 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1799,Z6050,Z1799,Z1799⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6828 u64 64) u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3618,(R Z7813 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z980,Z5575,Z980,Z980⟩,⟨(R (R Z2055 u8 8) u39 39),Z6224,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2818,(R Z7128 u98 98),Z2818,Z2818⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5065 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5606,Z1095,Z1095⟩,⟨Z2174,Z6280,Z2174,Z2174⟩,⟨Z2856,(R Z7180 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z247,Z5177,Z247,Z247⟩,⟨Z1350,(R (R Z5730 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u109 Z2322 109),(R Z6488 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,(R Z7540 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z502,Z5299,Z502,Z502⟩,⟨(R u93 Z1530 93),Z5859,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),Z6666,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R (R Z7742 u98 98) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5503 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1830,Z6102,Z1830,Z1830⟩,⟨Z2734,(R (R Z6862 u64 64) u104 104),Z2734,Z2734⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5103,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2217,Z6380,Z2217,Z2217⟩,⟨(R u49 Z2901 49),(R Z7251 u98 98),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u72 Z287 72),Z5216,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1401,(R (R Z5762 u39 39) u103 103),Z1401,Z1401⟩,⟨(R u45 Z2339 45),(R Z6560 u98 98),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3208,(R (R Z7596 u64 64) u98 98),Z3208,Z3208⟩⟩,⟨⟨Z531,(R (R Z5428 u60 60) u124 124),Z531,Z531⟩,⟨(R u29 Z1569 29),(R Z5982 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R Z6747 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,(R (R Z7768 u64 64) u98 98),Z3491,Z3491⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5528,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1868 u98 98),Z6142,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2770,(R Z6975 u88 88),Z2770,Z2770⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5130 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1196 u88 88),(R (R Z5664 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2242,(R Z6420 u104 104),Z2242,Z2242⟩,⟨Z2979,(R Z7331 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z332 72),Z5241,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1472 29),(R (R Z5804 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2395 45),Z6592,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3299,(R (R Z7645 u88 88) u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u12 Z569 12),Z5448,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1723,Z6020,Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R Z6796 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3547,(R Z7799 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5557,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6194 u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2786,Z7029,Z2786,Z2786⟩,Z3842⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5155,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1281 93),Z5696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z6456 u88 88) u98 98),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3016,(R Z7387 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5269 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),(R Z6624 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3326,(R Z7668 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z671,Z5477,Z671,Z671⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6064 u98 98),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u84 Z2661 84),(R Z6842 u98 98),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3633,Z7823,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5585 u60 60) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z2110 109),Z6242,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,(R (R Z7136 u64 64) u98 98),Z2831,Z2831⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5070 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,(R (R Z5614 u60 60) u124 124),Z1111,Z1111⟩,⟨(R Z2184 u98 98),(R Z6292 u64 64),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2866 u64 64),(R Z7207 u104 104),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z266,Z5182,Z266,Z266⟩,⟨(R Z1355 u92 92),Z5739,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2326 109),(R Z6536 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7544 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5307 u60 60) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),Z6676,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R (R Z7746 u98 98) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z807 80),Z5508,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1834,Z6114,Z1834,Z1834⟩,⟨Z2749,Z6866,Z2749,Z2749⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5111,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1155,(R (R Z5640 u60 60) u124 124),Z1155,Z1155⟩,⟨Z2221,Z6388,Z2221,Z2221⟩,⟨(R u113 Z2928 113),Z7259,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z291,Z5221,Z291,Z291⟩,⟨Z1406,(R (R Z5771 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2359 109),(R (R Z6568 u64 64) u98 98),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3235 u64 64),(R Z7606 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z555,Z5432,Z555,Z555⟩,⟨(R u93 Z1590 93),Z5994,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6755,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3498,(R Z7772 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z921 84),Z5533,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z1906 109),Z6154,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,(R Z6995 u98 98),Z2774,Z2774⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1200,(R (R Z5677 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u12 Z2251 12),Z6428,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2991,(R Z7353 u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z352 u103 103),Z5246,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),Z5812,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2420 109),(R Z6600 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3310,(R (R (R Z7651 u64 64) u88 88) u98 98),Z3310,Z3310⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5453,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1734 u33 33),(R Z6028 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2614 113),(R Z6808 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3591,(R Z7803 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z962 u17 17),(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6202 u104 104),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2802,(R Z7067 u64 64),Z2802,Z2802⟩,Z3848⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5162 u60 60) u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u93 Z1293 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),(R (R Z6464 u88 88) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3037,(R Z7394 u64 64),Z3037,Z3037⟩⟩,⟨⟨Z459,(R (R Z5282 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),Z6636,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3332,(R Z7680 u88 88),Z3332,Z3332⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z5482 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1818,(R Z6072 u104 104),Z1818,Z1818⟩,⟨(R u84 Z2670 84),(R Z6848 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3642,Z7835,Z3642,Z3642⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5590 u39 39) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R u109 Z2122 109),(R Z6254 u98 98),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2837 u103 103),(R Z7145 u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5058,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1070 93),Z5596,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2151,(R Z6264 u104 104),Z2151,Z2151⟩,⟨Z2843,Z7152,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5168 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1321 28),(R (R Z5722 u60 60) u124 124),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 Z2315 109),(R Z6474 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3044,(R (R Z7523 u98 98) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1507 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R Z6650 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,(R Z7734 u98 98),Z3339,Z3339⟩⟩,⟨⟨Z724,(R (R Z5491 u60 60) u124 124),Z724,Z724⟩,⟨Z1823,Z6084,Z1823,Z1823⟩,⟨(R u113 Z2708 113),(R Z6855 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3689,(R Z7848 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5090,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z5623,Z1131,Z1131⟩,⟨Z2189,(R Z6364 u98 98),Z2189,Z2189⟩,⟨(R Z2887 u104 104),(R Z7231 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u72 Z276 72),Z5208,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1360,Z5748,Z1360,Z1360⟩,⟨(R u45 Z2332 45),(R Z6546 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3181 u64 64),(R (R Z7570 u88 88) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z511 u76 76),Z5312,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1556 29),Z5956,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),Z6694,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3458,(R Z7751 u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5518 u60 60) u124 124),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1852,(R Z6124 u88 88),Z1852,Z1852⟩,⟨Z2755,Z6925,Z2755,Z2755⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5118,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1167,(R (R Z5650 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2235,(R Z6402 u88 88),Z2235,Z2235⟩,⟨Z2946,(R Z7277 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z314,Z5231,Z314,Z314⟩,⟨(R Z1411 u92 92),(R (R Z5787 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2364 109),Z6578,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3260,Z7614,Z3260,Z3260⟩⟩,⟨⟨(R Z560 u76 76),Z5438,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1595 93),Z6006,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2587 49),(R Z6763 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3506,Z7777,Z3506,Z3506⟩⟩,⟨⟨Z926,Z5542,Z926,Z926⟩,⟨Z1934,Z6170,Z1934,Z1934⟩,⟨Z2779,(R Z7008 u64 64),Z2779,Z2779⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z5686 u39 39) u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2269,Z6438,Z2269,Z2269⟩,⟨(R Z2996 u124 124),(R Z7362 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z5256,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1490 93),(R (R Z5821 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2440,(R Z6610 u104 104),Z2440,Z2440⟩,⟨(R Z3316 u124 124),(R (R Z7660 u88 88) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z618,Z5464,Z618,Z618⟩,⟨(R (R Z1788 u33 33) u39 39),Z6040,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2628,(R Z6820 u88 88),Z2628,Z2628⟩,⟨Z3614,(R Z7809 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u84 Z971 84),Z5571,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6214,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2812 u39 39),(R (R Z7110 u88 88) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5062,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z5601,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2165,Z6274,Z2165,Z2165⟩,⟨Z2850,(R Z7169 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z233 65),Z5174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R (R Z5726 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2319 109),(R Z6482 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),Z7534,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z491,(R (R Z5295 u60 60) u124 124),Z491,Z491⟩,⟨(R u93 Z1527 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R Z7738 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R Z748 u16 16),Z5497,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1827,Z6094,Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R Z6859 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7248 u98 98),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z284 72),Z5212,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 Z1370 28),Z5754,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u45 Z2336 45),(R Z6554 u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3205,(R (R Z7589 u98 98) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5423 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1566 29),Z5974,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2549 113),(R Z6712 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R Z7761 u98 98),Z3465,Z3465⟩⟩,⟨⟨Z901,Z5522,Z901,Z901⟩,⟨(R (R Z1865 u98 98) u104 104),Z6136,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5125,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R (R Z5655 u39 39) u103 103),Z1190,Z1190⟩,⟨Z2239,Z6414,Z2239,Z2239⟩,⟨(R Z2968 u60 60),(R Z7319 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z5236,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R (R Z5799 u60 60) u124 124),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2385 45),Z6586,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3293,(R Z7629 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z564,Z5442,Z564,Z564⟩,⟨(R (R Z1630 u16 16) u64 64),Z6014,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2591 49),Z6772,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3540,(R Z7790 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5551 u39 39) u103 103),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨Z2783,Z7016,Z2783,Z2783⟩,Z3827⟩⟩,⟨⟨⟨(R u12 Z150 12),Z5148,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1254,Z5692,Z1254,Z1254⟩,⟨(R Z2289 u124 124),(R Z6446 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3011,(R Z7371 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u1 Z420 1),Z5264,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1494 93),(R (R Z5826 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6618 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3320,(R (R Z7664 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5471,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1800,(R Z6054 u88 88),Z1800,Z1800⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6839 u98 98),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3619,(R (R Z7814 u64 64) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z5581 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z2056 u8 8),(R Z6232 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2820,(R (R Z7129 u98 98) u104 104),Z2820,Z2820⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5066,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1099,Z5607,Z1099,Z1099⟩,⟨Z2175,Z6284,Z2175,Z2175⟩,⟨Z2859,Z7181,Z2859,Z2859⟩⟩,⟨⟨Z255,Z5179,Z255,Z255⟩,⟨Z1352,(R (R Z5731 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u109 Z2323 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7541 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z503,(R (R Z5300 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1531 93),(R (R Z5860 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6668,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3375,(R (R Z7743 u98 98) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z776,Z5505,Z776,Z776⟩,⟨Z1831,Z6104,Z1831,Z1831⟩,⟨Z2742,Z6863,Z2742,Z2742⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5106,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5636,Z1148,Z1148⟩,⟨Z2218,Z6382,Z2218,Z2218⟩,⟨(R u49 Z2908 49),(R Z7252 u98 98),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u72 Z288 72),Z5218,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1402,(R (R Z5764 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2356 109),(R Z6562 u98 98),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,(R Z7597 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z550,Z5429,Z550,Z550⟩,⟨(R u93 Z1580 93),(R Z5984 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2555 113),Z6748,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7769 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5529 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1869 u104 104),Z6146,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2771,(R Z6992 u98 98),Z2771,Z2771⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5131,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1197 u88 88),(R (R Z5669 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2243,Z6422,Z2243,Z2243⟩,⟨Z2982,(R (R Z7335 u88 88) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u72 Z334 72),Z5243,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1474 29),Z5806,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2398 45),Z6594,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3304,(R (R Z7646 u88 88) u98 98),Z3304,Z3304⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5450,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1730,Z6022,Z1730,Z1730⟩,⟨(R u113 Z2605 113),(R Z6798 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3555,(R Z7800 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5559 u39 39) u103 103),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z6196 u98 98),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2787,(R Z7041 u88 88),Z2787,Z2787⟩,Z3843⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5157 u39 39) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1286 93),Z5697,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6458 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3018,Z7388,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5274 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1498 93),(R (R Z5833 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),(R (R Z6626 u64 64) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3327,(R Z7669 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5478 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6066,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u84 Z2664 84),(R Z6843 u98 98),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3635,Z7825,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z1031 84),Z5586,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z2115 109),Z6244,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2834 u103 103),(R Z7137 u104 104),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5071,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,Z5618,Z1114,Z1114⟩,⟨Z2185,Z6350,Z2185,Z2185⟩,⟨Z2867,(R Z7215 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z267,(R (R Z5187 u60 60) u124 124),Z267,Z267⟩,⟨(R Z1356 u92 92),(R (R Z5740 u60 60) u124 124),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2328 109),(R (R Z6538 u98 98) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7545 u64 64) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z507 u76 76),Z5308,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),Z6680,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,(R (R (R Z7747 u64 64) u98 98) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5512,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1835,Z6116,Z1835,Z1835⟩,⟨Z2750,(R Z6868 u64 64),Z2750,Z2750⟩,Z3758⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5112 u60 60) u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1158,Z5642,Z1158,Z1158⟩,⟨Z2223,Z6392,Z2223,Z2223⟩,⟨(R u113 Z2933 113),(R Z7265 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z292,Z5226,Z292,Z292⟩,⟨(R Z1407 u92 92),Z5773,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2360 109),(R Z6570 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3242,(R Z7607 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z556,Z5433,Z556,Z556⟩,⟨(R u93 Z1591 93),Z5996,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2577 49),(R Z6756 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3500,(R Z7773 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5534 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1917 109),Z6156,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2775,(R (R Z7000 u64 64) u98 98),Z2775,Z2775⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5137,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R (R Z5680 u39 39) u103 103),Z1203,Z1203⟩,⟨Z2253,Z6430,Z2253,Z2253⟩,⟨Z2992,(R (R Z7354 u98 98) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u72 Z380 72),Z5247,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1486 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2421 109),(R Z6602 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3311 u124 124),(R (R Z7652 u88 88) u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5456 u39 39) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1735 u33 33),Z6032,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2615 113),(R Z6810 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3594,(R Z7804 u104 104),Z3594,Z3594⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z5564 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2041,(R Z6204 u104 104),Z2041,Z2041⟩,⟨Z2805,(R Z7087 u104 104),Z2805,Z2805⟩,Z3850⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),Z5163,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1304 u81 81),(R (R Z5709 u39 39) u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u45 Z2302 45),(R Z6466 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3038,(R Z7493 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z460 12),Z5283,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1503 29),(R (R Z5837 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),Z6638,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3333,(R (R Z7681 u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5484 u39 39) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨(R u84 Z2673 84),Z6849,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3644,(R Z7836 u64 64),Z3644,Z3644⟩⟩,⟨⟨(R (R (R u84 Z1040 84) u88 88) u92 92),Z5591,(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨(R Z2133 u97 97),(R Z6256 u98 98),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2838 u103 103),(R Z7146 u104 104),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5059,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1076 93),Z5597,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2156,Z6268,Z2156,Z2156⟩,⟨Z2844,Z7154,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1322 28),Z5723,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2316 109),(R Z6476 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3045,(R (R Z7530 u64 64) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5290 u39 39) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1508 29),(R (R Z5850 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6652 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3351,(R Z7735 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R Z745 u16 16),Z5492,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1824,Z6086,Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R Z6856 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5093,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,(R (R Z5625 u39 39) u103 103),Z1140,Z1140⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7232 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u72 Z277 72),Z5209,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1363 28),(R (R Z5750 u60 60) u124 124),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u45 Z2333 45),(R Z6548 u98 98),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3182 u64 64),(R Z7571 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z512,Z5418,Z512,Z512⟩,⟨(R u29 Z1557 29),Z5958,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R Z6700 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,(R (R Z7753 u64 64) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5519,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1853,(R Z6130 u98 98),Z1853,Z1853⟩,⟨Z2757,(R Z6931 u64 64),Z2757,Z2757⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5119 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1172,(R (R Z5651 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2236,(R Z6404 u88 88),Z2236,Z2236⟩,⟨Z2953,Z7285,Z2953,Z2953⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5232 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1412,(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),Z1412,Z1412⟩,⟨(R u109 Z2365 109),Z6580,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3261,Z7615,Z3261,Z3261⟩⟩,⟨⟨(R Z561 u76 76),Z5439,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1604,Z6008,Z1604,Z1604⟩,⟨(R u49 Z2588 49),(R Z6767 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3527,(R Z7781 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z927,(R (R Z5543 u39 39) u103 103),Z927,Z927⟩,⟨Z1936,Z6172,Z1936,Z1936⟩,⟨Z2780,(R Z7009 u104 104),Z2780,Z2780⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5689,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2270,Z6440,Z2270,Z2270⟩,⟨Z2997,Z7364,Z2997,Z2997⟩⟩,⟨⟨Z406,Z5259,Z406,Z406⟩,⟨(R u93 Z1491 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),(R Z6612 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,(R (R Z7661 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5465 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1789 u33 33),Z6046,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6821 u88 88) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3615,(R Z7810 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z972 84),Z5573,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6216,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2815,(R Z7111 u88 88),Z2815,Z2815⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5063,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1088 93),Z5604,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2166,Z6276,Z2166,Z2166⟩,⟨Z2852,(R Z7176 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5175 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1342,(R (R Z5728 u39 39) u103 103),Z1342,Z1342⟩,⟨(R u109 Z2320 109),(R Z6484 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),(R Z7538 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z492,Z5296,Z492,Z492⟩,⟨(R u93 Z1528 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),Z6660,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3359,(R (R Z7740 u64 64) u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z755 80),Z5498,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1828,(R Z6098 u64 64),Z1828,Z1828⟩,⟨(R u113 Z2726 113),(R Z6860 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3710⟩⟩,⟨⟨⟨Z61,Z5101,Z61,Z61⟩,⟨(R Z1145 u88 88),(R (R Z5630 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2211,Z6376,Z2211,Z2211⟩,⟨Z2893,(R (R Z7249 u98 98) u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z285 72),Z5213,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1380,Z5757,Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R Z6556 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3206,(R Z7590 u98 98),Z3206,Z3206⟩⟩,⟨⟨(R u12 Z519 12),Z5424,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1567 29),Z5978,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2550 113),(R Z6738 u98 98),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R (R Z7762 u64 64) u98 98),Z3488,Z3488⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5524 u39 39) u103 103),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6138 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2768,(R Z6973 u88 88),Z2768,Z2768⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5127,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1193,Z5657,Z1193,Z1193⟩,⟨Z2240,Z6416,Z2240,Z2240⟩,⟨(R Z2970 u60 60),(R Z7322 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u72 Z328 72),Z5238,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5800,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2386 45),Z6588,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3294,(R (R Z7643 u88 88) u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5446 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u80 Z1648 80),Z6016,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2602 113),Z6774,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3545,(R Z7797 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z936,Z5555,Z936,Z936⟩,⟨Z1960,(R Z6186 u88 88),Z1960,Z1960⟩,⟨Z2784,Z7017,Z2784,Z2784⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5149 u39 39) u103 103),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1255 29),Z5694,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2290 u76 76),(R Z6448 u64 64),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3012,(R (R Z7376 u64 64) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5265 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1495 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6620 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3321,(R (R Z7665 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5472,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1811,(R Z6056 u88 88),Z1811,Z1811⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6840 u98 98) u104 104),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3620,Z7819,Z3620,Z3620⟩⟩,⟨⟨(R u84 Z1018 84),Z5583,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2822,(R Z7130 u98 98),Z2822,Z2822⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5067,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1107,Z5608,Z1107,Z1107⟩,⟨Z2178,Z6288,Z2178,Z2178⟩,⟨(R Z2861 u64 64),Z7183,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z256,(R (R Z5180 u60 60) u124 124),Z256,Z256⟩,⟨Z1353,(R (R Z5735 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2324 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7542 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z504,Z5301,Z504,Z504⟩,⟨(R u93 Z1532 93),(R (R Z5861 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R Z6672 u64 64),Z2522,Z2522⟩,⟨Z3382,(R (R Z7744 u98 98) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5506 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1832,Z6106,Z1832,Z1832⟩,⟨Z2743,Z6864,Z2743,Z2743⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5107 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1152,Z5637,Z1152,Z1152⟩,⟨Z2219,Z6384,Z2219,Z2219⟩,⟨(R u113 Z2921 113),(R (R Z7256 u64 64) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5219 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1404,(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),Z1404,Z1404⟩,⟨(R u109 Z2357 109),(R Z6564 u98 98),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨Z551,Z5430,Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z5990 u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2557 113),(R Z6752 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,(R Z7770 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z908 u17 17),Z5530,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1870 u98 98) u104 104),Z6148,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2772,(R (R Z6993 u98 98) u104 104),Z2772,Z2772⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1198 u88 88),Z5671,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u12 Z2246 12),Z6424,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2989,(R Z7336 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z340,(R (R Z5244 u60 60) u124 124),Z340,Z340⟩,⟨(R u29 Z1483 29),(R (R Z5808 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),Z6596,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3305,(R (R Z7647 u88 88) u98 98),Z3305,Z3305⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5451 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1731,Z6024,Z1731,Z1731⟩,⟨(R u113 Z2612 113),Z6799,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3559,(R Z7801 u104 104),Z3559,Z3559⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5560 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1974 u104 104),Z6198,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2792,(R Z7045 u104 104),Z2792,Z2792⟩,Z3845⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),Z5158,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u93 Z1287 93),(R (R Z5702 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6460 u88 88),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z3021 u60 60),Z7390,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z5279,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1499 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2474 80),(R (R Z6628 u64 64) u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3328,(R (R Z7672 u64 64) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z693 u16 16),Z5479,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1815 u97 97),Z6068,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2666,(R Z6845 u98 98),Z2666,Z2666⟩,⟨Z3639,(R Z7826 u64 64),Z3639,Z3639⟩⟩,⟨⟨(R (R (R u84 Z1036 84) u88 88) u92 92),Z5587,(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R u109 Z2116 109),(R Z6246 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,Z7138,Z2835,Z2835⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5072,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1117,Z5619,Z1117,Z1117⟩,⟨(R Z2186 u98 98),(R Z6354 u88 88),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2868,(R Z7217 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z5190 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1357 u92 92),Z5741,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2329,(R (R Z6540 u98 98) u104 104),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7547,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z508 u76 76),Z5309,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2526 49),Z6681,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,(R Z7748 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5514,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1836,Z6118,Z1836,Z1836⟩,⟨Z2751,(R Z6873 u64 64),Z2751,Z2751⟩,Z3759⟩⟩,⟨⟨⟨Z88,Z5113,Z88,Z88⟩,⟨Z1160,(R (R Z5647 u60 60) u124 124),Z1160,Z1160⟩,⟨Z2224,Z6394,Z2224,Z2224⟩,⟨(R u113 Z2934 113),(R Z7266 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z293,(R (R Z5227 u39 39) u103 103),Z293,Z293⟩,⟨(R Z1408 u92 92),(R (R Z5776 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2361 109),(R Z6572 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3254,(R Z7608 u104 104),Z3254,Z3254⟩⟩,⟨⟨Z557,Z5434,Z557,Z557⟩,⟨(R u93 Z1592 93),(R Z5998 u104 104),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2578 49),Z6757,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3501,(R Z7774 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z923 84),Z5536,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6162,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2776,(R Z7001 u104 104),Z2776,Z2776⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5139,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1205,(R (R Z5683 u39 39) u103 103),Z1205,Z1205⟩,⟨(R u12 Z2255 12),Z6432,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2993 u124 124),(R Z7356 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5249,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1487 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2424 109),(R Z6604 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3312 u124 124),(R Z7653 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5458,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R Z1736 u33 33),Z6034,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3595,(R Z7806 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z5565 u39 39) u103 103),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2042,Z6206,Z2042,Z2042⟩,⟨Z2809,(R Z7099 u104 104),Z2809,Z2809⟩,Z3852⟩⟩,⟨⟨⟨Z194,(R (R Z5165 u39 39) u103 103),Z194,Z194⟩,⟨Z1307,(R (R Z5714 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R Z6468 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3041,(R Z7503 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z465,Z5284,Z465,Z465⟩,⟨(R u29 Z1504 29),Z5839,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),Z6640,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3334,(R (R Z7684 u64 64) u88 88),Z3334,Z3334⟩⟩,⟨⟨(R u80 Z709 80),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1820,Z6078,Z1820,Z1820⟩,⟨(R Z2675 u124 124),Z6850,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3645,(R Z7839 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R (R (R u84 Z1041 84) u88 88) u92 92),Z5592,(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z2136,Z6258,Z2136,Z2136⟩,⟨(R Z2839 u103 103),(R Z7147 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5060,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1077 93),Z5599,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2158,Z6270,Z2158,Z2158⟩,⟨Z2846,(R Z7157 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5170 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1323 28),Z5724,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2317 109),(R Z6478 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R Z7531 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z476,(R (R Z5291 u39 39) u103 103),Z476,Z476⟩,⟨(R u29 Z1509 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2506 113),Z6654,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,(R Z7736 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R Z746 u16 16),Z5493,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1825,Z6088,Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R Z6857 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5094 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),(R (R Z5626 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2198,Z6368,Z2198,Z2198⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7234 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z282,Z5210,Z282,Z282⟩,⟨(R u28 Z1368 28),(R (R Z5751 u60 60) u124 124),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u45 Z2334 45),(R Z6550 u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3195,(R (R Z7577 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z513 12),Z5419,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1564 29),Z5962,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R Z6706 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,(R Z7755 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5520,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1854,(R Z6132 u98 98),Z1854,Z1854⟩,⟨Z2762,Z6950,Z2762,Z2762⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5121,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1186,Z5652,Z1186,Z1186⟩,⟨Z2237,(R Z6410 u98 98),Z2237,Z2237⟩,⟨Z2964,(R Z7286 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5233,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1414 28),(R (R Z5795 u39 39) u103 103),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2382,Z6582,Z2382,Z2382⟩,⟨Z3263,(R Z7617 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5440 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R Z6769 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3528,(R Z7786 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z928,Z5547,Z928,Z928⟩,⟨Z1937,Z6180,Z1937,Z1937⟩,⟨Z2781,(R Z7011 u104 104),Z2781,Z2781⟩,Z3825⟩⟩,⟨⟨⟨Z139,(R (R Z5145 u60 60) u124 124),Z139,Z139⟩,⟨(R Z1225 u8 8),(R (R Z5690 u60 60) u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2273,Z6442,Z2273,Z2273⟩,⟨(R Z2998 u124 124),(R Z7369 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z5261,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1492 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),(R Z6614 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3318,(R (R Z7662 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5468,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6048,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2651 u20 20),(R Z6822 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3616,(R (R Z7811 u64 64) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z979,(R (R Z5574 u60 60) u124 124),Z979,Z979⟩,⟨(R (R Z2054 u8 8) u39 39),Z6218,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2817,(R (R Z7117 u64 64) u88 88),Z2817,Z2817⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5064,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1091 u81 81),(R (R Z5605 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2172,Z6278,Z2172,Z2172⟩,⟨Z2853,(R Z7178 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z244,Z5176,Z244,Z244⟩,⟨Z1343,(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2321 109),(R Z6486 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),(R Z7539 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z495,Z5297,Z495,Z495⟩,⟨(R u93 Z1529 93),Z5858,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2512 113),Z6664,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3372,(R (R Z7741 u98 98) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5500 u60 60) u124 124),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1829,(R Z6100 u64 64),Z1829,Z1829⟩,⟨Z2731,(R Z6861 u104 104),Z2731,Z2731⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R (R Z5631 u39 39) u103 103),Z1146,Z1146⟩,⟨Z2212,Z6378,Z2212,Z2212⟩,⟨(R u49 Z2895 49),(R Z7250 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5214 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1400,(R (R Z5761 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2338 45),(R Z6558 u98 98),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3207,(R Z7591 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u12 Z522 12),Z5425,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1568 29),Z5980,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z6741,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,(R (R Z7765 u64 64) u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5526,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6140 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2769,(R (R Z6974 u88 88) u104 104),Z2769,Z2769⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5128,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1195 u88 88),(R (R Z5660 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2241,(R Z6418 u104 104),Z2241,Z2241⟩,⟨Z2978,(R Z7324 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5239 u39 39) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1468 29),Z5803,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2394 45),Z6590,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3298,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5447,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R (R Z1654 u88 88) u92 92),Z6018,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2603 113),(R Z6778 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3546,(R Z7798 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z953,(R (R Z5556 u60 60) u124 124),Z953,Z953⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6188 u88 88),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2785,(R Z7021 u64 64),Z2785,Z2785⟩,Z3830⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z5150,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R Z1278 u17 17),(R (R Z5695 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6454 u88 88) u98 98),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3015,(R Z7382 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u65 Z440 65),Z5266,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6622 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3325,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5473 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z6062 u98 98),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2660,(R Z6841 u98 98),Z2660,Z2660⟩,⟨Z3632,(R Z7822 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5584 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2107 u33 33),Z6240,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2828,(R Z7131 u98 98),Z2828,Z2828⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z5069,Z35,Z35⟩,⟨Z1108,(R (R Z5609 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z2183 u98 98),(R Z6290 u64 64),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2864 u64 64),(R Z7187 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z265,Z5181,Z265,Z265⟩,⟨(R Z1354 u92 92),Z5736,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2325 109),(R Z6534 u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7543 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z505,Z5302,Z505,Z505⟩,⟨(R u93 Z1533 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2523 49),Z6674,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R (R Z7745 u98 98) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5507 u60 60) u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1833,Z6108,Z1833,Z1833⟩,⟨Z2748,Z6865,Z2748,Z2748⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5109,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1154,Z5639,Z1154,Z1154⟩,⟨Z2220,Z6386,Z2220,Z2220⟩,⟨(R u113 Z2927 113),(R Z7257 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z290,Z5220,Z290,Z290⟩,⟨Z1405,(R (R Z5767 u39 39) u103 103),Z1405,Z1405⟩,⟨(R u109 Z2358 109),(R (R Z6566 u64 64) u98 98),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3234 u64 64),(R Z7605 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z554,Z5431,Z554,Z554⟩,⟨(R u93 Z1583 93),(R Z5992 u98 98),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,(R Z6754 u98 98),Z2575,Z2575⟩,⟨Z3496,(R Z7771 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z920 84),Z5531,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 Z1905 109),Z6150,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2773,(R Z6994 u98 98),Z2773,Z2773⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5135 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1199 u88 88),Z5674,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u12 Z2249 12),Z6426,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2990,(R (R Z7342 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z343,Z5245,Z343,Z343⟩,⟨(R u93 Z1484 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R Z6598 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3306,(R (R Z7648 u88 88) u98 98),Z3306,Z3306⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5452,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R Z1733 u33 33),(R Z6026 u64 64),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2613 113),(R Z6805 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3589,(R (R Z7802 u64 64) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5562 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1975 u98 98),Z6200,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2796,(R Z7060 u104 104),Z2796,Z2796⟩,Z3847⟩⟩,⟨⟨⟨(R u72 Z180 72),Z5161,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1292 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),(R Z7391 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z455,Z5281,Z455,Z455⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z6632,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3331,(R (R Z7677 u64 64) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5481 u39 39) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6070 u104 104),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u84 Z2667 84),(R (R Z6847 u64 64) u98 98),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3641,(R Z7832 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R (R (R u84 Z1037 84) u88 88) u92 92),Z5589,(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨(R u109 Z2121 109),(R Z6248 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2836 u103 103),(R Z7144 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5088,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,Z5621,Z1119,Z1119⟩,⟨(R Z2187 u98 98),(R Z6356 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2871,(R Z7219 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z5191 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1358,Z5742,Z1358,Z1358⟩,⟨(R u45 Z2330 45),(R Z6542 u98 98),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R Z7551 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5310 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1553,(R Z5907 u88 88),Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z6683,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3455,(R Z7749 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u80 Z813 80),Z5515,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1837,Z6120,Z1837,Z1837⟩,⟨Z2752,Z6876,Z2752,Z2752⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5114,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,Z5648,Z1164,Z1164⟩,⟨Z2225,(R Z6398 u64 64),Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R (R Z7271 u64 64) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z298,Z5228,Z298,Z298⟩,⟨(R Z1409 u92 92),(R (R Z5783 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2362 109),Z6574,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3258,(R (R Z7611 u64 64) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z558,(R (R Z5435 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1593 93),(R Z6000 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6759,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,(R (R Z7775 u64 64) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5539 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1924,Z6164,Z1924,Z1924⟩,⟨Z2777,Z7002,Z2777,Z2777⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5140 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1210,(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),Z1210,Z1210⟩,⟨(R u12 Z2257 12),Z6434,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2994 u124 124),(R Z7357 u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5251,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1488 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2433 u103 103),(R Z6606 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3313 u124 124),(R Z7655 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5460,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1737 u33 33),Z6036,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2617 113),(R Z6817 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3596,(R (R Z7807 u64 64) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z969 84),Z5568,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2044,Z6210,Z2044,Z2044⟩,⟨(R Z2810 u39 39),Z7100,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5166 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1309 28),(R (R Z5717 u39 39) u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2313 109),(R Z6470 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R (R Z7504 u88 88) u104 104),Z3042,Z3042⟩⟩,⟨⟨Z466,(R (R Z5286 u39 39) u103 103),Z466,Z466⟩,⟨(R u29 Z1505 29),(R (R Z5840 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z6644,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3335,(R (R Z7687 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z715,(R (R Z5486 u39 39) u103 103),Z715,Z715⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨Z2681,Z6851,Z2681,Z2681⟩,⟨Z3649,Z7844,Z3649,Z3649⟩⟩,⟨⟨Z1042,Z5594,Z1042,Z1042⟩,⟨Z2146,Z6260,Z2146,Z2146⟩,⟨Z2840,(R Z7148 u104 104),Z2840,Z2840⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32897 ok32897)
