import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s32527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 7674638249566820237332) (lf 57349)) (node (lf 11611234443) (lf 1135014320024813612) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 7379508363183486566428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 16845537300) (lf 1925315) (lf 1925315))) (node (node (lf 109960357789828) (lf 3359035) (lf 7305793448880598712356) (lf 109960357789828)) (node (lf 132503030849709) (lf 1116998268757762112) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082885) (lf 9150666020136072118318) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016073) (lf 1130538758212337712) (lf 16712016073) (lf 16712016073))) (node (node (lf 954862087519248530) (lf 3195245) (lf 9002947965552190685254) (lf 954862087519248530)) (node (lf 100617327796375) (lf 1135043456478969976) (lf 100617327796375) (lf 100617327796375)) (node (lf 12544308434414017740820) (lf 963880277192065096) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132506722107568) (lf 138004682096748) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 117659958689846) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 828747552983023628) (lf 1663131) (lf 1663131)) (node (lf 140204310421719) (lf 130851011411976) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597587) (lf 3293453) (lf 1044916484659019796) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 1116999921649516590) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535120453701) (lf 9298275991627431346204) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 1130534358420930582) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3293509) (lf 108862791794726) (lf 95118293049483)) (node (lf 16308920467) (lf 954875282128011340) (lf 16308920467) (lf 16308920467)) (node (lf 61028197556239) (lf 7822320306140008218676) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016382146554406048989228) (lf 16845832248) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117657878806662) (lf 3375481) (lf 135253889826896) (lf 117657878806662)) (node (lf 8120639543) (lf 131951865233436) (lf 8120639543) (lf 8120639543)) (node (lf 12618104419007622332438) (lf 9298122895628379537484) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 68727597867093) (lf 7231790284410349322248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 125906229436549) (lf 16912449603) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 112163608428616) (lf 4362592303) (lf 4362592303)) (node (lf 15101304989) (lf 10403020812) (lf 15101304989) (lf 15101304989)) (node (lf 66528440295481) (lf 107761535320076) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13221568645) (lf 3440927) (lf 9076626829067826954262) (lf 13221568645)) (node (lf 26941189316623) (lf 1080962877555081268) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 7822320301741961707564) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961593105863866925062) (lf 3375445) (lf 134152230699056) (lf 9961593105863866925062)) (node (lf 103916265447589) (lf 136352529055822) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716473473078771788) (lf 8855337975369133785142) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507192058031) (lf 16845930564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 138550008840236) (lf 516157) (lf 516157)) (node (lf 16711868629) (lf 698139315229851656) (lf 16711868629) (lf 16711868629)) (node (lf 136905641205941) (lf 91268592222216) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 127005875364007) (lf 107212853329948) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 1044920335231418382) (lf 778319) (lf 778319)) (node (lf 1040507) (lf 9076473702282449567758) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4764917767) (lf 3309867) (lf 130851950936086) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 1116992774085738550) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5302231115) (lf 7527136368864564609070) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 1130537658029604902) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465171) (lf 3375457) (lf 9002902928456405270596) (lf 29139004465171)) (node (lf 31339772698647) (lf 1117010363385823299) (lf 31339772698647) (lf 31339772698647)) (node (lf 102158438002440724053245970) (lf 9150485886046581620800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856716849) (lf 1071971070926241872) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15101075613) (lf 13087703092) (lf 15101075613) (lf 15101075613)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 1071941932593037320) (lf 778323) (lf 778323)) (node (lf 69827109511271) (lf 891787500258377736) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 15637880997) (lf 810742495423397932) (lf 15637880997) (lf 15637880997)) (node (lf 614467) (lf 136353804124246) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 1130504671472320532) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054572732) (lf 936826795067047950) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7305793440084505690132) (lf 1138821)) (node (lf 8633859947400709554314) (lf 819750800632234030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834058006599) (lf 9150395794262824747036) (lf 47834058006599) (lf 47834058006599)) (node (lf 8929278100447367282850) (lf 1130500273559961622) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476770955) (lf 3350935) (lf 891802893421166628) (lf 11476770955)) (node (lf 12953460909) (lf 918844288233209928) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 9372062977818008420398) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288176133265261412394) (lf 1130511270958104632) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1237015) (lf 3244399) (lf 9076843028238220197958) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1144052852273938499) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803989) (lf 9372062992111659581512) (lf 14832803989) (lf 14832803989)) (node (lf 7986896979) (lf 1130537662861443182) (lf 7986896979) (lf 7986896979))) (node (node (lf 10773348927599370608674) (lf 14362001475) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559221) (lf 138550679928886) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 891797947766325260) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323383) (lf 6493920523659648335884) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 6493992586751244533782) (lf 1409359877)) (node (lf 97318390292645) (lf 1144021519413788718) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 7822203208151649861676) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 10403102742) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552966797) (lf 3293511) (lf 127554489745446) (lf 112711552966797)) (node (lf 64324987412517) (lf 1080976071694614604) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 7896125296833490157620) (lf 1712209) (lf 1712209)) (node (lf 69826572574767) (lf 1130517868833275972) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870385950048390) (lf 3187075) (lf 16375513196) (lf 963870385950048390)) (node (lf 8120705081) (lf 95669054717996) (lf 8120705081) (lf 8120705081)) (node (lf 16577650899) (lf 9298276018015710412876) (lf 16577650899) (lf 16577650899)) (node (lf 68727329169461) (lf 6124994647185017716744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10846928735012479320070) (lf 17047249022) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 516151) (lf 123158724870216) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 738675560569667598) (lf 16980353229) (lf 16980353229)) (node (lf 1693419988130267192) (lf 9002947933666353479692) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 11074183301) (lf 3178789) (lf 8560172038198548529174) (lf 11074183301)) (node (lf 61026049777679) (lf 1135006070465912884) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 9150503889449974857772) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 1130500274633703462) (lf 15638257863) (lf 15638257863))) (node (node (lf 11678113926) (lf 3539285) (lf 107764488110136) (lf 11678113926)) (node (lf 134702591025301) (lf 963886874261880899) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 918834384776822838) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374758) (lf 1130531063107223622) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164998020038557708) (lf 100066497421366) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 516147) (lf 105564793733166) (lf 516147) (lf 516147)) (node (lf 15101239497) (lf 738675560167014408) (lf 15101239497) (lf 15101239497)) (node (lf 139104664330421) (lf 7674674271766769500168) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 11208532105) (lf 963856087936163868) (lf 11208532105) (lf 11208532105)) (node (lf 1441187619047702576) (lf 16107044942) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114587351) (lf 1130534357884059662) (lf 17114587351) (lf 17114587351)) (node (lf 2056435) (lf 7231862345302922264590) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 6789149506826970382372) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 1135014320695902262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 8855337970971087274030) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 882802294390292528) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5704687637) (lf 3514795) (lf 8781587035567761784900) (lf 5704687637)) (node (lf 65424633258007) (lf 1135024766928781398) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 8855355995265201438784) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 1130538760359821392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15033958556) (lf 12886237248) (lf 15033958556) (lf 15033958556)) (node (lf 2056371) (lf 116560312827956) (lf 2056371) (lf 2056371)) (node (lf 1810643) (lf 10402988040) (lf 1810643) (lf 1810643)) (node (lf 66528440148023) (lf 936823496532164616) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637815433) (lf 900827139401121836) (lf 15637815433) (lf 15637815433)) (node (lf 1663171) (lf 136354475212896) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 1130512368053829652) (lf 942183) (lf 942183)) (node (lf 14093884496544365527102) (lf 127552879132686) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 7674737328758622568468) (lf 1138823)) (node (lf 24741897609229) (lf 918829992434565166) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821732469624815622) (lf 7896026204447548293148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 891797948437413910) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 127554355527716) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1080973874818842696) (lf 1466419) (lf 1466419)) (node (lf 990906280989769868) (lf 9150404814656219037748) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1126030764498567338) (lf 1130531062167699512) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 712727) (lf 3457393) (lf 1044949470007853136) (lf 712727)) (node (lf 9076653869361651826838) (lf 98966515908636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 1144026463994495052) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 16375832692) (lf 16577880243) (lf 16577880243))) (node (node (lf 12148121765) (lf 15033983072) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 12885540928) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 1044920335097200652) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363702) (lf 7305649320498383061004) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 2483134469) (lf 3375389) (lf 90170020102166) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 900827139937992756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 7379508371979579588652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 828752501791981604) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707914) (lf 3457357) (lf 107763951239216) (lf 918828892453707914)) (node (lf 64325255864341) (lf 1135019267223158860) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412361) (lf 9371864822732938641460) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 138001863508036) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3825377289) (lf 3416479) (lf 3825377289) (lf 3825377289)) (node (lf 12953526455) (lf 109962706092076) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 1135023662652096590) (lf 16577650887) (lf 16577650887)) (node (lf 136905641320629) (lf 8559964864919107715080) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 88859811120685952352403462) (lf 878297595318222876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1040447) (lf 139651399532616) (lf 1040447) (lf 1040447)) (node (lf 6510338135) (lf 1130500273023090702) (lf 6510338135) (lf 6510338135)) (node (lf 16712130745) (lf 9396125708) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 108861718052886) (lf 1006706695)) (node (lf 97318524510375) (lf 864791194952532022) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012101) (lf 7527082325669036064814) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 891803996086911014) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3473751) (lf 8560226100085774745656) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1135023665269669972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131955422757064) (lf 9298077847537477845046) (lf 131955422757064) (lf 131955422757064)) (node (lf 1144046262788341934) (lf 1130534361642156102) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12684861581) (lf 13087506460) (lf 12684861581) (lf 12684861581)) (node (lf 11585104751533025017898) (lf 116559910174766) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 123159665344712) (lf 1130511267736879112) (lf 123159665344712) (lf 123159665344712)) (node (lf 9298276040563618382004) (lf 7674728314962298044424) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15637815463) (lf 1134992876326379548) (lf 15637815463) (lf 15637815463)) (node (lf 12953575601) (lf 117661971955796) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 698140415546802196) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347516) (lf 9002749776382260445198) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 91270471270436) (lf 13355835527)) (node (lf 62125695688749) (lf 900827140743299136) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388921869) (lf 8855355985369596788782) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 936845489918836784) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 99516339626131) (lf 3309923) (lf 9003056050843736145988) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 1135030262339436640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 127553751580776) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 303139) (lf 13423108168) (lf 303139) (lf 303139)) (node (lf 9224227824150015983770) (lf 136351522422836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827027) (lf 666609718919331852) (lf 1827027) (lf 1827027)) (node (lf 113038991888536552793096246) (lf 114358336749576) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1044931881714614408) (lf 94568939372588) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681079912863791333380) (lf 138554572243056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885)) (node (lf 1148555360443678910) (lf 8559964871516177481748) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 936830093601931284) (lf 1204363)) (node (lf 59926672416805) (lf 1008901984982138926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035937878814244998) (lf 9150503880653881835548) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693605) (lf 1044920335768289302) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888517) (lf 3178821) (lf 7674728331454972461094) (lf 24740957888517)) (node (lf 12148170899) (lf 1135017070347386952) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 9298023803242437673012) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 1098979474550980664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838921751) (lf 3342709) (lf 1071971067906326608) (lf 5838921751)) (node (lf 3825655861) (lf 112160655638556) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 9298113888429124780108) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867123) (lf 639585921125171208) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15369412773) (lf 16644333688) (lf 15369412773) (lf 15369412773)) (node (lf 16980091053) (lf 131954281152576) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 1130534357749841932) (lf 8389369885) (lf 8389369885)) (node (lf 9372058511608756486326) (lf 7674638245168773726220) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 7674638250666331865110) (lf 4630814725)) (node (lf 846771849111306380) (lf 954870335466537012) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13490512069) (lf 9371756731943835041836) (lf 13490512069) (lf 13490512069)) (node (lf 7986864231) (lf 1130512369127571492) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154239499) (lf 3178833) (lf 936845486764720176) (lf 3154239499)) (node (lf 93091568025198314593222676) (lf 116561319460942) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62127843418185) (lf 9372080995515052818484) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 1130537660042870852) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 153935386148872) (lf 3539325) (lf 153935386148872) (lf 153935386148872)) (node (lf 136902151184565) (lf 117659287601196) (lf 136902151184565) (lf 136902151184565)) (node (lf 135804116066455) (lf 85221278965768) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 90169080578056) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282290311) (lf 864776894858919964) (lf 12282290311) (lf 12282290311)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 891797947900542990) (lf 6376054863) (lf 6376054863)) (node (lf 16712016057) (lf 9076464695083194810382) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 114359276273686) (lf 1543626759)) (node (lf 131403384971431) (lf 954863187500105782) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399305) (lf 8855256906177794457646) (lf 14027399305) (lf 14027399305)) (node (lf 9076870068535266164902) (lf 91269867864102) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161436819) (lf 3391835) (lf 130854232637496) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 1144030862041055299) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 8265105215404137693238) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946257) (lf 13288562758) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 157236471185422) (lf 11677319203) (lf 157236471185422) (lf 157236471185422)) (node (lf 1548443) (lf 136351119769646) (lf 1548443) (lf 1548443)) (node (lf 136354475966664) (lf 1130517864806744072) (lf 136354475966664) (lf 136354475966664)) (node (lf 2023543) (lf 9076680864566774104072) (lf 2023543) (lf 2023543))) (node (node (lf 12416589989) (lf 1144021518205829148) (lf 12416589989) (lf 12416589989)) (node (lf 869299194305118384) (lf 138552693194836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556802128) (lf 747682760227078164) (lf 193520556802128) (lf 193520556802128)) (node (lf 139105000128732) (lf 101164599672846) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 7305658333200028598407) (lf 3506485) (lf 96768029491236) (lf 7305658333200028598407)) (node (lf 1369155862660497452) (lf 963875879145463872) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 59928820162573) (lf 8855392014166615818286) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 138000521330736) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108525670533) (lf 3228009) (lf 130855037943876) (lf 117108525670533)) (node (lf 135802505339063) (lf 1117024659922944112) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 9298276011418640646208) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957360) (lf 1130538761970434152) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 4362575901) (lf 109963377180726) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 127552476479496) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1400875) (lf 1080958479508570156) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 139654889193596) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 1098963531162615828) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 96766955749396) (lf 90119)) (node (lf 15772000427) (lf 1144008874291871788) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 7527082315773431414812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 738675561106538518) (lf 1925283) (lf 1925283))) (node (node (lf 1006739467) (lf 3391803) (lf 8560172045895129923620) (lf 1006739467)) (node (lf 12953460911) (lf 1135012667535679552) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 9298239972726016966702) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579048063176) (lf 11812429872) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 954862087049461892) (lf 3244397) (lf 114362497499206) (lf 954862087049461892)) (node (lf 135801968418967) (lf 1135043458626453624) (lf 135801968418967) (lf 135801968418967)) (node (lf 12544308438262509764628) (lf 1144024264971239496) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1990771) (lf 138005084799084) (lf 1990771) (lf 1990771))) (node (node (lf 29140078338053) (lf 14228676692) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 1130504670935449612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310421687) (lf 134149546344456) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1135002774548742190) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 6641611587432091074604) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 1130537656955863062) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3342661) (lf 936839989206581286) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 954875284275494988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 7896107282434980642868) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 891820488761327684) (lf 1957999) (lf 1957999))) (node (node (lf 117659959222418) (lf 3424633) (lf 15570141288) (lf 117659959222418)) (node (lf 4362543157) (lf 136349911810076) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248573974) (lf 9371909871923351961676) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867061) (lf 7305577260705321746440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8412526040113556504708) (lf 16913031292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 532543) (lf 13422411848) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 16845471756) (lf 14832804045) (lf 14832804045)) (node (lf 66528306077753) (lf 891789699281633292) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000375941) (lf 3473695) (lf 101165136543766) (lf 10000375941)) (node (lf 61026184060967) (lf 1116991674574110772) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455614601) (lf 9298059827641410191404) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 11007123492) (lf 6912794663) (lf 6912794663))) (node (node (lf 95667109314694) (lf 3391829) (lf 7305793459875714990136) (lf 95667109314694)) (node (lf 134702859493557) (lf 138549404860494) (lf 134702859493557) (lf 134702859493557)) (node (lf 12396716473473078771784) (lf 9150485880549023481910) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735727) (lf 936857584546742342) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1279072873654419468) (lf 3473791) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 499763) (lf 139649520484396) (lf 499763) (lf 499763)) (node (lf 15101255881) (lf 1130484879457419272) (lf 15101255881) (lf 15101255881)) (node (lf 136905641074869) (lf 7674638242969750470664) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8486322024707295297670) (lf 954852741669879836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 14227767374) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1040479) (lf 1130531059349127182) (lf 1040479) (lf 1040479)) (node (lf 1007723) (lf 82472901722126) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 134150485868566) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 1116999922186387510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7181279307) (lf 900815588220796974) (lf 7181279307) (lf 7181279307)) (node (lf 13282196222757368004680) (lf 1130538757541249062) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1946329093) (lf 3408225) (lf 108864805060676) (lf 1946329093)) (node (lf 65424767508519) (lf 1117010368419266646) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 918839882334961728) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695761) (lf 1130534362313244752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1573020) (lf 12215148598) (lf 1573020) (lf 1573020)) (node (lf 2056383) (lf 109963242962996) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 1130534357481406472) (lf 680011) (lf 680011)) (node (lf 69827109511255) (lf 9002902895471056437256) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15637717129) (lf 819749701120606252) (lf 15637717129) (lf 15637717129)) (node (lf 680003) (lf 138552827412566) (lf 680003) (lf 680003)) (node (lf 1843409) (lf 882790749048438804) (lf 1843409) (lf 1843409)) (node (lf 2089087) (lf 8781587005880947834894) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7674728321559367811092) (lf 1204357)) (node (lf 1417261) (lf 864786790463569966) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 9297969746852769595420) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 828747553654112278) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3375425) (lf 108862657576996) (lf 13624254603)) (node (lf 16174686381) (lf 109964249645128) (lf 16174686381) (lf 16174686381)) (node (lf 990906280989769924) (lf 7084369478396991160372) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943819) (lf 891813891691561016) (lf 16040943819) (lf 16040943819))) (node (node (lf 188435) (lf 3285391) (lf 127556637229126) (lf 188435)) (node (lf 9076653869361651925158) (lf 1144052856904466556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416773) (lf 9372081006510169096264) (lf 16443416773) (lf 16443416773)) (node (lf 16577896691) (lf 1130538762373087342) (lf 16577896691) (lf 16577896691))) (node (node (lf 10773348923200854310916) (lf 14362894422) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 139650191573046) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 1130512367516958732) (lf 8389402717) (lf 8389402717)) (node (lf 140204310192311) (lf 7231790286609372577804) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 6789140491931134230550) (lf 2483101701)) (node (lf 95119232770189) (lf 819754099167117364) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 8855220876281263800364) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 16845553686) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 3342663) (lf 101166881374256) (lf 774704907278172292)) (node (lf 64324987412501) (lf 1080976073842098252) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 8855355988668131672116) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856700463) (lf 1044942876092203076) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1543675913) (lf 3219847) (lf 16509747308) (lf 1543675913)) (node (lf 106115288719541) (lf 98967589650476) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430134423) (lf 9372062994310682837068) (lf 14430134423) (lf 14430134423)) (node (lf 112434676557187077582389300) (lf 7231799291609604079624) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10847144912193109418018) (lf 774708756574732316) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341879) (lf 131954818023496) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 747682759824424974) (lf 14832738461) (lf 14832738461)) (node (lf 136905775554793) (lf 114358605185036) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221666949) (lf 3195173) (lf 107762206408726) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 1135014320561684532) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 9298077842039919706156) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 1130504672680280102) (lf 15638257831) (lf 15638257831))) (node (node (lf 95667109314694) (lf 3359063) (lf 7674737348549831868472) (lf 95667109314694)) (node (lf 103915996881045) (lf 1008922877850550356) (lf 103915996881045) (lf 103915996881045)) (node (lf 132506252353741) (lf 7822338321638029361206) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017710) (lf 108862053908550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537312397) (lf 112163272884259) (lf 10537312397) (lf 10537312397)) (node (lf 516139) (lf 109962840309806) (lf 516139) (lf 516139)) (node (lf 16711950549) (lf 1130494775062216712) (lf 16711950549) (lf 16711950549)) (node (lf 134705544077493) (lf 8560117987306438590472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15637733541) (lf 963877533110681628) (lf 15637733541) (lf 15637733541)) (node (lf 1441187619047669808) (lf 16643981390) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 139653010940118) (lf 1130538755930636302) (lf 139653010940118) (lf 139653010940118)) (node (lf 2056427) (lf 7305649321597894688782) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 7231871364596804927524) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1144014371850010678) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 9298059828740921819182) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145191) (lf 1130511270421233712) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004465157) (lf 3162467) (lf 9002947964452679057476) (lf 29139004465157)) (node (lf 65424633159703) (lf 1144031961552699459) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9150503900445091135552) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 13959913552) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1835200) (lf 12885450816) (lf 1835200) (lf 1835200)) (node (lf 1400987) (lf 117659824472116) (lf 1400987) (lf 1400987)) (node (lf 1810635) (lf 16845438984) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 8781587002582412951560) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15637880969) (lf 918828887084204067) (lf 15637880969) (lf 15637880969)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 936833944576983060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457101795695841518534718) (lf 9530343438) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 8560181044298291658772) (lf 1204359)) (node (lf 59926403964965) (lf 918841538044854318) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821735768159698950) (lf 7822320292945868685340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258149) (lf 1130512368188047382) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3506497) (lf 134151425392676) (lf 1155085)) (node (lf 3691421747) (lf 1117002669690388552) (lf 3691421747) (lf 3691421747)) (node (lf 990904631520952460) (lf 7527136372163099492404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792478765) (lf 138001058201656) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5838659591) (lf 3482023) (lf 9003056057440805912656) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 100066027552796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 16846323828) (lf 16309182643) (lf 16309182643))) (node (node (lf 11611185285) (lf 16107044899) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 116561118134336) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 85221547278348) (lf 6241820701) (lf 6241820701)) (node (lf 9372063017957968232630) (lf 8560027917512914272268) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 4630618117) (lf 3391773) (lf 7305658333195195957270) (lf 4630618117)) (node (lf 846773498580123812) (lf 918833290969448500) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729796874249) (lf 7527082324569524437036) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1130504672546062372) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 3359055) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 1135019269370642508) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434569) (lf 954862082686828596) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 1071964473856475204) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 153933104447496) (lf 3441021) (lf 153933104447496) (lf 153933104447496)) (node (lf 136902151184567) (lf 112161729380396) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430036119) (lf 9298239993616737894484) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576213) (lf 675614718144200712) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282355879) (lf 810737553593761820) (lf 12282355879) (lf 12282355879)) (node (lf 12953575607) (lf 13690847308) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1130504671069667342) (lf 6510338127) (lf 6510338127)) (node (lf 16712114409) (lf 6051198666989325418510) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 8560226081394077073430) (lf 1543577607)) (node (lf 131403519221931) (lf 864791188510081078) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490495625) (lf 819750794927980590) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3490135) (lf 114361557975096) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1135023662652096579) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430988) (lf 9371864823832450269238) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144045712696983726) (lf 1130537660177088582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345229) (lf 11544059948) (lf 14832345229) (lf 14832345229)) (node (lf 1564861) (lf 117659421818926) (lf 1564861) (lf 1564861)) (node (lf 136354475983060) (lf 891797947497889800) (lf 136354475983060) (lf 136354475983060)) (node (lf 9150688575524852891828) (lf 8560172030501967134728) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12416508041) (lf 1135014318951071772) (lf 12416508041) (lf 12416508041)) (node (lf 12953559225) (lf 123159530176596) (lf 12953559225) (lf 12953559225)) (node (lf 193520556818524) (lf 1130485979774369812) (lf 193520556818524) (lf 193520556818524)) (node (lf 14020088513050675216444) (lf 9076536752677232869390) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 7231916400593078714404) (lf 11208417415)) (node (lf 62126769446959) (lf 918839882200670272) (lf 62126769446959) (lf 62126769446959)) (node (lf 42336231399437) (lf 9150503890549486485550) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388489) (lf 1130517867491098672) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117108525670547) (lf 3342691) (lf 9076843027138708570180) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 1135030264486920288) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 46734814781461) (lf 9298113881832055013440) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 138004279427176) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 319523) (lf 13423370312) (lf 319523) (lf 319523)) (node (lf 1548349) (lf 138550545711156) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 1130484879725854732) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 1044909887589253128) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044936279761125512) (lf 107213927071788) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681115941660810297348) (lf 139654083887216) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 137998642282516) (lf 1876163) (lf 1876163)) (node (lf 1148555360443547838) (lf 82473304375316) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 9002947938064399990804) (lf 1335435)) (node (lf 59926672416781) (lf 1080959575597277230) (lf 59926672416781) (lf 59926672416781)) (node (lf 8486466154191170060422) (lf 9298077833243826683932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564549) (lf 1130531059885998102) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3195205) (lf 107763280150566) (lf 42334217805837)) (node (lf 16308936883) (lf 1144024267454660680) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 9371810779537410097204) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792429613) (lf 1130537659237564472) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 118209782145171) (lf 3252619) (lf 13959528528) (lf 118209782145171)) (node (lf 66524279136309) (lf 10469621788) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104422856248672326) (lf 9371900864724097204300) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306159701) (lf 9002650693891923230728) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15369281669) (lf 16643981379) (lf 15369281669) (lf 15369281669)) (node (lf 16980091037) (lf 136352327729216) (lf 16980091037) (lf 16980091037)) (node (lf 15101305045) (lf 1098963530625744908) (lf 15101305045) (lf 15101305045)) (node (lf 2039929) (lf 96766418878476) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 96767089967126) (lf 9463472261)) (node (lf 846773498580074636) (lf 963869282075697204) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128106595147973) (lf 7527091331768779194412) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1044925283906158628) (lf 7449927751) (lf 7449927751))) (node (node (lf 5301723147) (lf 3244369) (lf 114361021104176) (lf 5301723147)) (node (lf 101716973740197) (lf 117653516173379) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 7379562420672666271798) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1130538759554515012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1286299) (lf 3359103) (lf 1286299) (lf 1286299)) (node (lf 16711622837) (lf 123156845821996) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 10402881644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028053) (lf 7305658325498614562824) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15503646887) (lf 900827138327379996) (lf 15503646887) (lf 15503646887)) (node (lf 17114325175) (lf 131955086458956) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1130512367651176462) (lf 8523604055) (lf 8523604055)) (node (lf 1121531563521933496) (lf 81373390077966) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 1044917584170647574) (lf 2617368583)) (node (lf 105015105872015) (lf 963870386754863158) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638012041) (lf 9150404811357684154414) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 137999850242086) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 134152767569976) (lf 7748434236364146507923)) (node (lf 1499191) (lf 1008923970718318659) (lf 1499191) (lf 1499191)) (node (lf 5704933395) (lf 8855401025763917086774) (lf 5704933395) (lf 5704933395)) (node (lf 62129856946225) (lf 16845946950) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 157236471513110) (lf 11678277678) (lf 157236471513110) (lf 157236471513110)) (node (lf 2056381) (lf 138550143057966) (lf 2056381) (lf 2056381)) (node (lf 778333) (lf 1130531058946473992) (lf 778333) (lf 778333)) (node (lf 69827109511283) (lf 107761266884616) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11879620745) (lf 783720904101576748) (lf 11879620745) (lf 11879620745)) (node (lf 1597507) (lf 139652204838996) (lf 1597507) (lf 1597507)) (node (lf 1843423) (lf 1130494775867523092) (lf 1843423) (lf 1843423)) (node (lf 139105000128700) (lf 107761669537806) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1122313) (lf 3359031) (lf 7305739405685070168100) (lf 1122313)) (node (lf 1369155863667154990) (lf 1008911876090257472) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 59928551661581) (lf 9150539919346505515054) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905372803273) (lf 1071953478740197424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136348821) (lf 3309929) (lf 8560226107782356140102) (lf 117110136348821)) (node (lf 101717107859607) (lf 1117024657037197379) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509879364) (lf 9372081002112122585152) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085498367650955440) (lf 15570526312) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1368227) (lf 1335374) (lf 1368227) (lf 1368227)) (node (lf 8389140541) (lf 112162400469046) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 747682759690207244) (lf 2056403) (lf 2056403)) (node (lf 140204444672183) (lf 1071931485487726600) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3154485291) (lf 1080971124496269356) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 6641602571436743295004) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 1130537656821645332) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 7674593213570546450452) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 8560117993903508357140) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1144021519279570988) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 810733700068573212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 747682760361295894) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3506491) (lf 107763145932836) (lf 2885804043)) (node (lf 16174686383) (lf 1135014321366990912) (lf 16174686383) (lf 16174686383)) (node (lf 121510062301381) (lf 9372026949020989390894) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976939) (lf 16845766704) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 1044943972449714246) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 1144050655733727352) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916741) (lf 8855401035659521736776) (lf 14295916741) (lf 14295916741)) (node (lf 7986913395) (lf 1269868) (lf 7986913395) (lf 7986913395))) (node (node (lf 55528894341157) (lf 14362001443) (lf 55528894341157) (lf 55528894341157)) (node (lf 8389107757) (lf 131953610063926) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 882790748511567884) (lf 1810525) (lf 1810525)) (node (lf 135805995245751) (lf 135249057988616) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1089541) (lf 3293455) (lf 134150351650836) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 1135014320159031342) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 6715398563727063498796) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 1107970730551590934) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3162439) (lf 114360350015526) (lf 95118293049477)) (node (lf 1482805) (lf 963882483530252364) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 9150485879449511854132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574827) (lf 1130512371275055172) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 963870385950048390) (lf 3449251) (lf 130857453863016) (lf 963870385950048390)) (node (lf 66524816023605) (lf 138548935098396) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038389123694614) (lf 9150666036628746534988) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 66528305913909) (lf 7674512142180183867400) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 8523358271) (lf 116561655005256) (lf 8523358271) (lf 8523358271)) (node (lf 16980353237) (lf 1130484879860072462) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264583224) (lf 108861046964236) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 11074117765) (lf 3490079) (lf 7305793441184017317910) (lf 11074117765)) (node (lf 61026184060943) (lf 1116999922052169780) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012103) (lf 7822338316140471222316) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 16845668388) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597698182) (lf 3424597) (lf 7674728341350577111096) (lf 9597698182)) (node (lf 101716973625493) (lf 138551552344142) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396716473473078755400) (lf 9298059833138968330294) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 1130517868967493702) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1279072875734867988) (lf 3506559) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 499755) (lf 98967723868206) (lf 499755) (lf 499755)) (node (lf 16711950551) (lf 698140414741495816) (lf 16711950551) (lf 16711950551)) (node (lf 139104664461525) (lf 96766150443016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11879637157) (lf 954848888547205148) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 14362001486) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321431) (lf 85221681496078) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 6125057700878335901710) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 135249997512726) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 1135007172595253302) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 99740291179273090748661770) (lf 7822320302841473335342) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13282196226605860044872) (lf 16845684774) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3557007381) (lf 3440993) (lf 8560226106682844512324) (lf 3557007381)) (node (lf 65424767508503) (lf 1135024764781297750) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 7822338327135587500096) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695729) (lf 1098992668690514000) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1835164) (lf 13087719478) (lf 1835164) (lf 1835164)) (node (lf 1466539) (lf 112162266251316) (lf 1466539) (lf 1466539)) (node (lf 12765696389844770111562) (lf 1130537656016338952) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69827109511223) (lf 108860778528776) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416589961) (lf 878301994438541356) (lf 12416589961) (lf 12416589961)) (node (lf 1614019) (lf 139652339056726) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1130511268542185492) (lf 843877) (lf 843877)) (node (lf 14093884496544902529086) (lf 114358739402766) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 8560172037099036901396) (lf 1335429)) (node (lf 26941055131685) (lf 900815593925050414) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834057990151) (lf 7527091322972686172188) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315726437) (lf 1130504671606538262) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3408193) (lf 114360215797796) (lf 13624270987)) (node (lf 132504104607917) (lf 954873085252239432) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117504253868195217548) (lf 7527091336166825705524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 1130512370469748792) (lf 16040943787) (lf 16040943787))) (node (node (lf 188423) (lf 3375473) (lf 13288439878) (lf 188423)) (node (lf 9076653869361651925142) (lf 94568469331996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295802005) (lf 963882476215320652) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 16846274670) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773348927598900822020) (lf 15033720928) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 109964048269376) (lf 12953559197) (lf 12953559197)) (node (lf 6510321693) (lf 936833944040112140) (lf 6510321693) (lf 6510321693)) (node (lf 135805189939383) (lf 7674512144379207122956) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 7305649325995941199894) (lf 4630585349)) (node (lf 103915728511141) (lf 864790095440904244) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874309) (lf 9150368781461153497132) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099005867796758692) (lf 747687708499165220) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918820095354028164) (lf 3457353) (lf 7674728336952530599984) (lf 918820095354028164)) (node (lf 31339638464533) (lf 1117004868713644108) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 9150503893848021368884) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 1130531062973005892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3825393685) (lf 3375485) (lf 134156391448686) (lf 3825393685)) (node (lf 12416639157) (lf 100067101294636) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 9372081008709192351820) (lf 14967038151) (lf 14967038151)) (node (lf 112434528969722038816768052) (lf 7305586267904576503816) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10847144907794593103878) (lf 878296495806578716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516143) (lf 136352864600136) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 1130494775464869902) (lf 16980353181) (lf 16980353181)) (node (lf 16712130805) (lf 1044912086612508684) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 13221798021) (lf 3227941) (lf 7674737329858134196246) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 1144013272338382900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 9298113870836938735660) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 882796796832153638) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3408215) (lf 8560181064089500958776) (lf 1543675923)) (node (lf 134702322458773) (lf 1117009266760155220) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 7896125297933001785398) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 138001997725766) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12684861589) (lf 10940022812) (lf 12684861589) (lf 12684861589)) (node (lf 1007679) (lf 112161863598126) (lf 1007679) (lf 1007679)) (node (lf 16711852233) (lf 1130504670667014152) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040563618513108) (lf 101164197019656) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416589991) (lf 1116982328255512604) (lf 12416589991) (lf 12416589991)) (node (lf 1441187618913452080) (lf 16912449614) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 10403037198) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8560027918612425900046) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 7305658340891777351716) (lf 10134610055)) (node (lf 1450033) (lf 1144021519950659638) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9371846805035894243374) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 891809493645049904) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 3195235) (lf 9076734940747651481668) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 1117015863829921888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 9298077853035035983936) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510795824) (lf 13959651408) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 15033958556) (lf 13087801408) (lf 15033958556) (lf 15033958556)) (node (lf 2056363) (lf 123157382692916) (lf 2056363) (lf 2056363)) (node (lf 2056413) (lf 698136016963354636) (lf 2056413) (lf 2056413)) (node (lf 69826975162423) (lf 9002947931467330224136) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 828759099600830600) (lf 918828892922937388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130517865612050452) (lf 1892581) (lf 1892581)) (node (lf 140204310388927) (lf 130851414065166) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 108861583835156) (lf 1335431)) (node (lf 59926403964941) (lf 107214061289518) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575462789314) (lf 7822338307344378200092) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852630117) (lf 936833944711200790) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888523) (lf 3522881) (lf 96768163708966) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 1117002671837872200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990906280989720716) (lf 7822284277342989189172) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727060930637) (lf 1071957876786708536) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838921751) (lf 3277173) (lf 9076843033735778336848) (lf 5838921751)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 8855392030659290234956) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 16846340214) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15369347237) (lf 16107462768) (lf 15369347237) (lf 15369347237)) (node (lf 16980091061) (lf 117660629778496) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 137998105411596) (lf 8389369933) (lf 8389369933)) (node (lf 9150697582724241866934) (lf 90169349013516) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483200005) (lf 3440925) (lf 91269531746326) (lf 2483200005)) (node (lf 792728653582860428) (lf 918841538447507508) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12101532530700077023300) (lf 8855247897879028072492) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047274567) (lf 882795697320525860) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 3408207) (lf 891809490490933296) (lf 918828892453707908)) (node (lf 93091568025198314593337380) (lf 1144026466477916236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 9298239976024551850036) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291503) (lf 1130534361507938372) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 153935386165268) (lf 3473789) (lf 153935386165268) (lf 153935386165268)) (node (lf 16711622839) (lf 11543363628) (lf 16711622839) (lf 16711622839)) (node (lf 16577650839) (lf 9372026969911710318676) (lf 16577650839) (lf 16577650839)) (node (lf 139104664576181) (lf 82472499068936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745419399) (lf 819744752848519196) (lf 11745419399) (lf 11745419399)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 882790748645785614) (lf 8523620447) (lf 8523620447)) (node (lf 136905641238713) (lf 8559955861018387841038) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 936831193113559062) (lf 2617319431)) (node (lf 131403519221927) (lf 900827140072210486) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 7822239238048180518958) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 1130517866820010022) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 3539287) (lf 127555697705016) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1135023667417153620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131956429430984) (lf 963870381587415094) (lf 131956429430984) (lf 131956429430984)) (node (lf 1974385) (lf 1130538759688732742) (lf 1974385) (lf 1974385))) (node (node (lf 8117414155484147122316) (lf 11543273516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 123156980039726) (lf 1548467) (lf 1548467)) (node (lf 136353804878024) (lf 1130512367248523272) (lf 136353804878024) (lf 136353804878024)) (node (lf 9298262528114529304756) (lf 882780301003620360) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15637880999) (lf 1144003926019784732) (lf 15637880999) (lf 15637880999)) (node (lf 12953559217) (lf 131955623329876) (lf 12953559217) (lf 12953559217)) (node (lf 1585320401457348688) (lf 738675560972320788) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 90169483231246) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 7305703376888051138596) (lf 13355901063)) (node (lf 62126769446957) (lf 105558351306816) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162629) (lf 9298077843139431333934) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 1130531061630828592) (lf 16175145189) (lf 16175145189))) (node (node (lf 117110136283283) (lf 3178857) (lf 127556503011396) (lf 117110136283283)) (node (lf 101717107957927) (lf 1144037461594194016) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 9150666030031676768320) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507191877809) (lf 1071984265065775208) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 352291) (lf 13690830883) (lf 352291) (lf 352291)) (node (lf 4362575925) (lf 139650057355316) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 698140415009931276) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 9003056017858387312648) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1044936280432230536) (lf 954857689941966892) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 97926681115943859833552900) (lf 138555109113976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 1071941933398343700) (lf 1876131) (lf 1876131)) (node (lf 1148555359906676926) (lf 7305649324896429572116) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 9076734914359372414996) (lf 1597579)) (node (lf 59926403915789) (lf 1080971124630487086) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 9150539909450900865052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 137998776500246) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652997285959254020) (lf 3227973) (lf 7674737338654227218470) (lf 9887652997285959254020)) (node (lf 12282388627) (lf 1144024269602144328) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 7527172400960118521908) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792233005) (lf 1130538758749208632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118209782145159) (lf 3277175) (lf 130855843250256) (lf 118209782145159)) (node (lf 4362543159) (lf 116558702215196) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 8855401037858544992332) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415253) (lf 9076437670186895654920) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99517413499013) (lf 16644595832) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564735) (lf 138551351017536) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1107970729880502284) (lf 15101305037) (lf 15101305037)) (node (lf 66528440393833) (lf 101164465455116) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 828744802056470550) (lf 10000343173)) (node (lf 1433647) (lf 963877534721294388) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 7896026213243641315372) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 90170356236324) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301723143) (lf 3293521) (lf 127555160834096) (lf 5301723143)) (node (lf 101716973740181) (lf 117660831105102) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 9150449851752004452406) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 13154607172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1269907) (lf 3383707) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 131952938975276) (lf 16711688377) (lf 16711688377)) (node (lf 15101255893) (lf 698134917183275016) (lf 15101255893) (lf 15101255893)) (node (lf 139104933028021) (lf 7674593206973476683784) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15503515783) (lf 918820090991370268) (lf 15503515783) (lf 15503515783)) (node (lf 17114325167) (lf 136353133035596) (lf 17114325167) (lf 17114325167)) (node (lf 778327) (lf 936833944174329870) (lf 778327) (lf 778327)) (node (lf 2056315) (lf 6051207674188580175886) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 127553416003606) (lf 4764852231)) (node (lf 131404458746023) (lf 963877534855512118) (lf 131404458746023) (lf 131404458746023)) (node (lf 8560226109437932765320) (lf 9297978763947629002798) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642313) (lf 1071947981182058534) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1220629) (lf 3539291) (lf 7674737355146901635140) (lf 1220629)) (node (lf 31339772796967) (lf 1008923977362178134) (lf 31339772796967) (lf 31339772796967)) (node (lf 7718232147) (lf 9298122883533751631926) (lf 7718232147) (lf 7718232147)) (node (lf 62129856913489) (lf 1044949473161969744) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 157236471513102) (lf 13087653934) (lf 157236471513102) (lf 157236471513102)) (node (lf 1564851) (lf 139649654702126) (lf 1564851) (lf 1564851)) (node (lf 761939) (lf 85221278842888) (lf 761939) (lf 761939)) (node (lf 66528440377431) (lf 7674737322161552801800) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 15637815461) (lf 878297596391964716) (lf 15637815461) (lf 15637815461)) (node (lf 565315) (lf 123159664394326) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 1130500273425743892) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054572732) (lf 9002902898769591320590) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1188989884648439812) (lf 3408183) (lf 8560118002699601379364) (lf 1188989884648439812)) (node (lf 11879702701) (lf 1080969471201927232) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947140) (lf 9298113871936450363438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712081641) (lf 1130534360165761072) (lf 16712081641) (lf 16712081641))) (node (node (lf 810733704834072708) (lf 3342697) (lf 936857581392625734) (lf 810733704834072708)) (node (lf 135802102669479) (lf 1135039058432458864) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200348022960848916) (lf 8855355999663247949896) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507124760752) (lf 16846225512) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1400995) (lf 1597518) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 12214452278) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 1130494775330652172) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 1098953083654602760) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 90068884478223274941366282) (lf 1116987276527599660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172896167502018) (lf 7527046286976412385308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 1130538756333289492) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 8560036929110215540756) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 101165002326036) (lf 1106053)) (node (lf 15772016811) (lf 810743601377476654) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 7822230220953321111580) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1130494776001740822) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3522875) (lf 8560181053094384680996) (lf 9597722763)) (node (lf 132504104607919) (lf 1144019866924638272) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724033677) (lf 9298276001523035996206) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 882806692436803640) (lf 7315742795) (lf 7315742795))) (node (node (lf 954862087519248516) (lf 3211631) (lf 9003056051943247773766) (lf 954862087519248516)) (node (lf 135801968320663) (lf 1144052854756982908) (lf 135801968320663) (lf 135801968320663)) (node (lf 14295916693) (lf 9298122893429356281928) (lf 14295916693) (lf 14295916693)) (node (lf 7852679219) (lf 2056300) (lf 7852679219) (lf 7852679219))) (node (node (lf 10773132750418740527108) (lf 14362632278) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8389107741) (lf 136351656640566) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 1130511268005314572) (lf 6510321749) (lf 6510321749)) (node (lf 140204310323415) (lf 6051198665889813790732) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 872488965) (lf 3277077) (lf 6125057705276382412822) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 1144009973803499566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 7527055302971760164908) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1130538756467507222) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093893) (lf 3211591) (lf 1044926380263669798) (lf 112710479093893)) (node (lf 31339638579237) (lf 1008918479804039244) (lf 31339638579237) (lf 31339638579237)) (node (lf 100949364644900102929465358) (lf 7822338320538517733428) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574799) (lf 936856485035114564) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117659959222406) (lf 3539321) (lf 135255500439656) (lf 117659959222406)) (node (lf 8120639541) (lf 139648446742556) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 9298239989218691383372) (lf 14430134471) (lf 14430134471)) (node (lf 68727329300533) (lf 81372987424776) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 30239724199943) (lf 17046683715) (lf 30239724199943) (lf 30239724199943)) (node (lf 4228309039) (lf 117661166649416) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1130485979371716622) (lf 14832803997) (lf 14832803997)) (node (lf 1693419988264484920) (lf 936825695555420172) (lf 1693419988264484920) (lf 1693419988264484920)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 7674728322658879438870) (lf 13221601413)) (node (lf 25841409253391) (lf 1135006073083625524) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490512009) (lf 8265060173910305767468) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 792724804284579878) (lf 16577798375) (lf 16577798375))) (node (node (lf 11678113930) (lf 3490133) (lf 8560172056890246201400) (lf 11678113930)) (node (lf 134702591025317) (lf 139651063988302) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 9371846809433940754486) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 1044943975603830854) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1279072875734867980) (lf 3539327) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1007677) (lf 100067235512366) (lf 1007677) (lf 1007677)) (node (lf 16711868617) (lf 1130485978969063432) (lf 16711868617) (lf 16711868617)) (node (lf 139104664461493) (lf 7231952413996934955016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416508069) (lf 954870333855924252) (lf 12416508069) (lf 12416508069)) (node (lf 1441187619047702584) (lf 15033172046) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 1071941932995690510) (lf 17114603743) (lf 17114603743)) (node (lf 2089211) (lf 6789140487533087719438) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 6494001601647080685604) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 1135007169977540662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15772262603) (lf 7896107279136445759534) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860028488) (lf 1130504673351368752) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5704491029) (lf 3490145) (lf 936856481880997956) (lf 5704491029)) (node (lf 30239992635415) (lf 1135024762163740739) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 7896125303430559924288) (lf 14295916691) (lf 14295916691)) (node (lf 62129722499121) (lf 1130537660848177232) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15033958556) (lf 12885426211) (lf 15033958556) (lf 15033958556)) (node (lf 1466523) (lf 12080234548) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 66528440279127) (lf 8560226073697495678984) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 15637881009) (lf 864785697394393132) (lf 15637881009) (lf 15637881009)) (node (lf 1630403) (lf 131956428636256) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 891797948303196180) (lf 876647) (lf 876647)) (node (lf 14093884496544902398014) (lf 9003056021156922195982) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 107762072190996) (lf 1597573)) (node (lf 59926672416811) (lf 900827139535339566) (lf 59926672416811) (lf 59926672416811)) (node (lf 98531217785703672605851654) (lf 819740899323330588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1130511268676403222) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3440961) (lf 1044925280752042020) (lf 13624500363)) (node (lf 16174817457) (lf 963880284506996808) (lf 16174817457) (lf 16174817457)) (node (lf 936861435992506508) (lf 7896026217641687826484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772246187) (lf 1130517868027969592) (lf 15772246187) (lf 15772246187))) (node (node (lf 450583) (lf 3408241) (lf 135253218738246) (lf 450583)) (node (lf 9076626847213796245654) (lf 95667980976156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443416725) (lf 1135019264605536332) (lf 16443416725) (lf 16443416725)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044026257412) (lf 15033172035) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980123837) (lf 112163071557696) (lf 16980123837) (lf 16980123837)) (node (lf 6241820749) (lf 1130517865075179532) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968363734) (lf 6789077436038792790028) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 8560027923010472411158) (lf 1409392645)) (node (lf 97318390243469) (lf 900818892459933748) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 9371729710346070769708) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 792723704772952100) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3162443) (lf 8781532981377116962864) (lf 918828891447050372)) (node (lf 64325255864357) (lf 1117004870861127756) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438324271) (lf 107762542280772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825393673) (lf 3391869) (lf 3825393673) (lf 3825393673)) (node (lf 136901614297269) (lf 105564659515436) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038103) (lf 1080980466318344270) (lf 14967038103) (lf 14967038103)) (node (lf 136905641320661) (lf 7674521149379438624776) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10847144912192639614982) (lf 783715955829489692) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8523341871) (lf 138551887888456) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 792718756098211854) (lf 1826911) (lf 1826911)) (node (lf 16712130793) (lf 127552744914956) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 1105927) (lf 3260709) (lf 8560181045397803286550) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 1144021519816441908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912455598217) (lf 9150666019036560490540) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422740499) (lf 3424599) (lf 108863999754296) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 1117009268907638868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 9150503894947532996662) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144046262788374702) (lf 1071965573368102982) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14832345237) (lf 10469531676) (lf 14832345237) (lf 14832345237)) (node (lf 417835) (lf 11677581358) (lf 417835) (lf 417835)) (node (lf 16711950537) (lf 882790748243132424) (lf 16711950537) (lf 16711950537)) (node (lf 9298276040563618513076) (lf 7305793433487435923464) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11879637129) (lf 1116999920441557020) (lf 11879637129) (lf 11879637129)) (node (lf 12953575609) (lf 17046683726) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 16845488142) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 8781388847497343172622) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 35737416622125) (lf 900825483422752832) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388921925) (lf 918829986730311726) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257865) (lf 1130512369932877872) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840616371454885892) (lf 3260771) (lf 114362363281476) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 1117015865977405536) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 9371864829330008408128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312604388730732592) (lf 16846028880) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1335331) (lf 13422362659) (lf 1335331) (lf 1335331)) (node (lf 2056347) (lf 131953475846196) (lf 2056347) (lf 2056347)) (node (lf 1810587) (lf 698139315498287116) (lf 1810587) (lf 1810587)) (node (lf 69826975031351) (lf 9076734907762302648328) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1044936280432230564) (lf 918841537910636588) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 46734412161093) (lf 136355548954736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1044920335634071572) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678942) (lf 7674521155976508391444) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 8560226080294565445652) (lf 1597575)) (node (lf 26941055082509) (lf 954858789453594670) (lf 26941055082509) (lf 26941055082509)) (node (lf 963880284776317062) (lf 7896125283639350624284) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693637) (lf 1130517865746268182) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 3547567) (lf 828753598149492774) (lf 42333143932939)) (node (lf 12282405043) (lf 1135017068199903304) (lf 12282405043) (lf 12282405043)) (node (lf 44535523139599) (lf 9150449850652492824628) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930605) (lf 1130534360702631992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691175943) (lf 3309941) (lf 127557308317776) (lf 3691175943)) (node (lf 35737953558581) (lf 109961632350236) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003847) (lf 9150539935839179931724) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 630578721870413832) (lf 2007157) (lf 2007157))) (node (node (lf 12148056197) (lf 16107724912) (lf 12148056197) (lf 12148056197)) (node (lf 12684992669) (lf 123158187999296) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 1071941932861472780) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957162926262) (lf 7305703363693911605260) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630683653) (lf 3473693) (lf 6789194535126662774806) (lf 4630683653)) (node (lf 846773498580123788) (lf 954862087988478004) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12101532530700077006856) (lf 9297969755648862617644) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274535) (lf 891802896575283236) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3457359) (lf 108863462883376) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 1144026468625399884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 9372062981116543303732) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438094895) (lf 1098986071620747332) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 153935386165256) (lf 3506557) (lf 153935386165256) (lf 153935386165256)) (node (lf 12953526453) (lf 116559775957036) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 9372081013107238862932) (lf 122609976533143) (lf 122609976533143)) (node (lf 134706483601589) (lf 738665112927502344) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 15503581351) (lf 878301993364799516) (lf 15503581351) (lf 15503581351)) (node (lf 17114341567) (lf 117661435084876) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 1130511268139532302) (lf 794719) (lf 794719)) (node (lf 16712114361) (lf 9002677718788222386190) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9002947939163911618582) (lf 4764803079)) (node (lf 131403519221903) (lf 918834390481076278) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638077641) (lf 7896026214343152943150) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 1130531060959739942) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161207443) (lf 3359067) (lf 12348915768) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 1144030864524427348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1116992771199713334) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 13288824902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 157234323701774) (lf 13087637548) (lf 157234323701774) (lf 157234323701774)) (node (lf 1548459) (lf 131953073193006) (lf 1548459) (lf 1548459)) (node (lf 136354475983048) (lf 936833943771676680) (lf 136354475983048) (lf 136354475983048)) (node (lf 9298276040562678857908) (lf 9002893888271801679880) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15637733513) (lf 1144000075715338268) (lf 15637733513) (lf 15637733513)) (node (lf 12953526449) (lf 136353669906516) (lf 12953526449) (lf 12953526449)) (node (lf 193520556818512) (lf 1130493676355878932) (lf 193520556818512) (lf 193520556818512)) (node (lf 114852565098911132447113276) (lf 96766553096206) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8560081973902582349860) (lf 13356032135)) (node (lf 11216124835161333678124) (lf 954868679756505152) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 44535388872717) (lf 1116988373153202222) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 96767426002992) (lf 16712016101) (lf 16712016101))) (node (node (lf 99516339626117) (lf 3211625) (lf 13154222148) (lf 99516339626117)) (node (lf 135802102669491) (lf 1144037459110920259) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995510293) (lf 9372026958916594040896) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124957392) (lf 1130534363923857512) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 417827) (lf 13690830915) (lf 417827) (lf 417827)) (node (lf 4362575917) (lf 105565330604086) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 1130485979237498892) (lf 1826971) (lf 1826971)) (node (lf 136905775538359) (lf 9076842994153359736840) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936280432214152) (lf 1008900885470511148) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747322053) (lf 139654620758136) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 1130534358286712852) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 8560027921910960783380) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 114359142055956) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1116988376039227438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1646665) (lf 9298113862040845713436) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1071941933532561430) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270128132100) (lf 3260741) (lf 8560181054193896308774) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 112163272900684) (lf 16308953267) (lf 16308953267)) (node (lf 43435743043599) (lf 900818886755680308) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630630988) (lf 12349300792) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 100065692762246) (lf 3342711) (lf 134154378182736) (lf 100065692762246)) (node (lf 66524816023607) (lf 117658213859356) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104422856248672278) (lf 9150548943038434689100) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329415221) (lf 78074452492296) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 125906229502117) (lf 16912769148) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 139650862661696) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 1130538755796418572) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393785) (lf 7674728317161321299980) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074084997) (lf 3408159) (lf 9002839852772854530070) (lf 11074084997)) (node (lf 26941189349415) (lf 1008905283517022260) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399367) (lf 7527172396562072010796) (lf 14027399367) (lf 14027399367)) (node (lf 7986798663) (lf 1071946881670430756) (lf 7986798663) (lf 7986798663))) (node (node (lf 5301985295) (lf 3293523) (lf 11812044848) (lf 5301985295)) (node (lf 99517816152213) (lf 136350381572174) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396644407632502292552) (lf 7896107283534492270646) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 140203907735783) (lf 13154345028) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 1116998273120780468) (lf 136350985551916) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14430150857) (lf 698136016694919176) (lf 14430150857) (lf 14430150857)) (node (lf 136905641205973) (lf 747672312182259720) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 100617059360903) (lf 918841536836894748) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144019871287656622) (lf 138552156323916) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 8523604047) (lf 1130517865209397262) (lf 8523604047) (lf 8523604047)) (node (lf 1024123) (lf 7305586271203111387150) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 10067214358) (lf 2617434119)) (node (lf 131403384938639) (lf 1008906383028650038) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 1130534359494672422) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1946329107) (lf 3318163) (lf 8560181070686570725444) (lf 1946329107)) (node (lf 31339772796951) (lf 1117010366271782998) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839151123) (lf 9371909859828724056118) (lf 5839151123) (lf 5839151123)) (node (lf 62129856913457) (lf 138002668814416) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1288081174635397134) (lf 12080930868) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1564843) (lf 100067638165556) (lf 1564843) (lf 1564843)) (node (lf 761931) (lf 137997836976136) (lf 761931) (lf 761931)) (node (lf 66528440377399) (lf 8560181037701221892104) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 12416491657) (lf 810742501865848876) (lf 12416491657) (lf 12416491657)) (node (lf 581699) (lf 131955757547606) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 828747553519894548) (lf 1843421) (lf 1843421)) (node (lf 139104999932092) (lf 108861181181966) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 13490004103) (lf 3424567) (lf 101166076067876) (lf 13490004103)) (node (lf 106114751783085) (lf 1116998271643877440) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947084) (lf 9371900848231422787630) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 1130537658700693552) (lf 16175145161) (lf 16175145161))) (node (node (lf 954848892909928580) (lf 3391851) (lf 8781587036667273412678) (lf 954848892909928580)) (node (lf 135802102669463) (lf 1135039060579942512) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544308438262509879316) (lf 9298077857433082495048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367650955440) (lf 130852286480492) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1466531) (lf 14228414548) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 792718755963994124) (lf 2056395) (lf 2056395)) (node (lf 136905775308983) (lf 9127690248) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745468587) (lf 1135001675037114412) (lf 11745468587) (lf 11745468587)) (node (lf 7822338331541218279556) (lf 8855220867485170778140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 10403086356) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 91269397528596) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p32527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2172954c57309154a9e30686628a5f19343cc85ff0da514ae297852b0b054a963319259254748c447a52a1848606b294fcbcb17de1a9c5fb51c180ee470294ec70b0c4e182294dc6270a1648ea475c3e511d54a66021814b24cd4a5e175928891fb222447e865ea52b18fc28c84109033237c40c43118ca601ac20d430f861e0d74188479780761e5a911c17124454a260b99288a52705cc17181af248e1992948c8591047246c411528f8a66106a946c00b000e047a945c00702414a2631b805f035d10561f3841485b301c420c42d585b20d5416a5287a286056a942c5310829049e2b6856707761fca091c1270026048a941c77b23ed30761d185b724291d5e394872318391d463ab85f10ea14a06263859d092949fe49a886592262192679c7230e4a33ca93ec6350cc549ee31581a2a4f31c2c3a742f98c4e1d3a17bc2f905ee0dc293bc3b9061149d60688120a4e7222447e418b82e200c410e818aa4e30344081526f81f60b4a3cbc087015d1e4e3c985f90f2d070e0bd86550385483e1da920ea4db251c443c351112e221a935c2f1128221fe492887ea4d31f1c8bb5267810e02b2272c4e50e29499604380c4a4c705f41008022a4c30b8c0d7525f847a1b3292ec0150c11496e321925987be103a92bc3df00c6104292ac84f122b242c48a5253852e0dc2928c04b01fd493e0bd86510c1149369268b730e422da2926c7230e4a2f62425c07d1096492e495881490e3246c43852498cc206b4923c6d111e922f646f88bca48b24a443648b9a46222e2921c1ff04c1490674d82ad1bf548fe27d923d9266231649288c4a4770f942298041080548e630487c90e1e160a91bc4510d0532ee1908329197524be0b8919d031d201e497880711c6174a491c9330f4a20264048922a46b0f741f85233909248c649488a4a45f05c40c547d18f7e1f42916c067010148ae32286828e1b1f24386522987ba184421683f0a44f1b34912c1ff06e11c363868582a4470ab4309803503191f763a487dc816b034407f40b18162002405a5215a42a174a910c7c70b921e2c3f9521f8fe20bf4134521d8752043c0ad521b875a02fc0ae51e78cf6132438047458742479a399c7450e66182290cc3850d3a1f5290bc5d5242b0f24909c8e711d2224a3efc7c7071e167c3ef52118b8e4832907c1ff04fe099a8a7c5950d2a453a906c7c7076e1fd2905c51f2413468442041078b521f7a080c1010016041a903c04b07fd481600c80130189480e345846a883b01d420e45718f8e1dcc3f985710e2948062ea87e923ff4504470482d924a20b220ec3e70a72194c20e51fd8c460ff28fdc6df0c6219928fcc6130315473e1f391cea3ef0eec3f851f58a62106a8f9c38d02c947c60908019018947be14f8370a3db168c24851eb852e0c2a8f4c04b0205479e1bd83c8a3cb24a447a51e381a204923fbc7c70fed105e1f38416922f0f940bc804d0045200640089169b8f37246e38582a3c3475c47b51df8c56013420051dd91be22828edc11f23b3006406151d79256212a8eac70b0f29105e299843f082d474e22091d18c9247228e7c533087e106a8e6c0d306e1468e068885380920b340814805900a214a048c13f012120f68d1883ca3970f9c20b51c987ce10628e0c3e7238146ee8dd883ca38f1a8c13351c59016210a3e7c7bf0f9d470e0628019023d470632b8418a37f05ec0e140d581aa047a8dec0d1023d46ee49e88e081e703e40798022a37305040b251b787ce10728dad1a50ba946ce1f38657083912362ce84c7091946c62718512a35f227440fc91b103d22ce49e88b2904f242c41349039236240a8d6c70b0e9946ae2cf839523531f143ef51a79256226a465c93d119522de41988e29017202c45b48639262218a8d2d14d11c5468e49e892c91a723a446951a19012233a8cfc28307b1467645088df10a1466e1c591748fe31f1c3f85199913624ac47b5197827e03128cac2731695464e39183810fa5243648686eca32321dc4928932a31f1934364518d83fe098a8c5c6470d0546260ff81950465461e2f68790a30b17e42ff86c8a30717b42f786c8a303203449b517f812645d249dc64d0f21243649d893d121945f68b18697126a1bb4488c80b1221458e1c19162a2f74504496517186fe45c28bcc31306ca09aa8bbc17d02fe0dc28bac1ff046d44e63e086a7227145ce8ad8baaa2a31efc8a84811902221ec17851718f7e166439187d2a2df455c1e3516d911a20ce4988832a2d706441c8823098870dec1bb8c4290eb24c443a516987d20fac2c1516789b213fa8b2c4d90a3d458e2cc86970fa9458614b915f83fe0e441b8515d8b3205128adc275166145663df83250e460f143e89157a29a22328aac0bf1745454e40888cb0a3d45462cc87d291d7189c201489590921b4649488548d9f44d41e540c98d9e17dc36840c7818e0044064480f901e22523fdc7fb11d617aa434c91310d1453e37687d5121f243c8a6c931125d452e0ae91499116451e49e883ca28b05748a1c945108b23a44225141927a24ea89fc093046d44f61c88232a27717ac47a892911d544e61d285bf0fd244de1e49135927624f4445480d901a20e21e6c4b50b6617521e5c3cd06820f2a899c58d06f205122ecc4670915175e2ec855b0bad44c618e839f079544be348836b0b05) (ReplayFast.packedGroup 6 0x14349578103029a0a5c16852eb82222e027c9cf93084e3e428edc24123b54a4e32188e710ba22a40888412a05301040358080a04f409c02d902d252640a2411c2e1256d1eae32387ab25d500164118004a64722ec44e466784ea44e2332c6670bca1992990c51111d54c7e03591caa2c71e848b1531d80d645f298dc469012138e671b8e390b0540be8178427205945e61dc9178a6330d9418953178ffe21727e5c067245a002c0904fc99f9610847e45083a106421c2169080a62b451c0ad53138c6a496297ec05b25f94c3631b81ac917b22f447d530b8c22198297bc64f083541ee83e842720f54b8e7e684271f954b7e3ce865ea46f48dc96ad075084e41da968cfcd085a3f22261c8b909854ade92d929da5564afa94ac4772451420e213842121054a4e32182412387470c92d52918c1e1e8c33352378dd21b9c847522b8cee1ebc3d987150c11487e98886430482470a90cd1850f1d47e68c1922aa3b7030494881aca38722ac42f81aca32741d437490869fef0b6c0914ff59fee109c7fa51898cae106a8bec6490835458e31b9292a29f1efc8a7512f8776487a49ec7bf22f9103e31b840e9263183497b49298c6e4c32492c63b256d247603691da923701b48e149138f9644ba485c3e5261523fe17192de91e71b6c96a48f187ca4a72477c06325a123a61ef929491cf018c97148df82e247e246ec7bf24311f763e287dc91b7188c91b47d78f7e1f5a0c4c1710311063e0b8818e830f05c40c3418d82e206321fac3dd07e906c60b981b0835305cc0d4441187be10420d6c173035906ae0b981aa8fcb1f043f247eb8f821faa3f3c7c10fcd236613e918891af1efc8b148978f7e464a3e9c7bf0fa5104e1ef84128fab1efc3ea47e98f821fa2423c897108d20ee44b883a918f23a4473488991d2231a417c8e9105d0a56444829490072224401481b9112206a270c8df09c11ffe46f87fe9153237c454482591be2092410c8df104122c648988b0915b244c4564877924a21da344c9310d111ff649887fc86a324c41a84861927a218243dc93d10f522fe485891c9177246c45d4465925211923fcc9290ff11a2647f86888bd723cc2f548af91e217aa441c8ef0bd5159646e856490e7236c2b2486191ae15923fec8d90ac9138645f84e088cb22bc232435191060d4214ac873052907f643081fc800b1ff400247f98ff200123ffc7ff0009200e4018004a623190c031849b24b14c3e3278414a5d3017497452bf80c64afa188c3e706210b661f382d8a4f705e493d44e58f9213920c5c6190315496e031925aa4070fa490141078f8a041a90dc5c12435481e1f29206882f01d420b51fd87ca47f28e7c075239d036e09e80da8e2b1f2438a420982fa08223f7c7c70fdd1fce3e387f28feb1f1c3fa446b87d211aa0aac13b02a9068e0bc81a287ff0f941ff440587ca1012348c7cb0d211f6e3e287da8fb31f143ec441b87ce106a151c17f054513be1f584ee8fc31f143f05151870e4542200c3e508010ff61f283fc920f194c4835221877648828efc3e523bd4c2e2438400a5930d941af830a84771b5436441af8c6e05cc98581ae846b08d41ab823aa49301ac8e451e5803202aa8b0c447125701ac467c64f2391229622383e70a620c4242ac63510aa479493e48858772458241cc83906a223a4442485f9112217a42ac17307be215445281af2592104244dc515024913de234849089e70194040440f82e6090c36f924887e7491c33043f1806e0f7c42b885f1256222444d88ab07e20fcc208840f09ee13cc2dc84610aca233c28f530d8f424984985d2470cc547c603391f0a6134a8c33051d58f5a475265fc2e50a3232fa942c6532509230e49888c2a60f05cc12481aca60b0f741f952ef8f6e4bba981c173035d4b5e0b9863725ad4ade0b992e904924ada950c17325414c062868554a5ff146c2b288cf919e249446d52fd8c6e4aea97dc6110c621b7c33051b380ee46ca939c81b24e6198297cd27310354bde3728660a51f01d4947490787ce01d429c841a91db1a1435c85eb120e24ac47652df80aa19043cf92dea40316d490052f582824bce1e08162920324ac48052f18c3613e439649099236242296ac21b0c2e11ec96a52d982e64b62977c50b0aa94af631192bca5db217c396888912314af628692bc910324f44408350a57705cc95d52eb8e161e3a974c63b09464962973c5ff0d994b961ca82cea5c70b8495f52e1807a020220cc3e70c92112420c52dfa4c21c1448fc771123e217a96ec77f061d100e1f28402a5b717bc36652d9835a09ec922d24510a900ee01d8080a5af0b840d742ff8a6a0bfc091526182e6498296ac6850d414b4e0a58162a51f19241f3928e8a13177c2848558a51f111494752d187be0bac94a92bf25574aac45444898912120c2c151f587ce191c22291f4a59f052c02180ac923f222448f48a1925623b42f5480190022282966c17300aa49863209260a5970f7401683f2a5931454963c2db02494af61f292bca58b20cc41f52c3840e0dc2925d24b11354b060b9864105d606ba95ec04b25794afe0b98643035d4af62288402a57709040d652b9847a032a95bc8a9255606b295ac14b008602d247ec8fd10bd4ace00380170c4e142c20152b182964abe00380130a1a03fa956c7930f2a193490852ab91be)) (q (ReplayFast.packedGroup 6 0x16543ea53cf8f821d94149926d0fcd1c3e38784eea6fb09c49be53358e224cd29e6c7632797248c8a853c98f4a4da43f351c7816e471a435c73d05a10936435824ca78f1dec3f9486b908a21aa3f2c6a90fc94f1631487e0a6bb16d49ae53c383f609c411153c18d3a16543eb53bf873646a21a7c59511b90ad61a7820d05694ef633e81f688ff118423f53bb8e7a1f82486c3a50d4e16fc48653b9918a13fa9dbc3a5271716ec9c553b5874a1f9a9c7c5bf271d4dae49c936aa7670e0439487d2a7630e648d453af87324e529d6c5c107624e3a9d5c191059d4ea635487e8a74f0a5c16953a58ae612429d1c75902120c3a9d0c5c326bd4d5e2c887a526ae1f4a9cfd1570fa94e762bc8490a737118423e5399834a0bba8c8c38123221f4a9cbc87f10814e562cf91a8a72745043f4539190762322493c80f124d4e3e35387e8a71b45343e9538b8ec61f9a9c4c5c1017e057a9c3c19105a14e1639287a4a7071c5c169538188c2129a9bfc06f00454df6354890d921a1fa29bdd1c5094d4d963e0876f05264d928a2c3b1228a1f9a9bcc65308294dde35b87e8a6eb03940a25191a3220ada9b9d14d112d4dc616b836504654dbe1af8232a6db164439087d2a6d71c848a85369901225029b3c8c509f54d9693687eaa6c71dbc3f35361822a0bc29afc3ab26bb1d943f3535b855222020a4c37d0b1e026c0768148a6b306941315357901224ca9aac8b1106d234e4698944a6a724cc40487a8a6a311ac2c1534f926a22c423f534d8a1e1d42819c1090eb20c3279dc1b304c13cb603a91ca9e5340cc796806300c23ca2796d0331e76017c796503380a6015402b9032a697190c0d6534990964a9299ac0d30545476699a8370825301b48ec812884bf097c06553478b8e1fca9a2c071119d3ef627c8fbc87e30b6c1f89302a68718ac225890aa6830a940c652e78bf24b9a997c62b265d46de29991b6a67f2064999533d808e0ffa47ec43911f914de29b91b6a677184c95252038c560134202408b8116480a99cc635085600ac309932ca66f08241b853358d1a0822451c6130c621b7c45192a4a667009c028807ca66314cc21c9188a65f0134201532da4e601f2995c52d0a4e160a994c50d240d4ade31886dd09324ada993c623089a242a990c04b2641242e023890aa54318f49505325808602aa984c2af26114c7630f92348883192422053098c3a0632975c4670d214b8e14b830ca5b301b406152d780da4992220c44105b14b5637484270cc14b463fc881d013d4b1e28a85e30aad4ade9849258a55f48d48cc8660a54b00c410b922ea52b00dc156818ca527017c1709302a51314cc98f5237918a21ca90fc29707720c3290cc5ed2391476e1c891749147475c47b8660900b228c402818ca3ab018c32192a0a35f052c0b25193807e0202843c35f046d125693687e4883301ac20c448f891e15ac24a502d8da23f5495f8019258d409e3218063048612648e14fd58c86018c36892b90359112632a830723a90c467ea844903ae0c427fac3b307b13f362e987fd11c50c468468311083e3fd481684532122017424d863524b248c447a90270dd23f3283bc297059d09ee18e827a9feb3fd41885073840e1822816c1cf08913f3683b90730c6a49647e69231205914462888404a10718d430892a481131a340448208a103193490c507d8c2e020c019821b013e46bc91a507b8b9a059a838c475245141be1dd8370a0db17340b24cd5821e3352835c59f0fb1419e2e6816a9fef20cc8994fd380ce49d2411c64f236d130602f92d688930c4420f84c1089207a48388fd5211a41e4411908a89831304848482380b6487a260cfd5211a0c4441184c1083e01642238fd320ce41b4374849b20d53f4e188841f211a18dc83c92fd0dd2217436888a911ea4c447e944c19faa42341888823088e107c2608ff720ce41b4374849b00ba41ae31a9259246223d4985845320d53fde20f908d0c6e3fdc24d919320ea4bf422986d1210240b647a930a9fef423402d8ff70c6e107c98192b70da2464c47a8fd388a64c2c8404fcd8dd241e2411c311083e42340f28fd3205a3f34837907d1046111c84348238936208a817c14b020140b67ea8fd30622423483881e520fe016420f92d710ba22a49888ff5888e422a7e9cfd520620c4420f8fd320e24abc02d908d1fea3fdc9815027a61642127fac85d11524c448454fd3888e0c427e7c59d091503d607a80da9f93183c3d186629f8f00cc94a4fc587660f641aa83089f7b186c9824fb3822a104247ec50d08051306816849b204d0c461888fcb206204445d34311a11a13041888fc500d246240eb92e286233f2c2608fbd211a0c4498e8fc9257a3ecc0f5812d1f8d0c469718fcd25a201ac18892f70c6e4a6c7e98fcf1fa20bac3ce86dd0c1e23f494444c18982075c26080692312423484584272121001600280c09f27188c20044c1a0e213040f5907f211a4c7c845849b1f9640c402c92932115130698f908d20f63f2c8178ff503ca016496a8241255e06b442c88bb10e2420c02080810022476c0418f93246e4b6413c83c1041602bc23680bb02d6173426051dba55e476c24d908aa55f18dc3219086a0f741b4213906e9feb423498f9083253601047e5808120f640bc17090831fea4abc9754ff5a0f604b47fa52af8026) (ReplayFast.packedGroup 6 0x35bc0958d7484ef0d641b58237089e129c2208d7f11e635e430c86db004a04ec917884d10e222d46b6824525e609da479c56f0b02113c020849306b20dac11b84a708821b6c6bf813f120a062c426890310e223cc4f680c31b6927b61228278920b010409f8e3508f6309c12286b9818636a2220cd7f1c7e18646cb80250b0215bc0c5884d10a2207c8ee84410082012c6b08df5120a124477084790d71241609e813b026204ac74a8e1f0bc6047c19881668d7316042bb856f0afa04fc613809f0172032c6e344419b2e00942c0813b0ade124c759847b184e2ff491a83f50882358401e80e71be911062c085770ade15f4212842f0862027c7678ee11dea02e42208dc6894f113c1ac836b046e160409e813b0ade04fc48b80490926129c7598d971bea11ec10d8bfd032e039461944a78ade160409f813d122e124c227835906d608dc36d8049007e04fc09e8917004a065c253821b0d72353c6f189051c9a2426121863d00aa09e492281ac920b04fc09e8917038e04c474346b9843604ec23d861711e6309c5fe8c33120a090c8ee923507ea03b46ec8d41039610c46f744a78db61a14024803f1a7a35bc25394171af5129e09f82430c7a01540d6885912121ae40658d6d094612746c4812b1b1a105c6ba444f86b20dac11b813d06c204fc253844f02f2060448b8fc700460f9c4f68a130436507c6cb8d851b1235eca0e82630db6090c6c88a1d03c619fc69e8425141d284e1f3856f0b02124c1b5813b06c2364c77f8eaf1d9634ec1318e590486284c04d89b09a7718ec01981c903963574778842500ae01f436f92f9261527b61ac836b046e113c09f813d02f236aa227c4a706b20dac11b813d06c204fc2278d3b1afe27b4131817b1b57255c01149ed9afe04fca0d89ed1dfe09140618dc493db506c09f80cb027a04fc4f6817b00460f9495c4d7f9afe50646c94d3b889e129c1ac836b046e160409e83610ade04fc24983e5004605ec13188b513da506c6bf8d3b1b2535fe10b821b1c7927b64f68245048239724f6c5810aee15bc2be8dab0486371a45ac13f0195113e253835906d608dc2c0813d06c215bc09f8e771afe39ec717844f043a124c1f2802302f6098c723941b0492032c6d744a786b20dac11b8581027a15bc09f84a71cee35fc7e38e2f043a113c24983e5004605ec2fe8e47116a062c73688490c86018c36881ad047a032c4f880bf1b5d113e717821d027a04fc4f6847908f639c473483e5004605ec2fa844f08013f1e6bf8e770b0204f42b7813f02f2245c01184931cd211ec4bc4d3b9af635b46bc82410432506a253c4a706b20dac11b9423027a04fc69d8219043635e40bc8023043604fc09e82191af2245c2b78581092635ec1b58361232e09846b68fc704821a745094fc79af60dac1ac83610ade09846b682412352289269dc35906d608dca1184a71a7615bc2c08493232e3f1aa12c3a3078d27b609e813f13da27bc011540da81a11e423a8d84a81b363423d8ea69f8f0dac09e8361027e0984a0d92b9004627c47e389eca57327cc4f78fc7817e36d423d8d6c9a770d641b58237027e04f41f2802313e20d848cb940d283602fc6e644a7827a04fc6c984a7004605e471e821706b20dac11b8952889f113422781f0916b472421e843b03e1129e1ac836b046e508c72c8d930d4604fc1f283e71d5e3b2c019864300c6129c71e82170c3e48bc45a8848894f39641f38ecb00c6190c1f28eaf006604fc2538ef103c63574212807d102622d636892bb2571129e72c83e71d96018c32183e51d5e00cc69d836b02760d842118611284a47744549305246a3f1c92c84110b1e11cc26c85b90ffa22d425380b7048209844d8809b13b950960318643027e217497e92b9835a4ae46e25423827a04fc0bd80231e0a507c2b7858107ca124c10c89ef1b420f94a10c47b1d79507e1f383e5283e086c4ab541f827a04ec6c28d891af2185c0e381c90396360469e8d91005a10c437286350cc223dc8d3930509e204c407f8d6ea83b365c6c9860d06b20dac11b8d7f027a0d8409f8d7b04c6090ca0d82191af205e448b80231b0a0f9c6c480630846103aa0dc13d027e27744ed8022a83308646bc5417807e012469e8d6f0262071c6c05415822205623eec5a5072a1f72a09c09b028d501625685890136051c9aa9404a82321fc447540f8f961a2c2c1540d82fa05ec130540b8b1a4dd29f8c2cd27e150261028266a80f0f941f4848aa80b162423f47358e6a1d1c30454038b6a4d748ff85d2a80317e42f68752a6bb0eac9ae53ffa376175a1a2c15d044f46ec2e94221844e0d1411053f7850a4fda7b3d0e51ece109487d53fd885e10b47bc53fba1de3d6c21990f4a7f3169c39d93f4a7ef06cc132523d8b221ca43eb923d22cd4fd61cd87e0a7e7022c2c153bf8b5a4efa9f6c37704de4fb29f8c629034511be2b1846f09f94fbe1de87798ef209a62e487f284cb09a41af826491bb16248da88dca7db07ec11153eb89b221829f1c6c327c54fa69648262a70b1f9c9b49384a7cf09d434c890d895e24329c2c32527094f962e393e3877a1fd29f0c58b112d4f7e27580daa7bb026c7d853db871e46a29ecc90723120c2a9dcd3b912654f5e35493d58762170c3f453d38b9248329c1c0dd27054f061c181490e5220ec49c93c0a7a3))) (q (q (ReplayFast.packedGroup 6 0x36a62518ec29b3b01bc9324d9b802e49726cbd235233a48ba6c9c643238536466c88425085e3b0a6c8cea308523a9a6c4c61f2529361607480e7162136060bc8045004535fe36892311f664afa6bdc611246935e68da87d493db3b744f68ec69aeb19343664d6f807a03fa6b6cb2b01362d9226dc62709b5358644a922e9abb0dac1ac813b027e02b405880450465212e30f8039109648ba6a9c257018d35262c0813b0ade04fc05880ab008e122a6a0c5c302b934fe99192349a7b18343304d3b8b320e1c3ea4d39a436312e8a483c6988f15f424e849b1d9d15f62c085770ade15f46de8dc7093236e2622c13b02c530ee2e193a12286487261cd33b094f129c13c4c23a2aa2d2a50ac4a314292ff6213842d1d452fee074923c942710f49a249ed88423aaa4f5cba1162e026c5984913804e01f2484c13b02cd136e22584da919f233c4848b2f04e22e62484c26f04e62cf2482c13b02c9233e5ab8b2904ea2d2245ac32f05a5207644a81ac902f01249f846b98c8a1b22343c09b1651136e28583fc88cb015c99c444f80c6103a220c05500f910ee02b841084ef04f409d804901fd032e39d87e0813f0b8c51540039d06000c78240258106027a001c35906d608dc22780031b42086c2c0856f04ee00942488d5708f22cca04ec4211aa50096001835906d608dc22780cb04ee34e46d0821b004a160409d856f095202741f683dd0c2e11ec24989eb17fa178c8cb8c471a7e16dc2c685d101061ae4470809f083e207440f88cf113a354c1fa843b0ff2136c4308687093e119204ec35906d608dc22780cb000609dc6d0821b004a11046a781710096062c22588cf1aa60f7c21d91971a7e020c04e443b827e01740628d3e813b02746a042779b4216042b78041092609dc0cbc13b032d09de020821b281a2cca0cbc5e302c9000e6d080cb089e00941ac836b046e000c0cb8277087611348cb8dc0889b015c372860d085618d4996443b80ae0f7c10d8025010610ec2268eab009a012c71d8def02e2062c04ec849109a1fe440f80df0139113621286b888771b94306842b0c6a49cc9994277804a097c10d8ec70dca10ec42b886f04f208f413b804b1bce22d46dc92fd1ca204ac0988651237e384417d8e8a84ef16042b7849304ee3a8a21dc60d0b0204f42bb856f0afa04fc8d391d7031638e448b8ea306cf11ec218923484bf193c21f91c8832f000c10d844f06b20dac11b85810ade12444848479281a3b7402686e5211a05c499d8849109a21c413c823d116a36f402888168007086c065844f004a0d641b582370b0204ec2b78367032e06040b88619254a2124226825f0922000c1ef8057269210942148ea71dca012c16b8deb05662fec619809701be1fe2001c5810ade124430c92a5109a207c4248171043600941ac836b046e10ec20f8003102f009409d8b33161a255423c940d012e012c3fc80df1bd5000e0018051013e11e440b443b8c324a944288819109a207c10d93492666000c04f8479281a36f4761843b2689097e0cb8619254a214440c80cb089e009409f91d3120a4d24999805700aa36e412f8e50920b0d64226821b06d608dc76b84250de219144828eb70096236c6fc87b902623a62482c6f10c8a24143dc88db1d7924162b783590fc206042c0836705a23a7c09882af120a30cc249804b1bfd113630c92a5109a207c322821b004a1884226809f00064d2420f89090de21ecc341490984360d641b582370b0215bc2488b32889b186401284792842242420f844d08764d2402b8ec2921311b428591fc902f36f49a28ec2832f032c10d844f06b20dac11b8581027a15bc09f88171c86245c0248625032e07842498909122611ec74381311bc5244e1ac856f235204ec5fe8c3301ca30cc1b083671bbe1ecc624874f06361c2c1858c3a921315bc2c0849306b204ec2be87e10a2624246198bfd1896311439480ed1bf1242623d940d1d0e3adc6f186f10562241661a8695186d23ce91a924b00f9205e0e58e428d7311ec83e44a7a3ae21ba220c441009a01046a444419a9e00fc71a427788f62cca065c36b06c2032c8cb82668197113c1ac836b046e129c6bf84410db609dc0658d490d72242471646b9894e09dc0658d4906b20dac11b844f08821b6c6bf8025027e23cc8df890503aa38c4489881710e227b435c49e18b6e0d12489c0250b0215dc2b7857d122601f402b80531c724a3c7014913826204bc6ea8e0300964a3c71a84251c6d241601286db1a9223cc0fb8e3b05f6380c029890500fa10c40958e3500963752482c6310c1a1b6c2c085770ade15f440b881910e223ec4f686611b52107c21582d91c7123ce31786570c9638dc71d80570c1a10ac99646b5a5f201f2065c6b506b20dac11b844f094e11046bf86db0316213443889ed027e032c6e646b584ee0d641b58237089e129c2208d7f0ade15dc2c0857d122600946bc8d3d0c3248bc42486d10d6a35ec381c05525411ad634286db1af21864012922f23ae23dc4248171001a003c1ac836711e6364432581d5237e360435a8d8507ba24143fd87030c12188433a8d9b05a20abc61a49058c7218ec6ce91f51b111ad66c08d7902e20034007835906ce012c3118d6f059e1824156870313c2308c3fd86390d6a36743c18c3891e718c43308431085636146c4804b2662) (ReplayFast.packedGroup 6 0x45046a082e9016e22040fc8266a92f0ed41c483d885d30eac2e18e6905d2056aa4ac67909a94a563e49294a9270e549dd54918e16461c3a653618ed24d82a47c377079152363a4926ea9171a0404054899082521e4168134a90b1c5c06e9166a90724b43ea50338b860ec48a3914120654f1e1dd93c6a9030b3c31482d2a8ff01d40924295852a17aaa3ec1fb28c951ee8a38f3aa28b03ec93782d505364512a3cc5950d2a1f5aa3bc38526d911f627d856308f94ae695c8370a8eb0a3c41b5473928a211471b4223a6e2088aa38c3a5079151be3bd830ca8db455c1e4546ba2ae4542a34c59301ce140aa33c5a3091550de0739436a8cb1aac12648658caa1e4241bc3b707b1088641b886504410b7632282dca8c719543dd5461a2da0f1aa2fc76928bb136471cc5bd1c71516e0ff827d04654dbe2c9936ea8b3015498154578b260de49b7c0e7028946be1c88289066e0f640c8833705120e448d747e5a6de0f621d3c3a70fc951569df8164a8a7039c8b35451876a09fc1ec544f8bf6180436454138eb20424a09544d8d464f52a25c38722b9512627487750e624cc2943c3b10b864a1c9ea544788463d72a15c3b12855511619b83d8a8870a5c184544182563802a1fcf45200604ac81d543da28e50829f9c3870b324fcaa1dc66b0c110b7632387f6848f0b74123519d8b4e467224ac5991cb2039c24a54398c8e1e42a1bc38722ba4dae41d936aa86b16f41d88e4d02324a1a24ad39122cd0afe15f8370848f0e9c1718247092950ce49b880d1cb106761c8819d01ee0b3aa18c2970ef60c2aa17c3b507b150ae0ff8261231a02dc351942b1a8146be1ae835f059e46bc8b541c383ee07bc03481c2a85b0f040b5542ba2864f52a14c0a50461509e08782f0a70f02a49c352738b4e49caa11c75902120c4aa10c5c32439505e2ca84790fa94ece14b93b3110a1f24a0b541f873e0c741e35255a4aa1cb2a0ec36505ad506e1bd87d2a8331e2c3fb473d8e7a3a9a3f2c7650fc9505e14b888507721f2c3bb53ed8eb21a8c3f5538783220a2c11a5377a7da0ddc43193868b7f16fc9bb481d80be2072a0ad20b128d504e9438e68a06739a4819815aa80b19f437c53f582fe4c329d4c3a52751471e9ea91c71a814fce3ea91811bdd4e962b393a4a7e30d741674909921222129e8c7cb04060dc29d9c391033e1d0416853a9925a24e471f920aa57702a495d5387911a0f229c1c19f0e820b529bfc7171dc94df61488880a2bf04f414c915ea6eb16641c3937502894d5e3909356a6eb46048a8537190ca20da0a9c15301524fca96ac74d05a519ee07880f7004515c61dd82970cf615c4941877b25aa488435d86bf06160c346cd924f004204829b1c5c124394d2e8b683c8a6930e8c1948c4b1c6d4ce638b926f872649ba96dc5ed25b54cce1b2835705a133660888cd8a6630a6c38a457185361cc42b8531d8926112c248530d8532008a96ac7410f75093690d83ad04994aee2d58154a48b1e2492252b988ce11a4104456f8ade16046a48490a0e745dc8398370a56f19ec37f529585360dc23bec77d05ad4a16625921ca4f745241e1527787ee122a15dc2bb06e149ce07d8154a4bf0e442d580a902aa0b1411a525d8d8e1822922c7830c1148f60a58492a417203c1e35201874605728fac397015208da8e9c1190b7a056a8e1c39103220a2c9b851b58af2122a8cec39101f602a40aa51898d2a4f428acc19903ed455614286bd0df11dde304877703820c2a8a2c1990c111df61b282388eef1ddc3be86088d830e44140819f03fe08ca35ec6bd0d821822841c3af26f941f63e092009b7b109c6de4d3d8c6e34f2237c55f08dd3f1e1c19404856b0df415a4fbd8c6a4b527d9c423210522d63a188b49b8b0ebc9d44dc18b624592623c60f1b89187630e8dc097fb12a462349ed97fa27b25fdc38117f53cee2de94149dff16a42494ef58b864512778c37f26e93b961c893868f87016c95d44e187c61382344c7c30d110a560bb829483fb05d40fe4e8b84fa3a2a76ec3831d0539a62e18e689c9b0eac7264e2f872a38ba6f7c3871bdd3b3e01c931c9d97018c9a54ec38b224eca75bc0371f7914de3278536889314d422448fd809623f2759c3e7250923a603088e89d5f0dec8ac45118c4e1442755c38f27293a9e2d693f49d4701dc8c44e99809a49ea74ad3ad23fe0f32745c3bd0d8e06dc8c64e878b1212ec2ea4e838b2e504a73dc597078e45b4a094e778b1a0dfc2e988b7281503e607c8154916b0a5c07d88b49cdb170c4968939228e4504407815d27aa09143a24e6987621f9a72ec3870b3220cc8a681452706454272cc59101ce0e1c0a24e51836649da726c5bb26c5391e2e383bb0fe538fe2e191472282056c17287e69c7b16c42c685d29c770ca41e54e39a416056a71bc5bd0222056a71ac5d323fe1f9a718c3b91e7538be39e87da9c3f0d941aa8191046537e61318267010e4dfa6fac37b26d937be2cc81469bd70ef436187f09bcf01549864511809614426f1c06723c5360609e813f1b01377e29887929bab193c3644dc58c661e743314dc1856606326dec063256d36e695991c887e70fcc0d64db585c206ba6cbc61f1b2d2ff65fe8ec308463a9a6c9c0631b25365e01c8d96924b018c4924daf8c86018c368925f035936ae01c861f245d)) (q (ReplayFast.packedGroup 6 0x560e0399274a27f39746f78365227d56061a78b2eaaff01d420d557d8022001c055557b8cae1822abcc3b120f9012e02583fea7274e4c470557786ba0d4c16855758032002c057556982f255a2ab9c45d07ca0fe43045571874a41f2939c58b0b1a2c92273c39324e503d627380f49cf70e0c73d556f92f212dc4b9556d808e100aab5c379028d55a60be823299cb16242c38ce4aacf162c2c38ad4aacb0deca385563917e1dc2ab0c5890b0e2ed2aafc219042e3e9aaaed40316f5556e310862505a15566a9e8b8eaaaf188c2015555a292523a444c3a528d901364448892809701340254735872a1cd43f04e358b6a38d2aa9c39327ea0b4c16881790cf555462d5848aaa8b05e40bd81f2a8f705e4aa24299a8f6238207ac29901e9553e09180da844f16dc1138158aa9b0e8c1e4554b968e474c5a955498e960b4260dc58b0b1a162460d55478b1616245df554582f607b2aa1c8331db95036a068f04aa830d741a982d6a9f70eec3c194fa987f11ec61f514b8b6e089c0ad42c18746452a15dc2c1057541be3e3829720dd012e1c8804700961df2a9fc06d00de510aa9ecb4d04de2ccaa9dc37706f627faa9cd1d316ed54de2c5858919d954d68a3921ca61b0e4c09d9177261a0dc2a99c5f90bda1d32a36c37b28da506aa98cdf506f645ba8ddc5d523760572a97c027089934662c585890b0e34621a2c5b707460d12a96c2d30e164b56a4092d4aa570ddc1bd8b40aa530c845bb473f8c0a17ec3ca472f8e5e1cfaa93cedd22da523a3a9c6050be61d4a39dc5a50e75088604d869904423b72741c09b0d323a0a415c3ad1c6d1bae375894285e304d4414882b10f620cc178834326dd21f6a1382932a1621f2a92c111291238daa8ccdc522f64622125c6a90b860a4c1d587c104e2542c0fd893f107e092a433d17b0fa91faea5a88d68497219c3f5951904950bd61b882f504c152e61c694b899b3043c66c550f8752543aa91c6290e9d541619883370545030ea8280c30c1150a61c694fea3b3006414e91d88327064ca1455218dc642eaa8fc12d203d366e9e88d748187366c00e80c2a99b481415154c98e220a8a9cbc3a9272d4da69b487a6a5770e5c95d4157821e055a07cc5a7072e029407c40d580e60352153c3b9299108461be8211055e0a9ca66551da28e38daa8dc77f0241538e1d994e281970e3c06554738d2e51ca15bc375056d5466175815aaa2f14d43cc52398ca648e2a8ac03f2459544e0749166aa2350843b2950f9082543643f9426aa1707ec1be8350a8e71c8c3e8542785260c64a1340eb81d60adaa09c3b128e64e2a728c319056d0aa61dc81b30762170c72894130615087e43183510552087aa84c399020d50460e3823085df0a4c1cf94bb28220bbaa83c39906e150ee33a943aaa0b006c00a80c2aa07119c2c1550186320bc2241c5a30b06120c28954ff876e534aa7ec71309d60a8aa63c27f076a0e2ca63549b8762526aa7dc29f061550ae13e81b3077250aaa7cc27d03660ee48c6527f874a49faa7bc4ed0e29522ea4581eca9eb3dc480f812b20b153ce3e482a106e153c600c800b015953be00c80ac88bf117c2c151c7a28e45048e351918e5216440749190a9db0e2ca6a54dd86ea5372a75c381231153a6a5e91811d85482e1c3920aa9cf0c8ca308ef0a41724fc4a38e4d241553960bc817b03dd538e19983d88197169406554e18e2e1f6aa6fc38b0512533a417c115105d45764198ef0855724b4418837f22ba0aac8a854cba996222aa6ec3a529b70c941e34ef58eca3bd298bc3df262d5366088813484d7451c8a08d4127aa02dc1354eff87ca0fa4a528efea9af13249ccc67f0e0109ae351826a9deb0eac18d82930b8639a477a93cf128202dc0fc887f27320982a6ac3b50506534e19e83d8a9a30e3c3f0541987765062a67c3b329730cc41ec53718c92182239dc73b0fb13a0e9e193711d0520e614988391d054c5e03193171d954fa61dc81b305060cc4a5c8845128a39a49ea87590d464fa2a5cc33105060ec42e18d4102b602dc0849487a90e38c20abc3a910f6451c1768157034a02dc130548786ca3942935d487106939361c394b8841b08344404879a9865302417c3ab0ede49ac72640eb905e21e2070c0e101d6200aa66c88712721f42964c1bf04c1139614f872f09c9094612892c8a997451c6a054c9a28e45048198365238d531e0ff917f127e20fc8e354c58c4a08d2a61c83b127245c2a60c5991de152fe8ae907f05664542a5ec37f0b2603b40a254bb873e0f1a8bfc83322fd471e1d891c6a3a70ea48e9517fa2fe37baa5cc833229a45741589150a72f04642de82f1272e056aa17c287285d52de310874ea96b24dc4068ef08e7f1cfc30454b3808a010c167538f874a4e3a92ec6c524b952c6309818ca95f043c81d54ada4ca01c4032845ca957001c07f54a9a2865082a53c011000e02baa52c01d001e02aa71fc3ab1c7e20c2a51c5c30762056aa50c3b11c7d35061d88d40a93f168c24985790a253b3e20f8ecea93b4a34916549b878e4524a1054998e424d4a98dc20501464c6a0d0c6a3016e099207bc0f703420b52a31c66928c549fea0a87e89b3b05f40bd82628dd72444375474184ce367413142258fa249fc1124731852e1d043988776a5871f2c961544da28251343e083a9228e) (q (ReplayFast.packedGroup 6 0x36c411d88f7234e00043178637034e57ba000c1c903b6077c8d68db10da21f243e3800111f24bf40d69303047a0b6c48d8a131b67194c6bec5390f31284e91886d125424c0c16d81ad047a4bf42bf87c90aea15b43e3857b14261e64326891d1b8d284e28a8411123a36ea48dc2db03be246c48e8db2923746b43689261123a372a47cc0010392076c0ef91ad1b6248c41b183692512394c20885151236284c18588f894271f2c1b683630f8e1934af586d292374ba48f88dac91f307246f18ddb03be076c8d68db1047623dc8d3951508a611647278e55006e57c213dc5331e59069e1b483630392077c452830b07ce1f2c3e481792522182472786291cc23adc6ed85331bc500060d388a5034e07240ed81df235a36c436887cb0f8e000403188f904f6246c12195e71da1246e0d582db123909ee1b687c906c61f1c11e82630356193416d9516800307240ef81a70002076c8d68db1047623dc8d3836d06c609ec131864d2522393c6bd864d2522393c729805d1b5a019c9328d7d08f6396a13dce5300ba031c6d641a78392076c0ef91ad1b621b440d3827b11f2394c02e8dac91f34bf40318dba84f70da41b1827a90e33a340318e4a834f069c221c36906c607240ef827b8616246a0d3ca130392076c0ef91ad1b6208ec47c88710da200fc1b6836304c2069c13d92fd1b960b8c6d9427b9c9609ec72a8443245909ee374827a834f069c7244a1386d20d8c0e481df061600040ed91ad1b621b443e5836d0f8e284c1308b471c924bf412195e91b9139263e587c71b5a0914af48e5e94270da41b181c903be0c2c0ed91ad1b6208ec47b91a70da20db472481ab123a098c9a28a130886393c72a95f1a0e2396aaf4c64f0da5392611e836906c607240ef830b123936c63688e491cce13047048db11d020b8c95f8e6f2513111c9444db18da2399c2608e090da21f1c45285351cde3b2c95f823d05b614bc73e89251bf236c28d6c1df03b607240f187c5113223d4af48e751c92399c31b8fc91cfe18a4af88e8125361eb473591ad0c2213c4982850f006e3772af8c6371f9239fc3d086630c224a6c73555ed8dba39bc3278e7cabd747c413055e983c607240ed81df11ea08ec77e55e78c9a1b4a948c7cb0f9205e41f2862b0c11409e11e86d284771f2c2bf87c906de15d42b6817904760f9c813862b24721824317864f2bd224c47e491fb0f424a6c78751fba3f63c02813c7cb0f8e409c7258e890c6e4bec9858e970daa3752813c3e70f9615fc3e4836f0aea15b40bc902724721824317864f25223ad475d87a123f54a4630892fb0cc61e8478550819e024bec75850278c521b2c31b8e5b1cc21b9494846cb92623f24781423b807e1f2c3e390272bce57bc365823d1d42420472795eb2616193411d50819db63b2c42e88a924ae145476080630f8e184498595d512521b543cd90811e291b2eaf787c70d963a24af6930aabdf18d431b8e528d971f2c3e395ef0c9a1b2c36a930b1d8157be78a87c70f421994af6c6d5019157ae7298e4f1cc61e84aea55e78f961f240bc83e50c561824317864d2bce57a674e929b188e3a6aaf3c9311f924a6c781502786da0d8c13190271d1a394c768863d25f63f24752929b1da5409e786863523f61b7c97d86610c16183c760879b0dbe579c031902704864a8442e88a924ae1454229929b080231a477384cb0aad579e94d8e609b27090c6c952e9a4621b4497e8e5f25d2394aaf2cec91d5a10946ad55e38c22183c75c4d3f88ea185c69f84c4abc3190c3e188951b55577e10c922eabbb004423555db867250baaecc4bb0d2a35e2aebd5d717e21a745dd55d78d321a5c5df55d58c22108c93e55d38c6e198aae8c0610a32104a1f9c63707e5573e073926b26dd41f6354907cab9b0e8c2db9216a8fb02fca3e55cb870a1a5c6bc55c98b6e162c8dd53bb872a167c9dd55c7863e52eaae2c3b70fe524be087921d0632522242cc61f125d20860188217004a216441085e510a24a9242cc7c3004a207c42c55c385b64afaae0c2ad055e409292bc64324ad44ce9a59132a82b168c24953b5a82a4ed2adfcbab096e2eea497c92f07e956f625e8ba0ab77423488f82af21a552ae00994aa8fcb0e2c3f255b98d2a44a2adbc38f0fb556d608783a9229556ce2d081548efb0e440c8877ca58b512c962815aab633bc49628e36ab5f0a4c41754cba9960f2aad6c275291d56ae491941aab530dec13a8697273e523a1e2c275078949ce1c78106a0f7163483d8b1524e616149ed507b878241eaad3c649082947fe8ff85d6ab4b0ec49c554db86ea536aad1c0bf26f549b63e081fb24da3712ad0c5b10ba5519605f9464ab3f15140b253b99d861ca49dc415f8762057aa18c32f2861567614686f88ae30cbc2b845bf875e16fa45ac3931169187601a861ca8170dfca0554f7854253da29bc0750a6d566e1b58359046d40b6015908c90ab018c42a4df980da40b26cecd9d1bf14d961d59364a79f0eac9e7522b8cda48aa6bcc58b1af14f6603a93d8a70b0e949c2558d86f25632a79c13d29e539b61d08e6ca72716d49c985d2aaff14ccabf559985a24c841675597870a1f4aacac01901fd564e2c5858d13a556461c18146ab1f0d4c186558da8c2051aab6c6232ad9562e4198e58ab13189c20255878a160b4aac2c3a31c6d) (ReplayFast.packedGroup 6 0x18347258e0d252e1b4447a87590c6e110c3308c8f197f1b5c74b4367804e18341b34c5f88f648d2477c23b03ba317c4778cbf1af93306285874c997f08ec62f88ef197e33043d0863311de4b3436888f51822351a65fcc5f047623bc7328cdf197e01548b18433025e388437a8e1699bf32fc66f860d1a8f04bc70e4cdf8f4218cc32f88f50da2337c9668d471cbd337e6608055125132fe3d086330daa32fc72d8e071cbe18346a3866311ea48c44748cde9a8f10ac66fcc8f1ca532fe36a87a10c66015493086d111ea04bc7108e1d254e10ac7098c8f8f961f1c6ea48ef83ba00046ad8d4b1a8e1e8465f8d6519be358c3278d55191e23ba6b2d2970da223d402f87a10c6e00048b1865f083e18443078d511aca142c9974cdf8dae357a65fd2970da223d431b80010f961f1c9488d510c22197c36a8d5f0dae1b246b14c5f847607741b48363061200043e487c718be32fc6b38cdd8ca6337265fccc119be194c65f4cdf80aa0f9c3e587c90f8e05e494886090c1618a466f8d7d19ba389c78787a31b6935f60978e1a99bf1f243e38cdf19ba3be266fc7c90f8e10c475d8cdd8a621e6262fc23b03ba0da41b183090002317c9488cdd2bca337c6a1c42b08623a9266fc001191e355266ecf290f921f1c66e8cdf1ab6352c6b38d5105c21e44308879b035d337e0978cdd8f921f1c70d8e271c26383caf787990f2214543cd84112546575262fc00118be352c660c12f1c0d317e0008c5f0c9a359c65fc12f1c4d317e0008f29047607741b483630612196462f82e11c55317e31781dd00024c0c42e88a918be145465f8e13025e355265fc0010822107c647842b1c365794096932f0a1a37c2647c41f0002356c6a38423025a35446a1850d265d317e31793030da223d40ee80010f8e1e4c3cd8e2b025e356c6b18d5f1823183436b865e84770da41b18309000215d42bd81f5035608ec317866d0cd619bc32286490a763c54794836d06c6098c1b483091822336c6478a1318be32fc7034c5f8f8e0b8c4778cc71982317c3548e2099b70db41b182630f8e39bc7298ed105c6090c62f4c8f86da0d8c13187c7191e381c72f82e50a32317c66f86a919b5323e3e3926105c621744548c8f1c42317c1218e0898bf316c62b876318bd323e17187c70a32574466f8cdb025a1a9c95e8df698230db41b1826306d20c247338e4b1c1a3a3474b82eb0a3236c2509cedb10e33b042128d6a847705e41b48363061200040fa862503561f2c3e485750af64a4430483e70a7621c43d98681047630446478edb142610947078e891d72146447f4a139a9a351c171851914b921c62ba857b07ce14ec1b483630612284c11d8c1110e2323e6b38ed5084a3aea438c7c710e20b8c1758e0c9823352c72984251c9d284e1f3836906c60c2420f84431cca15d42bd83e70a761f1c78a82e310e329b452e876314c5110e7258e0d1d1a23bc74e423b8aea15ec1f3853b06d20d8c18487c714aa2a3c54e876f1d3a398c1708e2683571f243e380618c8e1ebc3c840018392076c0ef8001047601840d5841f007e0d6c1b488a5182218ac948932f2536143416981a308863a346e18e1288872294608850d2536107c1b6835b084e246c221887114263a3a438c7a31bf604b471144438c9a110c7338ddd025a3822221d5ef10e21b4447a844290e321c46478e07025a376a438ce4b1d2e21c49504c8f80c6239c70492a11c41304676d84231d81216e287874c8887110c32f41ab80c208ec000841f03be07242ba857b035657bc29d8c111afa323c76d841f0846383c7278e8909820b8428c87a10bc6216c0968551117e37943b8850f0e0a3ae2647ced508463aea608c5750af614ec01f835b06d218ac9978401253613c428682d303464aec6088e9d1c4e04b46fe4c1186b60da41698363061233747258e0d1d1a37841758519191e03946084cddabde33747038e531bb6398417285190562323a66ec7a105c633747118dd31c26183c158870525da4afa66ec7a10982216c45f8cdd0a32370e0968de899bb0b8c3e2812d19ba323c3b8871f1bf536c61218c569b5b18ac47e4da79d4233d63d08f14989f110c6278c8104de33d26becd7d084e10b47524d7d9d8a108c7544a13921608da48dc60d11f3183c78144438dbe3c3211dc1e31df906ae000806b083e464a0d3c7cb0f8e57a2030c001083e5452000c1e3000201840d38ec880c300040f191ad0da2077c74881c91cae076c73a80611c3648c43e380630c863b2c95f925725421f0c11e82db123614542978ef6834f00040f191ad0da2077c74881c91cae076c73a80611c361f243e381a71b86090402d87c30352498431782db1afa3be20d3c1e30392076c0ef80011cea46b43688e911cae018470d841d088501863e587c700be4a4c17092a10c5e06a48138ef6800346b491886d103be076c0e4836306d236c4000830900c24bf431b81a71c1a369c11d8e2705c64afc0d58e130486111c9a28e2084771f1c4528e1300c63b2c92b92a1047a14542978e20834f18dc3e587c700be4a4c94b81ad25423a5c74e823d2bcd01860e4836906c6077c000830903b646b46d89231007e1f243e38e07034e57bc729806111d2104492c8e630a2a1e6432692e91cbe36b424c80651caa116404041a7807e01ac2238080800307240ed81df235a))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8431b930302e6110440a8819234e35ec1d392ca8d131f243e38ebb12763ad2231c7c701923c221d3c7c50f8e1c94390871b115e118c344893f074e33ec19b8cb88d0318443e487c5058e18a43aa952309e21e6c98291992ba519660d781d91d0a015411d8637035e0784950868111fe3b8c3748659058e0b147848df70c1e00a4409c66125f2110232cc05525424bf46e4862b07ca18dc98182db0f9615fc1b785750ada1f1c0bc86591e1648e47688813122636647808d3d11ea48c492b81151c4201b448b48139026206491888fb24ae199428a879b0f25196602a92a125fa372494887c90f8a1d6494b86591c4201c448b8d991226206447d8c470cca3c243cd9522922f01540438f01122e34f406888fb1bee2064014807c92530b1c78148ff84761a046f3823d0f8e03240d781e103b21c02340c055254208ec97e92911bce08f434088fb1032244c47f864f0c9a24a46dd8ed51b164a5c04392d91c2524a6948823b0c6e0154950868111ea23ec40c891311fe19349189303035e07641b6835b0f8e495c22593431b3e08dc3b4876f1d320cec68448ffa6863662340c05525424a4411d81af03c223bc340864d1e011a06477805525424a44780864f0d0123be3728d3c8d034a446f3823d0f8e196406486d51a7a3c1a337c7cb06da0d8c3e3864f268a0984369466da68608da11dc1af03c23bf2117c7c90f8e1e3c3c8851505b610720d7c1af1dfa352c750800106b60d8c1b481dd045e19b4323866f0c8a0c2c11d83d91976330c18e8ce08a5f1d8c78a423b86d20d8c18581790c4a0fc4509932f0476394c76a8cdb0a2a23fc66f423b88520db41ad83691dde4af4285932705a608dc74c422f82f218941f881dd1a963a8411787cb0f924a443048edb06c60da476084250a5e0c2c11d88ef0d0229541718e6491df0da41b1830b0f8e39941718a6d14c61d8c20e423b86da0d8c3e38e811cc623bc494867f0476098c78582431b2628a43538a1c92532a541908a5491df398c740836d06c619f4340823b04c63c2c1218a0e8a5f1ebc3e487c70821107694e9256882314d43c743f18f961f241f39370835f352c4778ea1045e0fc40d780570856104401686b52ba9104621586351c9e107475d89290856015c31a87c711ea1b4491881ad2606104411e82db0a2a14bc75a8925025236da20ed2cd248e323a0d7c3f111de3a841178179083a393c7528055035e4b3436888f5191e10cc20b8ea8991f18dc494d2a71d6106be75287c90f8e3aec6a685390ca6241c3058799083e0b6c0d7441d87e23a841178611086224a46478cbf234e23dc33195d32bde10747314cbf845e3a841f88929191e10c465f8d5b1ac6398475b8dda9ac710c430887c90f8e01540d782db026236cc6f44cbf8c2210c496584f1045e3a841f88929191e01240688cbf00aa06bc16d80ff1ac63b340a583671b15358e299947e997f034402487cb0afe0dbc2ba856d02f2394c73183e7247206640814c8f886218441b183690eb218cc185866311ee23d48d386d1259a394c73080751d6e376c29991e2925310c430887c90f8a18a464786330cc623dc47a91a70da24b2c96684f10eaa0b344944c8f8c5210c430887cb0afe1f241b785750ada1f140bc8c8f07ce182491c862f0cc623dc8d392cb1ab613c41668754991f10c430887c90f8a394c76a95d311ee469c96584f1197d0fc64778ea1045e1f243e287c702f21e6c3d087a31e2618a43a6952309e20b3464783f11a9a10c496588990da2356c29a87930f1e0b6c317865328b2394a6adc1311bf935363e5857f06de15d42b68ebb1d4a0f9c91c4c8f8c223b021f8c22f11de1e6c75087a31e261f243e29523059a24a421580570f4218d43cd81090f7a1f1c6d38ec11c0214d41f8879291df23bc73249298262376a477cd4b11de4a443158ea1045e1f243e289290c9a14d4647850b197f1eb43a64c8fa52218bc6478cbf085624946a68fc911ea37e40988da49a9b04c46fd4c8f88564a4431780d10a1a4cbc2258c8f1dc63b9c492860f0f4636fc0368854991f10ac64788f51f923c2436e8d3d1e05323e3689231257e496c98882db093204940368dc8925323bc6a584072522000432d81f51d42196478a842b00ae1f1c49491630c1a183c36a80c91e0609f440b8c8e9a9700046b548ef845e3b6c03a88ee99bf142c7694cbf826237da647c1311be523be29984392395110e3e2879b0f3a3a6c285953284771f1ca27422f80021f241b187c706d20c2411d81dd11de35347258e911c1a18dc1178e9d0886323c7448cbf19be33747464cbf8c221f243e3930b0cc61e6c49d8cbf1d25337e31b805519bd323e0008d4d03ba3a44221863700aa1f2c2bf836f0aea15b40bc83e50c5648e47468c8f19bf35fc47a4c8fa522193474b80011a9a077474884430c6e1f243e28cdf1d36323c0c895231d261e6c9534cdf8c6e183c33086d71d25323e74c835b0f8a0da440b87ad0a1654b2221c43108563a247468653252108be00088ef1a9a392c706823b03ba3a441ad8369252e1b4447a822f0886107c218842b1d123a346d68e992b0e4cba221cc471d36205c0958de0845f08ec0ee88ef1d22392c70692970da223d442b91a70c6e00046a6828b045e3a4c6c183671d12110c20f842b265e3a342858c8f1d363a5c3ce8c108887) (ReplayFast.packedGroup 6 0x12a400087cb0afe1f242b681bd091611747528475151233f492786fa837b352c0d7812902f2066c3148443038e3a340978e13026237a428591a28337352c0d781c7039605e411f819b037a195c22192910c16112423186e30cc223dc8d382c71d1204bc70744639d5a386c016847500a623ca224c0770cae46da0dec19b047e352c09481af038e07140e58e8d1d9239bc36588f7234e04bc70981311bd206f475282c7805a41c20dec57f0ada1434901932f256a4c720cdcd4b025206bc0e38179033618ac9488443037606f4746812f1c2604c48de8de883370b1c11f8d4b035e071c0e28449033606647498eb11cf23c0c36588f7234e0e9c75b812f09e237cc9388e1c889304a40d781791d9a110e3e587c907ce55ea163c1af03963bca11fcd4b025206bc0e381c5039600040bc862f252208fc77981af039607140e381291a9618bc948800102f208fc31982c6887f0f9c76d42c79d2644ac097843f1c3908fe11f86e70dc639d211fc57f095215b4245862f0f961f241638475047e456430483e708ba2a22163ce891d5a3a943198ebb025e383c29c82c6847f15fc254856d091618bc2f285e7005a11d491a889d113e469c481891511ee1a7c22486330cca1e6c2218ed31e1e14c411f44438e421c8c22144499d223b2403b812f236e386a221c5e90bca1f1c3968cb1194e32743cd87610a7e08fc77c87a31d3910fe29a82c6825300040948d6a858b06bc0e381c506b60da422582c5265d103e2869586858b142c28682d30d0104a609481af03963bf2094c1af038a1f2c3e4863508560b141f2862b2522493c32a840f025233d495391fb1cf104a620781af058a4a4432a81bd037606dc3e587c90c560f94927842b0c6a23d4918843b0a2a23ec40c843f085618d402b88f52462496421d85150932126c0978dc90252388221fc05700fa009c01484430212049421f80d1268637b2221c4431b3e23a46bb4443888623a49a18ee888874d0c70b443f9ae6478c6bb440f835e0b1494886550f961f2431583e5249e10ac31a8057038e07147338e971d3a1b7c221866511ea48c492c84991d1e4d0c6c1952f1d250b160d781c7058a3a82166c02d0d690b16162842b0c6a015c0d787bd081e00b41668131025e388c231879b0f423c3c29a823e859b06bc21f82cd005a10ac31a80570f7a04c40978dd3089237f43d08463abaa3ecc47b88f5234e48c41d38d7b0876163c26c84ff08c216e491b443f8c521f243e295230eaa1e6c27895d523320e9a207c2c51d7204c40978de51c1e143c8d142c78f921f1c32a83070f310b162158635035e071c1628e891f9223d4918843b0a2a3a24098812f1bca560c70742c5835e071c2158057005a1ad4162423f8f921f1c11f42c58c6a3f24750423f8caa1e3a0d7c1af1cc908ee3e487c70f6208ea0d7c001035e35aa11dc6530a621e3a0d7c23b035e08fc42b91a7087e0b1c11d823f0da223d4162842b035e076421f8e8511de578c2078c471e05103e11d823f0da223d4162842b0c6e198436a927d0f3601540d781d9087e3a1420788ef08c644ac326908088c71f2c3e386c9045e3c2a21fc1af03b23a140d7823b047e217436888f5058a10ac23188a924ae1454477823b035e076421f86590f3608ec0d787c7065a24a43c9879d225519663408edf11f23ef221fc23b035e076493e86650c1e1ba449486811dcd0b1e3e487c5058e18a43aa84f11d820e9e308843125950b1611f86d111ea215c11d8637035e07840ec831506b615b40bc8463074e0f943159291123610fc340844b0cb24d0c196833b058a0cdc0aa88ff0cda1b9432f86890cde1934769879d1da91a26372863702e60db41b187c50f8e098c37c891304861a1450d8c8517fe320c62c88a10eca1c649e5466d8f960db42bf836f0aea0d8c2b68f031d9a19bc91c82631e021be489586df04861e74640443f887e10cc33086e92bd910fe3e5857f06de15d42b68e731d8a3b9c91c864f1dd23b8c3ce86df0cbd0e9e0d78463047e1b4447a885d103208ec0ec95e3087e0e9c21984311d510e9e31b8661074e39ac3748ea8887f06bc231823f0da223d442b91a7047618dc0ec866d083e10fc73788ef1d9919b6af18ec108624b2c33184f10f36178c2ac423f80aa08ec0d781e103b208fc20f8433086210ac231871b03320cec0c883370cda39ac75292a10d1119b602a866d1236245a336ce7325fa4a84336491787ca18dc02a930305b6379c11e87c90f8e05e49a188ff2542244c337893b1da63b547668d8b0f3a086c59f49138f9615fc1b785750ada3c2476886f92472313c3ce8f0a91ff18dc0b987cb0afe0dbc2ba856d1cde39fc73c92390cde3a0473e86f90e0a1e7436b8c110d0a2bec89d471b8e3639ac3408e728e374bf4950866d0d023a94344c66f1d691a0632c8e988cdb3b8c76293451b7d19661b6835b0cd9118e3e487c5058e1edca91423f847606bc32c823f1d8200b4340423f835e076411d86591d0a08fc2318055035e076411d86591d0a23ec40c891311ea4a8497e8de7047a3ad46db8d87010e1a2494b8e0f00da069c7ea8ea48d133ad43e587c72bce3aea231c1af03b208ec32c8e85047e23ec40c83a7805a110211fd5e300aa4a8431b930305b6379c11e88ef0cc2198c36a879b08c6311c344802d07ba379c139823f00aa)) (q (ReplayFast.packedGroup 6 0x63e1f28ec10002391401c817107b6475c450818f100b1a4c78346b18f8e17ec302832d0f2113d62a1835b00020da42788021001e0f9476084f91c02040c16884f50f8a1f1c2fd86050e422bcc58586b10eb21e441958a85074a38d2358c7c50f8e2c2c1ad800106d20b4478a8765065a29a217dc7c515ba2a643908a9483630f94760861b03622ae417d841f15b90bee1f28ec10002391401c86b0836329541f28ec10002391401c861b06b60da41f5851303620a9416880fb05f6107c358c8050c550bee3e289bb07ce3b6c1f28ec1084621c40f58efc836306c417d853f15ba28c217dc7c7149e29142fd86050f1e14bc51e41b1800239140b883e51d82186c1f38edb0f8e18042fd83db0042005c30282af1d422a3c20f853f0c561e3c44c91dd1e2a1b44918863f0e0a23a44578e2b024a0bec16d8e6500c606c492d823d0d621b4c7864a8f8f8a2b7454c8723152929560008e450f8e2b2c2a68541157a2b7454e8a8f14620abc75095af066a295256ec3e71db60f9400b800f010221c255ec00106b60da455e4acb80020d6c1b48ab914722af619d82d0957300047228021001e0a9415981031c012ade1f483eb1e223c4c2c14aaf92fa486c4ae4aab8d3a3f1a553c5ab0152124a552c3bb286129b605f8fec94c74f544d44a3595122a441f483eb15321a547828f070b0528a62578978943b3aac0b14a1b827616843324a1384fe466a507cab7069e28124fdc029134526ee54c80291375252e4a58aab0d3a27ea4a5c6950d2e27ba494d0b520ea08747cb491b876a490a48bc2191b55244e26884d50b3a1992479c21d11e523fe00b801d018923e627883f491e711ec4f746db84321b6c4fd48ef8b92160a44fc389106d216601c885890272b543928a4a8f7b17cc00785e129fe0e240d147b5aaee47aa3b3c99713461a5c4ab471b8cfa0a1437c4029805246e438cc6cb07ce0fa41f580950bb6177c2108ed71db6160a365c3e50bb6177c7608ebd22d11a8621894468d130e440c8941d22d51a06340944a8cdf0a5c1c893aa8bc30e2c14494fe8bbb005c0078080889b238c2eb440d82ea05dc1a842fd8712576a089c2730e8900a60148991022602562f185db0bbe3bac7779168806f50cc69d40298226175c04a803700520f944718833229a19bca258def22a203740498717293e260a04ac029012a238c419914d1bde11ec69d40958226175a01bc1130bae252c01489730b320f6c47088e3119620cc8a6866f289637bc8a88d3b1546037401b809305fa1c5c30d854d11322abc29f88970e322a9451a80df0b622a7c04a877d13dd00a601489730a9a260c01481130bba25cc2cc8991081a1754ac588e2881b16c42d98547157900a6089840d07ca0f9c87181130bba26444b9814108b2115c2eb8f5b21ea238c419914d2896454469d8029133a1e8c864816d07ae113485845dd881a17842ee440d87ca43ba089c973022616641c3840d0d12151c2a7854d15ba1a8456546898d12260c206854913211a262068689070e1664a1b8ae30d4313649b780e70d3f20d446284fc8d13150c29f8aef286e2b2a206c599081a11b425686a111c61b2c2a3853f0d3e50dc55c440d8b3223bc471889f0d96151c3da411392e61a24254871b10261ef42cc889f11de238a04ac0950d261fe43fd8113081a1d9c29148ef89520f944198def0126123c4bc489f8ba61b2c2d9853f1571204e25485490dea2a8a3decacb154e168ca03471b8d1225cc2cc866f11c61c6c3da85470d9626423dac71b0b3250dc57785d30b662b02365c6cb0ba51c6e254854f0dea50dc55746fb874a0f1a37ac59d280d1b2e2d985b115791a861c38833229a505c6f7469f955e12b4560468988ee11d49f94681a30234ea337c833229a512c27c91508cdb1c5c06e93748ccb1f1c2e391688bbb0f9475e8ec10bba45a232cc7b50e9d01462198611005a48d492580508bcf1f0c2f386a080a30144219807c8cab184c3304617870a1a5c2c587d485fb185c17e462f8c32577a315c039260918a62cf94d08bd30e1c8b78d3a8bcb126c24c8dc88a733c3424c8eda834f095c0d344638c6e1ba44094449893a36ea094d1c102510d9e23b8a9e80bb017424d931285fb00cc62f42cd89b248dc8b342c78926134a162c7c90f8e195417e879084bf3bf43ce8f12847f08fc21484251d5108fe6ac84211aa106f63dc8558835f350c6aa84231aa105ce0b9931683371a1436b86a082531f2c3e3864f0cde1bd436440778f921f1c66e4001835e01dc20f91c100ee04a40d781cb00023554764843308623b141628ea480ef04a476d8179035e110c0cc86290cae06f40cd8d4b038e07140e580771cea399c73f8e791ce608fc8e78366847f1f2c3e386d50dae1b2473e407782f206bc22181990c5201dc32b81bd0336352c0e387cb0f8e46dc16382cd047e097a166c1af0396071c6a5865700ee46dc6be8e9084bf01dc12f84491a8d097e7068053059a4bec12f8e9688930d9c0978e2286cf1e8c33288f7234e0e9c75b8367025e13c46e9902f1aed0b1e747812f1c2d08fe36a86e50dbe1b2478041bd837a066c6a58129035e071c7528ea91d12195c09791cf1c1d06f60cd8129035e05e43158443058a3b120cdc179035e066c314844302523b340d781cb025205e40cd862908863b240e28e6f0dd2) (ReplayFast.packedGroup 6 0x252e93d958490b7216c16749138bba352a474c1b10e7e26a23b3c1b10e7e1d9c4d44867871228f23b3c5d10ece12a43519578902708647ca476795564efc62f47538b1255c2300c1b10e7e18042fd86d28ccb0cf419b87528ba3174433281b1277e1cfc35185b70ece162c4d147678baa23848a08a628ba333842e8466587d20f942548aef2aa217464c189a288af219c9ea41b188ae2644a278d630361115e0d884a90dea06c44cb8a2912f906c64fd944f001e00740d88a1b0ba202ac22b45d18b3e366422cc359235109661d195ac836306c40b5425391d2204a104c4d3223506c612c820913f6513c0d88eab04a506c6a5285f30c0a115c4c882550e9a06c44e7876722521c844d144578f8e171c2ef83e907ca45a42498f0505f7252c57f8a010d322aca12ccab904b208244fd944f0bf617cc1f383e5294a115c17d89910b36152c2a48a350cca1a0c2f189ec88af0fa41f2941484b3513c2e3825382ca08261f483e504b25544a278a1b1322095410485591436264412a813b0f8e169c8b485c90aad0826a27838d02760edc3e3845706e21164a27801d0c0227ec104825304b2286c4c88255071a154c2e489c7076e48841ec83371496252c88d4459a89e286c4c8801d0c0227ec3e3813b076e0e3422b8371041216dc129800f015e169c29f815501ba52e41ec93bf062a2aac2e888e5105a262c09a445788ae18042fd82830d99115ea27838d076e00843028dac84b318042fd86cd0506513c30085fb0d9a0e3409d83b713f61f1c2f9800f07b2244c22c84571b3e0dc412c8337034607c26cfc0210c0a54124fdd44f0f8e18042fd80210c0a27ec09d83971b3e0edc36681ff04fe0dc46d6d50507b136966d78849122d367ea2789fb143605aa4fdc951012a18042fd86cd13f6007400780ad142605b26ccc59f0cc927eea8489fa847f08fc7094d8b800208ca31fc3b127250bee17d863e9b074ff49fd41af835e57926bfc3830436051a6bec3831d052766585802913b1283e47088e3228245349ea8a0f161535ee1c683d89aef0e3c1ec491b84fe246a6b9c3e5294a123a6b3cc5f2af135961bd9188991f0dd419194ba94bb56148a494249317043c0888a5c92cb0e2464742559ac634f439f8021002e25b41db87790242262c12a896527fe474a12ac3b70ef60ccc186835504a9358e39f8d5b932e12d44be4d598b1a0de4ae64d558b160decae642558c0217ec3bd92830666538c18782550d9926c64d8802914493546adf84bb2b79352e1f383e51a963d9c2118d4d88563d426a5c3e707ca437435090fa9a8f04448a54d43ab0a2ba239fc73f1a7b0f048334d09883e1562547c3bd151d33f690983c699eb550c4714ce1aa123bfa66fc4ad0ba9273e4e78029160527064e0802915892b0605f8fbe94432b0490d8a2099bb4dcc4714ad586ae20da555c58b0b122aca525cac514d2292c56a85b30f7b03a4497473f8e7e25b43de89a312c31734a2a47bd8f7a2aac143858b12fa16cc2ea88e1228e2aba3dec97d0b661ef41eb899d0b16173c47088e3228e453444b8961113e48744b24aab906e0e344c1c02912a11ef64be87bd12f20a3c2f0942912ae2aac4a847bd8f7a13244c1896119030e2464047bd802e003c040828f067a19f43de81f693070fa41f29467130532ee1c68c81851e53fa4c1c2a50f9a17cc010800f0c0a1d54081898301d21ca480d473f990a32ec4b6873f12fa12c44b9828f23cd1cfe15287c70e7e48842e4896519b632044a84cdb827616ac8b4473f876e49cc3e385cd0c020084302801d19b604ec1c68abd19ba0a8c39f83711bd6082266dc5f30c0a1d3c010800f01fa336c2a94cdd876e0a3ca5c4cdb87ca0fac661c5a30a2532ee65d896d12c2259465fc28f113d32ee642896d24e6268c64ec58b2b69323e19c83d8990316342e68c80990b32144bc489f8656227a642c4ad12f9320e0728134990356d44c84c5f8b1a16244df4c4f91c2175a5ffd3f107b12bee2578461269d2bce07e851295df16a4a034ae3a97a4e4427f4139827220b444783c695bb5614088948895970c8c1e34abd87d20f94553424d83f602fc126447f895e11fa55cc5a527b52a3e361826694ab455ca124a4f8736055251ec32b1fe928e61bd9348946352646fa46b187121ac24e9c5a92925272e14b83bb28dd0c6e149831b0ed24e5a4e3c7c5027616b48b449bb9c3e3b924d6d16d028923a6390872314711c76877847b1f551ac614b832b05a518fe4df89d3001e0f9400e80b3135a0d3c34e893721ee3ec446384770bad11361bd941e87b70ecc18442fb80522acc00783e5003a02cc500809b1dba3e847d8883308ea11320c7c021001e0f940c7916902760d6475e87e107b603fc17d8dfe87b704ec1ed890489eb04ec0108017024238a427a802902222ba227ac11113950f6e38c854913750bee27c81b195aa00a44e3418f87ca3b04000835b0f8a1f1c1b485fb0042003c30281b109e213e4700810305a2063c19d878f1e2a0bec3908b0b0ec62ba217dc7c70c0a17ec3c78f1507ce3b6c010801715c614640908e2a831f06c42788021001e0f9476084f91c02040c55e851506b600041b481b109e2008400783e51d8213e4700810305a22ae430d83e71db61f1417d841f09ea2c0c38e86b11e2a18fc0c788a724ae10ec73281d31ad5))) (q (q (ReplayFast.packedGroup 6 0x124e7608f07000239141b6857f06b615b46d182390926087461f4539864629720a1c0e7028504fe00783b903fe0a5c442915f027e566ca5980232a7e4b221f4c21718710f9e0078d8100050f96005928a84ab003ca7d925c831f16fc8a1921a812b09b418a82a680430a5c819400f80420f9c12a8991001e04ec2d08719012a063c54585db0a7245a20c7c2551322003c09d85a112a215242a785f30c0a1d343008575031d003e0078162868b222ca1242558b9a003c0b541af9fee238a062c375159502761a28c1d048a4e4a014c5c70fdd00761bc86fa802f0eec3fa400f8052265c007809d1322008400b83e907ca00746ad897d018a483c4ae81af0d563f8c2698aa704a919961d893ff1c6d094e1d982528b970cac8f545af8b6a371221fc3af20f90fae1db8d7686cf0ed413f918c8053003c01480210cfa5672014c09d13221cfc007802106ce0fac21f802913b216d42e988e1228227042df94f9136110fe1b383eb013a26440078abd0b6e10fc4709147001e008400b801d018a483c557443f990a17521f5c00f013a26445558abd2b2500a64e7959313b2500c4db802914d10d9e04e9454858f0a3ca674255813a0592007c09d001e0592129c32b25c5003e007814f8b5a4f6a007c00f0042053c0eec28f0df1053e007867d013a264400783eb03ba12a468485d711c645340a784c9133a255c4d18385069e4db4551414f93d22a6454a94771519003e3a9836719b60fac12a809d001e17242a9400f813a26441f5956706ce1d4c66d85af03ba12a42ea88e12282451c007826d04aa0a0c3328a21132e10fc502400f813a09541f5838d03ba0fa430283e5001e0cdc1ec835d25aa052c0a782c6801f17cc302874d0042003c0d18253225a430484986db2251095604e899103ba0d9c12a875319b613542a385ca8ea7027426981dc87d70fac09d83670b4e45a404e899103ba134c39f84cf0a7e172a38ec3b11c6d0fae0ee84a9013a26449df85d711c645344ab83eb13451bd6147833d27790fae2d383e907ca0fac2c595970e2e48f428946cb8b16565a332c9972b962b14a3e8a248bf70a0ca6745dd875e49b22e8c38f29a5128e1db87f084a7094c5818a450e522b3a21fc09d132237149ae89dd27d2279217dc38326dd077617d8d7303b90bee0ee83e907ca55420eec09d132210fcab783e503ba439c1f390fd05f610fc2e881d7094517460ee83e521ce1744846861f004244641f390fd05f6428c03185dd03d242e412192a110ae475c9528fa70f2e3f841328a148bbb0f940ee90e707ce43f421f84a28ba307741f390fd07ca439c17d843f03c6128e7b4842512e50bee0ee843f07ce0f9487e90e72222108c4b941dd887e00840ee86f7122617420eec02103ba1bf421f85fb0be60bec34187b32b6d077614782fb03ba128c84645d193d22a2434c8a908afb087410b90b88947003c1f2801d277e446c059871d0afa3eaa21fc43f094602744c880210ba20e3cadb93db0ace169490686650bba17961da919e8bbb25e44d48957132e25742da86992105174617d911a887f0a3c33f843e894702746428990887f008437f436791fe10fc6e7857506ce12a42b687c50f8e02744c884a3158e2b144f985b50b16173c471914d2b2e1c5c0c744a38042128c78643678ada0fa41f2848b06cd13d62da858b070a116640387d486cf00841f3809d1322003c1f2801d015e11647668f011d623b7c6ca849906cd1166007801d015e00043e283e508b213d48468ea911e6363a2bec21d13dd13d6256897888b32b1454f869d13e511261b68d8a813b177c2ed809c8363109c2198f4e813b178c04e87c5002e45a48cb81b112f902762f1802102c2005c00e85db018a02748b489c10892179477184a31b7d112601083e71da21124762409d813a150c27a41b180420f9c5fe857d1b523b8204ec5dd12e60f9c1f28d911aae02746a741af817e2572010c5d113221d4c0b081af0d9617444c887530b4204ec22c916900421f342f983e70c0a0f940c78ec11db63bbc21086f514e106be36585d113221d4c2d0813b08b245a40d884cd035e29c2365c6cb08b200843e685d113221d4c2d08a1b0be6181438c8a9d031e1bd62a4854f0e991b2e01084590ba226443a985a10d46178c38c80950d96063c38b86f5125a45049ea46f586f61f44a0d84750b221bd45448549154511662e885db132108fe2c884d901d24ee2010c7530ba226444a885d1132211642a2854f0bb62ba454c85d113221d4c2d0813b07ce008400b800f07ca45a40d781210102044411f41af83620f9c00b800f07ca1bc404081ae88b317444c88753143623a422c8a8516162c0c54c83a50a862ba49c58945108a350a4a8c5db138d23a62e887191321063e0c78ab68ea717444c887530362132c37a475388b225443a988e892a317442f189908ea725440b185d1132206c400783e5003a177c2ed80ad12da50348b487530136255a3a9c3e50ea6365423a8d8692db0a3400b800322d20d6c1b68001046111662e889910bb6177c3e2845922d123a64df802915651d9e26c80e708de21823a9c5e31b1a363c2ef86018bb645a22e8c6a30ba223a44c1860112f21d4c4b646018c0206c41da876713063bbc2e6890511d216d42e8873f0d46359c9df838d155650bc2ea8d9f244a283a4c1c5d11909) (ReplayFast.packedGroup 6 0xc410e818b05b221346e7881f004901f6028850d240e014c2438eef086635ac035803a80a70004722861300a2018478a804f0afe15b4029807d1c56049404f8e010a1a481c24892b10076052c6b5810100564d02092c84923ae1b4447b9297188e3994789817b0c4e110a04fc0011c8a00d43e487c5031a18741528f130f6e0be203ec05100c23c5402780011c8a55fc29985ed25de23f47898e01188e478430e4053835635ac20b8e2b288201440308f15264223f42868f130bda481c62382d9090e23ec6e7933f1b4501460308f15009e3b04092809f1ad601440d38efd00a6105c715405383720004722803900a601f20dcc6330002391430f80390f8a205440c91a723ae23ec315818d188e198c27882a51e261e6c3a841a78002391494781e71c5606e47424051813e35ac09280011c8a3b040288e85034e3bf49478e2b0373014c42582191e0d069e04f8d6b1dde0144742812500023914760861f0072018478a863308c61ba49858e6511f63a8c40c853300fa014c71540519dde027c6b5812500023914760861f0072018478a804f039a079c7328efd0c8206e42368051255e373c36e81a71e1906e60308f15009e0734732864103ce3bf40928ec1037211d478341b98002391430f80390f8a365c67f92af0d2e3c1a04fc125013e3bf40d5c06b009e0004722892b007607947868da311463a12092cec1009e000472281251dfa10c46b5806b12563c3401d8da32492195c73281e51d0a1b7c12183e8824b00047228ec10c3e00e4027836d06b64a3c715809f1ad610bc77781e71e0e08cc742891710a247740958e010bc606f427883f508da11ec6d1814b0161027e0f5804e80ef010491640618476013e75080611ad601dc04f81ab1dfa013c0dc8edb120e04920dcc0011c8a184c015842b24fa23dc8eb81b8809f000472281ab1dfa184c03b809f009e3a840308d6b1e2a18cc0e191c11db610ac93e812f026223d47158e012462034444d843a838706ac000806103e506ae03b81c303563c520e1c00f1d42000472280611ad600ac3e583690af6070c3d98f132612212436892cd1cca05ec91541c3801e3a8436d8077013e018400087cb0f920d6c1b4871905a232946488a4305c60b947328e2b0c9655fc3048edb0c4621c204fcea10f36027c2f98f150f3e1c64789409f8f363a8400087c906b61f143e383691dfa1e8c6d38f130f2252442f6860480ef01dc04f8edb0cae01846b58ea1025e55fc715409f801e01dc0bd80611d42000472287cb06da1f241ad8369013e3bf432586090c42188caad81d11e2621c47838e8504660abc10c8c30813f3a840308d6b013e04920dcc6010319027e31a80011c8a184c0308d6b085601dc0278ea1060e369c93e813111ea380491880d108761454090407785b63a840008e4500c235ac01583630f8e0da4732830b0612241c76d92bf10ae475c9848f130c0214d40c687ab0c263bf2027cea1000239140308d6b00560d8c3e38369009e0b6c03b809f1cca0c2408e80751db64afc42b91d726123c4c3d5860129623bf204fc1b9009d01de1b18369061601cc186404f9d4201846b5804f00e60492027c04f1e2a027c03b8eda813f013c78a8e651d421f2c3e38643013e21747659293047a38ac0368dcf0492579c786409f9cca190c0278f151d42000472280611ad600ac3e487c723ba027c789930910921b4476592931c5601b429a8dcf0f3209243268f0c813f1f143e387ad29224acc2f984f11d820e9c77e404f9cca013c75080011c8a01846b5802b0f961f1c930885710ba475c45493091e26070c03680751b9e3b6c04f892526223c3477781f30de21ae20e1cea100c235ac092c12f1c55027e959887080c33a841b6857506c60da42bd81251d0a027c032806900d6019c6e782611cca3b6c715830904820b840308f150a76146462b409f9d420d8c1b481c30db6027c20887af03ae0c2a208cea103861b6c04f81d70f920d8c3e3836906160c2432384108e3300043e4835b0f8a0da438c46db800239143e487c5054a0abc78987b3296d027e0e1800106b61f243e28369013e1b6c38cc62110b652da36dc5f31e2a3a84000835b06d23c4c16881d71cca18de3cf82e3192117ce3e487c72871027e0e180011d420d6c1b487b305a2003c3d78f150f960da42bd81d72456027c73241c39d4217cc30081c28c0b49e428782ce8c03000472287c5054a0abc1568f131c021eb49a641c39dfa17cc4528edb0c6a00047228613024a3a140e1929b1d8200e4211818d23ae23dc4988f0683873bf42f988a51db618d40928e851d423c4c3d181c28be73bf478a86331b4e04947428ea10387000472286130386475c47b865f09831b9478341c38002391491192e11c01018600087c90f8e01840e141258c0207a477e81cf1cca17cc75080011c8a0d8c1b492e11c02488c42486d1098238ac916800b00823b042118edb114a14cc18581248c0307a477e81cf1cca17cc75080011c8a0d6c1b48013000e01ac0338edb1c56108c4738ec110ae4acc8eb82d12446380428681028be717cc30081e91df9180631b80011c8a184c75087c906b61f143e383690c02380416792231092475c36888f709823f24ae98e2b1e261e6c6d3853524f217b43c74601834a3a841b18369007a48b4715830905c22de22f9c1cf1cc9)) (q (ReplayFast.packedGroup 6 0x14e23c7c78f12bd15ce3b785728f1f25a43a9899f070214e44c34777852646421b0c3a506c11d7e1d1836186c23b0a3aec0e701d226ca3a9c5e30a9e003400a80810ea617f42a2841b0a9617d4201801f02061ddc517875d01ce1d7c4d947778bc6153c0068015010217f42a2841b0a9617d420180e90eba25c23afc59f073602bc0aa475d8eba1d7c808842f20111d7e212842920151d767918f2108423c923a9c54b12fd02be006801b275e041c05747199d4245da1b0c939101e0312171c319063a28b20cbc17b001a005400f813b0ea603f41b0811f0e321d744d9810f1c1638146e882e30262039c7128d45146e22940cb87af0a9a384470a8e19084e28ba3aec01f002a0d8408f8e9f02f605e43ae82ad1c060b84716475d9bb20b846e84719803e00541b0811f001a04ec3a980fd136a28ac0728dd10222567c52d436186c205ec00a801f02fe1c623a9c00d003e05fc0bc82d1059e1d0c07f473f82761f141cd91768e6b2a4c5178723152d1cce445855b26291cc64fe872f93be1c8c4ff42c185820f2a38cc3092a360c2a348c353061115ce14995008ad715ac3fa85670ae646a41ab86908ad70d4c1af91a90ad61a4237cc22f23ed1bc61dc81ff02760e5c1b8829d22ea028405280228dbf12bc9c044bd897a2eac25a8ba2897b12f42588bc88db706cc8f546bd97d22fb43b28b828d73575c5998b3d0d2a2d02056c011000e02b235acc4b02b519ee3df85910ff9198e10392ea8cb304c40978ff28cab452490d462b8f0e1e040c5461d874a0ca49c59135003918261bd939f079118162da8587100e3b0a221d167088638da300c3a5018917ce2e395c48aeb0de44d6801c8adb0dd42cc94e68a5f0d3471b44db86525092261c3a3098352240ad4493872a1f82243d5a3243511ee1bc832908c751849b744598b2603b4571444f82225172221c8c5108100ae01580551ac24c0a220c5c7019106f62fb832f052e17e42f681bc88771dec723441d80e2472a20bc5870ba510468ab844c880b1e54837878e808f011c20286270fc1003e007955287d3003c39a436d801e4fd21b1c00f26190c36007867a85f3003c39742e5801e1cc2162c00f24b90abe007914484bf003c839423b801e4eca117c00f2489070e0078d9c837b003c3bb41b9801e1af20d6c00f22a903ce00780f28357003c93141a7801e493a0cdc00f0e65062e00786088047003c011418987122ffa02ec427098601720c3c6330c1e4b7a094c50d23d104962c585b508b1027e2c893b880fb01041ff4077a2a245ec734406180c201dc6198695186901de34e8697195501866578c370d3232d2029c31d2935014600080511c6639041588dd680a3490415782b31bc1013e3e487c50c4e3302012c04f004a3b6c0288efd03aa399432180251db6018c02980511dfa013c0008e450f8e07ac0f38d6b10e23a1401584290c464af4777890b1c02368c10b806110921b440d692a1047a3c3437880c880c3000472287c90f8a18740c38f13054a1962029c0511dfa013c030800f009e009476d80511dfa014c3dc87cb0f921f1c03b8f0d0c8a079c742807d0c122a6c28a87c90f8e1e3c2978a9280fb19140008e450f96188c33a8ec11b4a3c1a03bc00f0d4606940288efd004a3b6c02787cb06da1f241b187c703ce3a1413182431b26283463686a7287631a2030c1d51cc9014e0288efd004a3b6c02780011c8a07540f58e651ad6495c01588ab10361102028c0251db618d40008e450c26196c027836d0f920d6c3e287c700a21ec41628e6500a635ac03084231d824a6c0f28f131d0a3c1c11986e5043201dc49d82db257e215c36891d711ea027c0c4865f1c021c8c392850d189901de0008e451d0a3c1c10c836d06b608cc73283631e1a098c37c8243185501860298d6b009e01443d882c51cca00047228613004a3b6c117864d1e1a113c0f28e8480a7013c02887b1058a39940128edb0c6a00047228613085608bc3268f0d1b7a3bbc02992c70875014e0008e45115223ec32a86d71e0d01460128edb00a235ac21580011c8a00ac78a86350c260f7c0b887c50f8e0184732805324fa01dc16d92bf083a3c1c42b885f0ec61d748eb85eb1a161a4c46f4077804a3b6c21580011c8a00ac31a86130f8e01dc092876900fa10ec919922e824b10743b18cc680fb10ac0008e450c6a184c1ef81710ed21d7c21d88a7100a228203bc7c50f8e342c3b28cc480c3009476d804f00c207347424061885618d40008e4500a6130432a405388560004722805700561ad2028cf15009e01440e980251db63994033804f00a6018401d849280c3019c0008e450c26196c94d8f1304be311c42a88f701a2475c04f8e0080a7009476d842300ee3b02028cf15004a3b6c02780011c8a0db41ad857506c60da42bd8e2b0a7614640288e6506260bac0f28e8504663c1c10c8c3c80a3074c0274025809e01440128efd251e4af47158e0103d604ac6b5402580a2018478a804f0002391432d86130c66014c0128e01013e475c47b807d1dde10cc6b5929b04be079432f86e91d0901f602780510002391430980251c02027c8eb88f7109a240c0308f1502523c34092848700fa368a092c6330cb6136c12f8c111e0d01f60008e450c2611b4783821d033500960008e4500a223f428685ed240e3c1c236807d1b46) (q (ReplayFast.packedGroup 6 0x5fc0bc866d85a219b416746af8bd2086cac644638b8e4f8a1fbc88b228e450405742e386f60c9452a889685934694ad042c38b6e4872106d46b078d0686087945e81670de423140af9a8206849ea40038006058c05983f7065a258c4a9800312d2083438b80af133e1134445888d228e45341719596815f000c05983f7041a0b0c16485ad02aa02bc0b543f78006083405983f70e5e1abc4cc472f8bea181c3cd874f067e1cfc1dd83b9134a256c0c7897a8bbb16a43ec420d8bba266410683a30166000c1fb87310ea61cbc0b5478f8b6e1d762c585d28e5f1cbc18a853d14ba261a3a9c20d01660c543a9473187ee0834059831507261cc41d1875392fe54c4753899e8e6b043cae7473182fe05e407d82d68e5f0dd41bb89de8bbb02cc19d8197066a0c54001896912a6257c4b1816d131a0e7c1498ea7133e162c8c895a912fe17744ca46af832e05aa2eec17b001a00540bc867d03e2153404044b78f4a249c1e543f78006058a1e9c4cb0e010b8e2ad921c856b0e4cad9424b8b1651b2106c00312d102cea3d80b329c905be2d68a4e820b0b8c082414993ce0c744f1410594560c8c528400380060cdca3d800307a602ce006801508b60202001c0b300060edc4d240b38166000c1da81050f5a000c1d9839d12c61f044cc895f12a61d9443e410593b60ecc1da8a09140e1f0400a801f023e043c082883f294504161d983b514120c64149837d073a21d41a882b5079e40da059c003076a0ecc1db839d016604144ff8b07148e29942ee8a22820b041400183b507660edc1ce87bf0b6e05245268a0314d6289c1c081fb05260d4441f921c8293000c1da8149140e0ecc1da8a09002a007c08f810f06320f3c8214149820a16dc2c5824b0f36000c1d9839d02de005400f81490fce4f5438286390d5e257c393811f041a25244418d472ac508360bd820d212a0bac81d420d82f6090c08790348293000c1d994a912c50416125819700060ed41d983b7073a27dc57a8a5f1432177451f40b38e2e092c753800d0036000c1a987e10b5202cc2c2801f019604141da83b3076e0e7425b820d149a29ac5138ab513aa2b5c1be829303f6052404d80ed106235c4440420d803e0034082820d145628cc4d9809b07ee5642106c37d0f8208344e18a1714b22a840fd8838841b0df43e08179041a282452b89b503f6052404d80ed10624d6c7c3420d86fa1f040bc82930bba26bc50894bd01da026c4188f87041a3e222eec2930f82542c41f9420896f000c1d983b71406277c4f189f5135652f41fbd43d1061092e38b800307660edc1ce824b0c520fdc50189df13fa278c4fb876526ba54344a043f78496000c4cc87170c520ed41d983b7073a0d4c1fb87e10b0a169425b85b50bba28ac3b28e348bbb0df43928a170ea6296225bca4d0e4a2b5a1fbcaf514be28643f78a3e8497000c3988607076e0ecc2fe8791076a0fdc3c7824b070a1cd434b912b103e290c5828a1f0526170c2ee424b960e291c532824b14450fde1db83b3076a0e741fb88190e5e1d7439a84b7149a1c8c582473594c21c8c515472f8c0617f426585138da61bf225bc58b070a0ed42898723143e07ec25b4513a806290a25bc7bf073a1c8c1498887128e16fc55f43f78a260fdc39a8805096e1d7429e872f160e291c5328a2315ca0df42e181fb26ca1adc561472f8c0e17f43c8881b0d3a44ac40f8b0514c21dbc56f44b78c0e17f43c8872f10361a7425b912b11ba207c2da8b048e5f2c1c5808c3b14c9144e40285a30b36169c3ae8513160e2c045238a65144616d41be87528a27181c2fe879110361a741a7912b126e207c4068edd13990fde40287170f9613241fb872f091e15e4289814b10291f2e30385fd0f2220643df83851036165434e912b103e290c5308a1f052607ec3e5481f8e4629343b28a2a9037206c5194819960e2c045238a6514461fbe1be85c30ea707ec9e7472f899249da1edc10907b5000e39785f50c0e000c3e287530e9e1d547894753867a1d4a3e5c88129051d4e001835b07b11cbe001835b28890f4e19b94e4800705f40bf8003071e1f2a001c72f02fa00540bf83d300051cbe40c87ef10961cbc4fc46d98fd21b642ea472f93fe0e344d585990712277c0bc872f13fa065c4fb875311c60f344f8472f93fe0e242fa86070f361cbc3a7881e909753941c489ff0bea181c33e874f0e62207e1c489df071a26ac0bc937521b6424c06e95c08fdf1fbc40c481b8e462ab2409c81315fa1a6455848138d3a1a5c554400386e204ec40d80028fdf0e343f7881b02f2207c4098f9b103f05e410e821b20f1206e006801b015520660be817f0f971f2c1b84805900a2c04523872515a12056006801f0b460fdc245857915e520164028a370e42290a3f7cf050fde45da402c7230e522b323f7c38d071225344cf895f0b3252d469d47cb801a005400d813b0156000a3c7ca4115f21c8c57e475d95da28fc3918af08eab26644cf872312bd061e0c39247252d1d4e8a6883307023934a5f41978ea617d4006817d003e181c0bf878f02c203f42a587550f960f5c1ea83d1032e0dc43e38051149a28dc52389b30762170c3ae92c50212043c1ed8a2a8f971e3c3d6c33d02f6003400a8179291653923d5c5992b611e5e26692b687b705ec0bf83da8f1f15143c7453986ea) (ReplayFast.packedGroup 6 0x131c46088c910c220ec3e08aeb0fbe29e4a2b8503939214061cd9394898f0f741f184fb09fa1c5c0738ea71391122e1ee83e307c21efc390936710e511e61f183df022214721f9c7170c510fc61c4925287d314042ae850280570bac01543db977e12b45e643d583fe0d5414e82331262011401143c5877206cc13183f706ca0c5415443c3a28e450443543bf87c20f8c3fe43638aba156c3b1851a813f3b0c04f89370ac2231c20b434586320c7464b430daaee510a184d55f0af903fe02194ef01fd0be613e8e30842b0ddc1e2420f86960854107934b028d0b9613a87ee858b224c463888b22820e942da858b0db2201200ac69500290abe15780e501d2304a157cc0101ce32820d4c24100b606a212fc2b324aa063212ac60f0e59000e00188e6848f000c37c423b800618aa117c0030de106f600181bc827f000c09f421380060952108c00307e106e600183e8835b000cab9419b80060c320cbc00305f1062e00182e482ff000c162417d80060aba0bdc003047505e6001822e8293000c0dc4105800606b2079c00301e5030e00188f0816b000c0cd405f8006062a011c0030045003602f92c08007003400180b5001a21f205ac00d00064bcc451896880ab19543a24051a43a4524898404f8d5629b200fcf9d21a611e486b401ba7f6360c88b84311ee100562ca8608801b030c142800d01860a0c4b4400d9a7a030c4c6804f0506030c1de87c7003e25a4006817d002a006c979821106c6065c4a98995133e1a5c39f404f934a2634061827d003e084c061823d04da180c2fe817b009e07940f3885b00a200944898e651e0e35ac77e841f0c3201541f986d70d923c32028c31500a20ee419f80b5103629fa05ac3b92a76014c4b14051913604ec2fa85fd0c0e05fc12f837300a205ec0be826b0762222ca47896880a305ec0be89e704d60d12027c01f0426226c09d85f5018617f4006817d002a181c0bf8179003602d4027825f06c605340a881970e9e014480390db20fe3e7486b82b3043a277a028c17f05520412027c35b1e0e244c75080250afe226c2d0817f02f20524409821d098e368c245814b0a9e013c167805112bd05260bf82a90291084e14180c381860a24109421182760e5c8bb40c3803e180c2fe85f502f6181c061821307ae0f441ea8309133e254c4ad87bf070a0eb410888a10e3245dc4d28e65048e09244b183db250d08463df8953001a05e400d813b1c863a7c055894d1b421cbc108895e861337346e791768427007c136899f12d2256c4a38744816b084c00f826d061225a4a9d839d0792222c8a380b486130ef44d2421392d2084c00f953b073a09b41e4888b0fc605ec1df816da282451c2e1816d02b5084e00f953b073a09b41e4888b2282451c3e0817b02f20ee418489ff14ca170ca50815b1cd20ba4175888120d2084c84b4309850a0e74136835312a60f0c4ca869706111c661e883d50e311d561c8906e878705fc0bc82cf05a21cbc38b894d027603ec4bf8591078622241ce926913491cfe2fa86070e9e1d5489443c386f60f24446914d02fe05e42c88ec31bea51b44af89990e2e0cec42f82d08613257c7578999032e20144c6416da74639a205ac81512b5007e00f83d120ce26342cf83532351007e00f83d70e7e058a00fc0b5003e265439f894d04da0c241ea839512d2257c1e5888d112620cc46394bd12fe05b41e185fd0bea003400a854910310f0e4c6907b079a25ea184c7c522ee3a7c05ac01f132a02d44b482830512256c4a9827112f502d618a873f02f600340bf81790782252440f884d072a0b443a480b513320c2418f8962803f1cfc1368285051e0a2c4b4885507860c541368285051e1cfc145896910aa0f0c006801f02fe05e44a4881f072a0b443a480fe929325a4191895e878725a44ad83a10786251e4459147102b486c4bd416d902a05b22d4c5a90fc125063b1936927150c16182830106e1001602c8083000924ee14e93de894f18bc10c84a68acb1654230856492630a048ba49238b161c8c491889691ff178c8814485864e1c8c9a988fe8903121424085050b051cce1d195ad0e6656a2398c731281515f62be8f9885df0dd417742e5865e0b92481c26f120506861d481a08287164c0a146a1885a1a82138c27128f9249e18c95ae909b0e544264925871651422e5c3b30b95245e19789ca82bf170c0af444986b61122489c0011c89087e1be821e8423087410842478492091a17ac3b905e9054e09d8152921704f48ec42ef862e0bba172c3b905c9240e1d0937691ff0df4a3948fb8752544247bc32126c108ee197823a8577000415d48f5876652e2479c3a9284d23a614794d291cf172431587f2853f0a7c38a4779876e1de246fc3432b8d229e0ff91f4914b33f42e948a3871655a2450c17d02fe1f1c1db837091374bcc4b448878f8a541a43ec3972ad121c61de837087ef0fdca12486b9a8209149ea485f87264bca42dc33b032d21561bb8379135521360bf817910d5206e196881a9097165cac646cf84e61b3c9eb483986f244ca40fc17f02f24b9240dcc3b14a1206634180812a8920569dd8196900b162c30447ef896a35623e5c3790b2e05123d6c6a9250d1bae37593d48bd71c9c38f85ea8ea7162c6a347319066238c71e405d8936017222cc4d908b11b6e19686da8e5f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf761d89403229638d41ee8b80903f33d4743481b976e549c5ca4051865e0ce45c080511729205613f94970fb30ce4352c32b17c230ec5c041fd8b2e0ec44258e3f2ad5021611e8275167250ac5c08085022f2dac060c1910722516a042c5c30f820e8c1ba829324fe509435a86a50d4e222c08b91471102350404280c1104a07f2297c52f0f174efc5f1452f87460dec2978be108762e04087831d0ce61ad2297c52f16d60dec1d183292a6250945e8888d01f646748a68bb70b2a46243e98bdf0e2e470a38cc055178914be1bd871917c20c94a12888b111a451c43a914d0a5d1c661bd843b17020c5ca12888b228e4874339c5c1178915f68a09147072e02a45e2921b271e2d4c4988bde8a5f0e5c1c08723112e16545db80a9257603745e282b9243606045a9851183fe08e2263c35320650fce5b58879163e223447194dd0f1e2e541f0c16117b90f7e41f893f1cd2528c1eec7590212094a1dfc28d29c500861d9832b00410d8e1bc941e869b0efc1f9858d0b6e0d8c1ee852f0ba61efc1a688e111c6452c8a38833021215f454181111de248745738a4914ce1e2c12943dd86c60fcc1f083bf0b1a2c243df852e86c70f7428883f30b6e0f841df858d02820d8c1ef852f0ba6131c1a38ed911c610e441981670ab21de49b78ad88a2319cc1f985b7077e16342e988e3106614442d287d928161c623ecc3bf07e61634297834d1a8d14461df83f30b1a14bc1a686731a8e14447178ae08ce71e6c1ee83630aa50f761df83f30b1a05041b1852f02ce16941ee94d10a163afa1f1c77f04a50f861f985b5077e16341f183e10f823f32338c6730e0102d62d280b50fb113963a186b0832f065c3dd867109ca017a288cac914760fcc1df94bd01da20d446285108fdf0de408c85bd0d691b5e27493308beb170405f8273058115ae35d856a82db56b40b6888a8917028c0538022877f0efc1f9848b0f821b5a245c3bf07e6122c4d092730be91be68ff93ac8beb25dc3e085890a5d14461ee83e30b0e13f227dc3b3086911e60dd805e886b0e3447443bf877e0fca026c3750e4a01341e343bf877e266c23c8585086a4f6c245447989f626844a785ad27b625ac19485b708f113ee27d83f2877f253c1df8363277e14442be85f509f62b6c3bc8a7a8daf162c29745f595ce1de4541457d8782122a288c94f277e1444584452f87c60f842db8fcc8a230d8c57b84fb8b6e0f841f187bf0b161ff4471875c82db06cc0b643bf82220efa23cc3e307c2174c23c88e1068e2182164c58b0592225a263c3dd07c60f8475f8fcc89170d8c0b5447987c60f84452834d1f9910d62c589a0877f0fcc1ef83e30b62147446a88470df2056c1a683bf0b12162c21a89b9137a49cc4e84435886a2a0c539839b020d10d61c68977020e2682023c39b0b5a011c0b785111d4d0fce4c783638dae206c0b0843506c6272429789d686c70fcc1b1859308f20f741f183e10f82218446085f487e711e421a86d715d604441f94479886a1b5c2e185bd15d510d640d8161098d0fce1b1859310360f741f183df0a3a0efc46687bf11862c241f984fa86c71b5c2be87ef14f216f41b18a87091629bc23c88d111aa22b44238e37243a0eb45298a0b0876118c5408a7d086a29d23f7c36302c2269c263c7df13421b5c26389888c5709fc43344c78be61d642de87bf07c60f7c1f081110a4a23343fe8599129d0d8e36b857d07c60f7c1b18a790b760ec408888151c6d0d8e1d883630b8618aa1b1c3630dae131a1b1c81b06c61b5c40f87ef0a5e2b2240fc6d70a5e2b823f7c0cb0fde16644d047ef8f821b5c1f183e10b860ec43fe883f1c6e26221b1c7ef07be0d8c3e083e307be0f842dd876325fd1fbe4c486d7903e21342cb853d0afa0f741f183e11302039c27e88c1119220ec72c936f13420d1c3f786d6909b207c29e83dd07c625dc4c0859301ce13f4464883b1cb20bec4d0950912a9207e4a78161103715f44b543e988ce017a0f8c1f307ae07c21dfc3e307be0efa026c04d07d10b7616e8682886b0f741ef865d096610d240cc29705512056904851c880310548e585ed000e100234fc41526f21a7a409c3ff07fa001c90c469f8d7e00a22bec57d0df226222bec53d0d3e14f42a293bf133626042be89a08fdf170c430469f8d3e253a39fd23709f91cbe9df92f28e3328eca498ae08df316f423c92092b091a7e1ee83e31302164c073869f28ad1bc618f9530877f0efc466851c8db34e449b746d792d61f7c4d3467b8282058a32ad273020e0e6c0b1462b9c6e21048d084788c0f0deca124603865254c22fec6951a7515f61ee83e30e42164491f8df48a37235442391d28a071da41d481191c710d8e1b188d32b49122e2a183dd07c6122c46189890b7a11e446a88472b0a140c28d852f0afa1f7c28089b90b2617d607384fc8afb0f7454386290e2e51a40b089d68a5f16f423c88d5108e1c7228dc5030a8615244c485bd08f223544239585022229dc3ef94a315b1140e2a18549091626242de847911aa211cac285030a362b4c53b859902c2271228dc3e307c219ec2c98a8302c22742281c5bd08f22354423852f077d122e2a48543119a122c2ad8479159216442c9850315cd122e2a485430a9e122c2e085bd1575131e0b089c8891723341f183e108f22b24570848b15ce) (ReplayFast.packedGroup 6 0x56b4445888d228e20cc0ae815b052a2d4c04c8bdd272a4f941ca86c50d8e2daca5e80b517a102661a683a32b5a2234419827520f60b9441c9591019a02640024295967205a45ef8271178905a60fe8b95167200745e2829516a6118c0b44295874609bcaaa921a83fb02bc58f8b39003a1f7c5ee85b720f61f7c5ee9273176e2f1476e88b719bd02be58f8b3917c602bc5ca86730b320e8cad48bdf070600740a38b5308c62f7490a8599074656a45ef801d028e2d4c36187bf070609b4125914702ba056c05b8a8f27ee07e45c0888105be1aba0a3c26f0e3102be58f8b3917c6166433980af16d6051c3f58bde828f2f8c58f80af16d600745e281fd16a6118c5ee81470b32083e47085d283fb1efc1d6921b107e451c155950a828f2f148a3921b03f902be58f801d015e051c5ef88d7126e20341078bdd24221a8c5e2893d05f612cc5e882678a922e9a107c8d7126e231c2cc83cd1789051e58f801d178a051c0fecb5308c605920a3c3890f7e0e0c11e83ad03f6486c05f80c7107e3f5c1a883d705223972057c01d04da092c8a380ae81f30cdc2f240af913e021690e8b80803b2f9400e8b53031e2f12041c34d070e1664a2581472312033401792d080a30e2414b8e5d07bd00765f2805101064efc00e408397ca014400e826d17c6021459c8385015e2dac0418bdf04ea2e541c683b527d22e0477a94d517c1020e59c80af16d60e1400e826d0b8603e45ca808317c20c9406783f703662e02041c38504da020c2e183b1066a0f1415486a306ca1fa47188945016e21146a040f996d605845ee858b01f203d61da8434815f00740578bdf04ea2e5440d83e0815f170c14a8b95015e2f840678b8101c30a5c19682a8815f0a545ca838506762064041408597c62f94028801d04da02bc5b5838101c22f7c07a8b952856021418b8b8081eb07fc1da91c7125a46240e18bb681c32f8c5f28051015e2dac1c0801d01c22e54a15808281c303841f040af8b8620545ca80af17c2033ca158b80819f0dec9af91352b8d02be40a8b9506f6007409d817b0107014c5c0401d84da2c7c0418b9506f200745f181fd16d6033c59c80f5176e083c8a39141015e06cc5c0944d06a6041a107c831111652f4a6e8bd10e762f82067c01d17c607f45b58083172a2c7c1369509176e165c0678bd10b4a4ec2067c0ed297a15d44188315062e033a0fec01d17c62c7c0418b9504da0e540608b3901ea041c5db40f5876239ec76e809b03fa0c5441880cf854e2e0200ecb1f01062e541bc826d0b860ec40678b3903fe03045b5920b0fd21a8c07a917f1c9a0d4c00e91c7111503d61d8883f111a35041e380b7062e099c1dc8b80819f2c7c2cc8083172a0de413683b10f82092c8a39141015e06cc5c093a905d234ec107888081072c7c13680f517c6020c58f8b6b06fe0ed49f485d1019d020e58f80f517c60e3c1da826d01050d5e8368bdc81eb0ed41368387298e2ce407a8b6b049651345c0887917c20ccc153424b8b3220c44968d7f1a7503d61da826d0712020e3ec83d880a32f94028808301ea092c3c542c583fe09f48fa424b930a08f45b58b9504962f742e183b106ea0f2444591410fd21a8c8a38d41111a4534162857d176e46242ca8bdf112e0a04a028be0858b2dac5ca837516720d3c5db8bc50cce12745ef84cb050a42ea125c34d0b860ec41ba83c9111645043f487e70c72451c6a0824b100a0b146aa871f0e4e1c1a07acbe505064fa407a41c383fe09fc8fa40f997c2225c8a683f281eb2e0409194ae81c30a1c2c583b50b8607fc45391c7176e238466f8bc4810701445b58be50b860ec44c28b1f06fe41b45ee80f5172a0f24445888d228e450441994a31a821f9c3f494bd00b218e45e8808317c603844128bde81c3170c1d891410fd21a8c9d78b392a4e2edc083866309961bdc1a98357016a192c1354083869a0dfc1e4888d10661664a3686091bde512c342808301c217aa07acb1f00a22dac5f280f917c603d45f08b6b11f6212a07cd4c716721a942cc83b50b860ec414380e510f23bc49628be11062043c8e38b8106ae538a07ac38f29a9033e5f08ef5170101465f285c30762033c09d839307ba2f742d0805117c61f149dd8be118762e041dc8297110a4b0c59c8161172a38ec19483771116532c93f86b5228202dc35181090fce1d648bc81c1037101462e183b102c22e54ab2837b00a6222c4468b81228e45048a683b9052e528c3f387e9206604243ac86a3062a01441898be1037e54c45e884e701ea122c5db834f23122ce45ef81ff050203e40e143dd819e2f942e683dd17c605ac39e8be11876212e9f48b8087bb0f745ef881b172a0b14ab2481b902a2ce430b892d229a451c1ef942117010f761a6858b047a170c1d889850daa0f745ca8d550c1251b4ab286151116451c8a08d410fce1fa438286390e0f127447643dd85fa0f745f040cf97ca2c7c0608b39070641b45ee80cf17c61c1c5ef881b172a209689c8bc490374eec5f087dd17a230ec9b78b8110660f7a383c0cf17c60e540608b3907620a54083881a819f030459c82a5130a033c5ca82950d4b2f7c46b892d22824eb45e2429587120bf4352942e819f0d342cc83830b860ec43e0948f0c1251b4445869b0d26083c8a391411102528c3f387e9019e0ba438386390529)) (q (ReplayFast.packedGroup 6 0x324027c2950b122eec5a6804f176520662e487f30fea22dc04588188ab317342ac48d19aa2419c3bc8295087f55840659546852b234c468843f17920a545dd48d396ae2d3c74a8b5c91a32fcc5e782a9178123368ef823289d3054c27448c9968a24bc5a3402b8c8200aa45fcbf309762f023a0c1490e8208c240ec1c728b50d9e4928337071609fca6783b5299209a41b34237866e09fc0ff838b299253c411b47f98d76000a372c6e522351c1e38390428f0317243fc46318fe61e043fa4243a176447482c8fab222e4294846933b0c62090c40e48958cea017a209d00b0256411a202c6430825000e1db800287cf080c11943d5806a225431741bf837e0f541f38370845f09fc48d81bf045d0d9e1da827f03fe0e2c1519185080a0d9a42ac27f03fe0e2c42a48b78f8e23ba457c5890b0e345a2b3c5672551229e2e49418902b17c48c344e9902a1b3214fc4e9053d07b68e081ec90b702840a58785823624ea0f6c1ed0c9207d214fc785053d07b60fa885b03d921565098855046501be037806503e9228e09e91cc914302b401d411d837e047496e489f8af653f41b8489b8046028404848898b16162463a488385260394728487d8b924f8a439c5692369189e5e084ad179d012e1fe8627009521c61cf83a118a5217e25a8b6e90b718943414855808a499a3bbd24d0eee2f5a426cb17174a52f45b1484b86f60de459248399b0a2c740728b68904b209425a84ad177520965e484bb1765206e5a4921b172120666ba8815840608da402c7c703fe21c2401c3a329b51ffe5fa8bd703262dc23f4c3292a511e063c087c70fd20a8c9e8823a8fd317b42f885ef0546489a3f3c5b72375097e88a9113202e439427c861b0e0a097a1a2c7e9068a1f9c65e47fb9aea1fd23fcc7f30fea4cd46cd47e9868a1fa23f5c11d0236008a3f4c329064632423f3c32719151f6609590568fa31f4464b8cf90e5233c23e8ccf319321c8464a444d889a2e2a3c5cb5b031e2f3207acb7b16fe2d7c5be80f51d851df65b88ec317ad1dde5fa872916e11dce5e68b6703262f0a04fcbdb16ea03a45fc8bdb013e2dd21a2c32106890c4e14b83128ee3162c2c38bd889ff1c8427f42bf80020afa3aecf670d42353486e419381d2027a052c1ff04fa029200cc01909d64d42052c3970325028605080a48e77161c39d423183fe0a04118473b8b12346a396c3190eed1c66009800702051c1e095900681a7006406993368ddb052437e46df9f523e7c27c8f8c8d8f1c943d4457d837e45e2026c32301d201320c2c5870b12344a052c0a50045060e0c181850af91abe3b9817e8d4b1aac36f467386f63934a124615815a49922bec57d0bd508b6419913e845308a411683708ba3185439689150ba119b63e491ee869b1dc445f85d0800b0d340024663869a200a304c34d0ff117ae1a688ae8ba30d3444145a5869a1fea2bec34d0ffd15d68f281208a5f55f401d44cb8b820fca1dfc38b077d10d61468836880b1d04a0843f38752043c1f0c0e725890f7614088a6813309fc04c43c5a34a175a1abc32712450cf694a840486770e04aec4317851a2592177c31d25090ba614b8e5c80a30cac02842e58b1633743c742df867a410a158c2532b06172a155c0bf1f850aa62e086ab017e486c8e286de852b16d42568461243602fc35b937a84cf543c90e421f8722064414b866c833f0e2c837832b02f2067c99941fd874a09cc89b8dc4834b0e941bb85bf04de44da0abc807112d045e9b691a5082d026619c9496810b12d4ae5401d803a4efc04c801d07324e541ab401d8ce62f8c04c801d02ae2f74042852f02c22e52042c099163e02145ca83a3043e2f7c0fe8b53034a00741de9347178a1d6408b41a5870e20fc8a38833229a222ca258def22a20f241e382b1012609b48ed8b6a822f02640ff801d077a0e8c1c3820b130a05740ad80b7017602f4041888d079209b413082f9034a2e04177811683fb09cc38c4085963e026400e838b03fa2d4c13f917f107e021490e8be1170221e44338b6a83fb07f458f40858876021210fcb1f003a118c5a981fd8b3202645e2921b107e20cc8a6944b1bde3bc48a880dd01262dac38b877c82af055c5f140b980b202e4041c833229a020a0abc58b01320074836839703fa2d4c0ff8bc502ae2e541d1837b02d22f7c25a95d9242e2edc13691f482d307fc1de86c305021d044984157803a0ef404c839702761f1c0ff837105222f142c5827f124a0c540b48bdf079a23844718157229a2e0444294e316d6225c5f04169877a1f1c1b88deb151e05a438882f7299907f62c583ad178a051e05f89e0815f0eb425a80bf2b91026604c80af17c60e6c0fe939517b902be3df8b39015e2e541bb83a3013200740fe8bdd028e2f7c13a95ad0d2e56a444688910b2245344888bd10fa2087c5a993e5178a1a8c37684b304cd087e0fd8903043e024c2738b6a828f07f45ee80af172a2ce400e8463028e2d4a0fec0af20cd03d68d28cde815f02649df809902c22f742db80af17be2ce45f18697070a35e425a8bc4815f02643c5801d01320e340578b5308c650bc6f58bdd062a1d642c5816916d603d44918be082d3118c5ee8287113e56d45c040af978a170404c921b228e23840b0875d17b9026633981fd172a0e8c0578b1f167200744c2816917be) (ReplayFast.packedGroup 6 0x16c42e988e1228e062c79d8b5d110f02dc117416f82de0374a6c4883859220765ba8245031618ac5ae4473809211ca3bfc28911e912b61c682c688e706f400e43db809200742c481bc869f12b41ed834f16690dbe23984fc857f0d3c592424b8ed241920dec3b11a8d062e1d68d46823b222c125948e823705ec1b7888281ef1dfc1dc813b07260cbc0de82972892221c08e92c300be046c0c5948101ee008c1688205057d189e353928685df0e8c177458d8d4e338a024c5cd009205aa0d7c3790b1a16dc1d185d3114a06bc8a545eba29a185a26dc58d2b690f9e1bb84da81eb4dbc5da404981ea01248368bb307ce053c5df43cf8f1e0d2e8d2861680930d2c1e7804910fa189a1a5d06d071a0124a6a906d277e41b407a85eb2a8e0d2a3a0c74118290f3e2e68049076a20741e745d5991a502c60643cfa0da012443e828701ea0f3c2db85d711c2451c90e88f519a50f3e024906d01ea0f3c9df858b1a5230ec9f48cd0879f16d407a85d511c2451c44f921d16f50d2e1e78bbe84471a6413a83772a4e0d2c11148d3816e521a40ed1f311d120668f994e281eb03d4024881d097616dc2e4858927c620642e9481f8ef205aa40ec0f50b9a05ac2db85890baa23848a3921d0b9201249f18819103a207c46e88d3029e488458948d3a4422e2240ec04f24422cb240cd221103903d607a906d0092173440c816a91a356045ce4819871a535207ac0f51031227e836889f009103d62e680f502d523261dc9252913f0a1c47a40f5a0da23848a385b7243a053c02488e3229a013c07a93e90e8d226e0d993191c6106fe00081be910f0cbc90f4883865e04fa3dec5b70f7920764709147243a2e1240cc5b70b12174a3ffc10f07521382111cedd0136088a3a0cc030f7a303227ac83305f5051e0878b88809301245a6906709ea051a365c3d71fb113d62c293db2a8d0f3e1c285b5177a045c2e983cf176a238c8a686cb27c21c5c5b280fb0d610f9e2f580851775051e02483ad09ea051c1f344f5831e2eca1f3cd112b6a0f9a024c7ff0e82258402484ad179a2f3c1a7892d2442451c1618b7c80931ffc1058741095a25845e6804909e91ffe3a084ad009e2cd23f7cbf1069e2cf23a0c04f12c21d042d9cb5b165223742d98b4e8fb72cb446e8b8881eb03d41a78b2c8e8f2fe41a78b428e83258402785d711c2451c90d85b7166a23745e6468f8d1e11aa36dc32719051a1e3438b0e8d932c9c04d8b428d831a9c5ab468f8d1e0dc235ad3db0b5a41b20d7c12d035d06ae0d5889a8ccf0ea43f745658f7e15922b9c28b29ad0b2e1bf8882857f0b2c15f40858b6602121f8c3b307e10eae1bb866686030eac2b940d586020352354c04f003910f621e902885f307fc17c469d87721b6a0dec3b9037908361bc820c8c630e8c35a4573822a15ca09fc391027d17ae0278b3289c3039496244cf8b12161c68a43e7a4423322002c0cd000908b61c8822c86cf13842f542bb872a1d1c3ed423797922d3c3548bce80932ecc34e8b34808b068c024804502dd07d60f7919303e9013e2e69067009e09fc11b81ff23ea059211bc04f046e419c2e6890504fe0e2c1da83d903fe0d9c36082bb252a1d021b3c367009e08dc43e906704fe0e2c1da83d90b9a0f9c05b8165029e133a1f3c38b103a246a1b3c04f29da419a11bd067009e09fc1c594cf20ce17348d79067009e08dc05b85cd120a53b41c583b503fe48141b38805110e133a11bd067009e173448291af1236483c328827f07160ed41ec81ff113e071c28883e70d921f1c2e487f3100a054c11b41bf83fe06fa2acc7651625133eaa38317076227821e1cd5d2b35027e587818f1635013e833804f013e2ae4271828d071617342678559299e0f0a2acc28d0f8e172490687f902ca06540a982348a8f2d7405f8bce899f150404f43cfaaba2ef21e1c63101ea162c12295b5031e2df21d7cb5916b64f845a2431797ee2fe41728b7481eb2fe45c48c3b17e9027e2ac9067009e0a342e6809f10ce03d40b2814f119103d6833804f051a17340b2831706be47d47178771073a219c2ac824527261a8c37e8547099d027e2ac9067009e0a342e68165029e03d43a887710b6e027c40c87ff0ba649341e788e081eb013c833814f0ee215642db828d0716538c04f8819075e0f642e9835f11c247d41e190ab294203d21d7c7710ab2027c40c83af27261a8c3dc90672b3a013a464c7710b6e174c47091410c6209142df88b7ab6a2df240ccb5b16a2064c5a240f58ee203d45c4478196b202fc5e54559a0ce013c2e4920d0ff20edc3f9828d0f8e17340ca823502ca14a40a944e996b2486c5e54295ab6a2e12122d5b51715013e06385cd02ca173483391af052a09141c58289299e13a402795090a7e1562318cb4716b230ec5ae404f8192209402745598ee21562274c13b07161f1c2e483b70fe61fd43c3863109d613a22acc5b7013e1d443ff85d3280649344708b47079f0f0c86042958a8e091614a906707160a24a6785cd235e12f426a90bb1fca0f3c1db80c90b6e059488e92bb048a037446443cf852a17344829067235e12f426a8fe5051242ec1c594cf02ca16dc95d80dd0f022324064824522390a566a8906707160a241e783d9076e0a521e7c5cd120a23446a8906705120e2c1e781650ab2138c2d38819052b))) (q (q (ReplayFast.packedGroup 6 0x480c11c44db873218843f044d3862a181a25dc13b072e20121e6c111035d0d9e18c81af8ae23bc20b4c4bb1de101ce2ae915280c301840d780490b9a05a2030c049003a01840398b7b23a6451c47084d2835f0d9c9df81ae86cf419c024801d00c201cc0918111079a0d9c5bd831905bd0d9e1e6873f063656d42c58d28835f06bc1b344ad895a1574ada41af80c2012409180730b9a136c0d785b10222059c06581011fe616343a041af89b6333460b8ca90f7a06bc0658d1289b7145c2d884db0a6e24bc73b8c0c89b7323426d8c028a6f0394606831b1831145e60b8ca9099f16dc73b43cd991a3274657436780c201cc0248c1b06ce568447188332b6a17521b3cd21199a305c2a88ca8848f15ac0dc85ed048d0186833906d277e0182128c32b0ef6538c94182510d1a0a62030c3cd00e60614836806106560d9c26984cf11c2451c71b83ad0726179463a8c71079e309a267c00f0c561c5c26744d3aa8e5682267c8e111c6451c8a68e3706820eb444487d318e90f36030906d07260b1a030d0670d6a01821d7d575294e0482030d06d030a01cc02483af00c20f342c2804900e6061483683af079a0184ad088e1228e01ccac28b8e879b01846908ce7195234742c583a3018a224c46383cc80c30074aa3838d0b9a01849e3877b29c64a0c6a9882509a644841c688250b9a134c7768fe50b6204440c590590a6e440c28b8fcd093e53546374061ab42238c8a688e1228e0e343e38d4703163cec1a080b7099e01842fd8c7480c31f541648061045e3142267cd291a4a31cc30b822f18910ebe0c2807300920ebc30084cf0b0b162ca9b8539195d133ead088e1228e133c3bd8deb0b09133e2c484cf0592561464946019a42339c654858b06f60e8c2db832311490ebe836818506ce32ecaa395a111c6453447091471e7602dc21f83ae85770aec0bc45af8b1a300c0748c148b1b03940738ca6848f1afc12341af835e339a2c4d58519d91616ac2818b18c1133eac28cea887f0a1c3618588879b0f346864301875a54720c2c07317820614180843f06cd11ce3538bb2887f01cc69e8ce9022216349434301860201cc024843f08e601cc0de8587286a201c0658cca88e716d46668c3b243a347c8a380cb11c2105c689443f860206141b3807308e606f421f84cf0b5e2514422871c899f01cc9f4941318e511ce0de9413099e032c692430180e6061402484730b16349c6908111250e1a9c687418580e6061483687470b1634b439d93f91a560124691855d022212b41808cd2895b0ea43b48e3886030e6c691819f196214e41638cee830b0c043a385870aba1614836807300921d9ca4993f9194e0614088871d076238e48a3876f1116332c30084ad19c91d9e83683010e8e0124039801d0fb61fbc3b3881d033e201a40ed4130a7232b23f7c7ef100f50d4a098cce8fdf0e6c16347dba82622ba3b3d41319d50c063a3858b1a321574836804900e63484088871d0762451c71c888b0ec61dbc6948cd1116a32bc3008ced00e632bc0248d21071a1c74420887f06020b1c668474788e601cc5e0473f999e0b2466846518ca220c225dc0e5064e49aa174c32f05d111c625d814308ee11c439f46519196459225dc831097620d22e7c7811e7515c6072926a886b0e2c21a419b833605522a8c5b70ffd065e3bd92830ae20cbc35d86bf032e15422d9c82d29b11626547912f15a912ee462876687b709cc5f8434f865a510a039cd3d00e50a666ba86cd0ca2172a14ac2891375082619590768403053c0b2419f852e0cb4a46416f963a3b7459b41698fba41b439e855280e701cc8369067071a05bc024801d277e05a20cec11120b105a62c485b10ba6238c8a688e1228e062c79d95b5016e05a43f784bb0d72173410441698b12174c471914d069e1f6c2d982870d8644bca17407380e616240b495b516ed05a6039816f033a0d9c83693bf0b1205a414a85b10b12351cada83412bb22e220b4c38b02d106760398589009200742d885d311c2451c0c5954a80e705bc3e385cd053201cc315890880e7162402485cf05320e440b7832b06ce10d483693bf07b5003e1dd87c707220a5c09d837104024f44195819d033e003c129807323d50f6e2d885891a8e062c1a08b5b2bb22d5a14cc16f0b1201241ed906d20ce1f1c117801d016e16c414c85d287b70124836801d07b616242e7470996c20c9c5cd43db82de17842c483da8b9f00740c58b4887b716c42e988e3229a4efc1d7c18b075d0cf6326833c877f0a5c1968191059e521477243678092007219dc70906cd05be83383db06760124836801d0b6216240b783bf16ea1cf44038746877f05bc19d804920da00742d885890ba6238c461914d113e1d1a0b7c33b16860124836801d0b6216241df88bf11ba2fe40b78b75066e012400e85b1117e173c47088cb048a0a5ca468bdb0222062c6e08b5d0eb21a720b7c3bf17e60cec5a18699117e2fdc024906d003a16c42c485cf11ca20b4471886311c2451c46e8bf906fa0c9c0b78093294e55d49e18b5d050609140908f3b0662234a1dfd06d0b120e3416382448677220c2c4804920da00742d885d311c6230c1df8bf3103a16c42c4833b17f2227e0658ea717b61c5ca8943bf877e0912441c589009241b400e8bf7048a220c5fc87c5113d220e2c48882913f) (ReplayFast.packedGroup 6 0x1fcc3ac83578b6e1dc41ab8267170d1dc61338b888d8f0e34363801c8ddb162c0c546c78d8e2d641648b5a8d8f04440c583ad0aba162c71c8bf50ed20b1c5c4430f8c960c3a360c7db17ed1ade4038b5a8d572d045ad8271179919c65ac8bef167e09c45e5463f850246322c6c6750e01158e1aa958e894b16348e2874486db158c25242cf992e504c64d40b984e602e2151c36d059d08e699e823884a30c9c3634229871209420cbc43b032d051e2c9945280030004114413d854a051a010c2a50041036606c82a2813b0e8404e4019827a0062069c13d01a50c26184908c8b472d0c2d18b3c8b7f037496241f7850a07da2d8c431265902165e78bf3010a2fe22d1ce95166909be13780548963162c1d680bf09621f9a11bc2370d6e1b022bfc85f16cd131ea1a8b2c85d3131c17445778b0215fa0aac48b02a915a60708b868acb3a545e5431383422dda0b7c16f176907060e083128abf0cdc8204553816e089a1c1c3832b9d151e2e6816b054a03e40a344c98ad24e72256c6590fdd05f63a5817c890f132433886ec87f74164a8f90d2860b175c5ea84b517850b9e3ac93ca809301245e640f9871203e215fc5650e89051e0109067001e173403082bf13a6062c2c58587060a0ecc0a382e709ca2042182c1110316018415f89d30a2a048c2c580c7100e3f0a173c3890f8e065c18242bf87120eb4088818b0aba38e43ac82bf07660a5c19581470b96219c0e282ce857f062c2c582bf0fba2e242568bf4857f14542e68552828f03741d685b10a2a062c088855d098238e418a875925c6560c8f5402180420072057cedd057d0086833800f004202ba024c4b1175d00860078147009249cc40e858b00410a6604f8b2680430eb42db89e10ba60a64010854685330eb44f080bf116d051e0249273009e0eb42db85cd0ef248842e4920d0ff20fec3b885bf028e27841c280bf0f02045c5e140af85ce0a6406480c7009e1734057853f097a13547f2911d017e08da057c0af0b450b9e3ee82990b6e0b9c2af85870aee2f0c35584b5090d0b9e1d689e1017e151c11b863e853301242e68165053216ac48285c90ef20edc17345bfab6a2cb2057c58b075a02bc3c789e0815f02bc1e78b34828f0eb40a3914a8b470eb42db880702ba451c47084171a6634c41388c4c87f7168c3a583fb236203ec0b2415f8b7e24fc4a1894510d221140af481d979a063c5fc48119a62063c69b4807817e2f323c7c0bf179115de697818f1a690c16182891687e32d6c0658b50860b4f1c55282510aee0c12129c3910322037483b400f968a003c83383f104a5173e2c581bd16b90fc6007906719020fc4129c0610b9e162cada85b70b16174c470914716ba0ec471a94a30eb204241298b4687e317340b2878f0b161f1c1c4813b2b6a0fc45a3478f80c2173e4e98b5a87e309441f84197a442065a007c00f20cd008601088e0801f01842e68165001e49cc1c4878f190e162c2e78c2d051a1aa492f8837037a32222e7d273190e162c2db8c9d18b60a5c19585cf11c224b420b9597267231ea2e7c3b3228e40cc64492210b9e00723c7c389100e1e3c470914710220a34354925f106e504c2a38f3a9023201c3c788e3229a23842db881107660a5c1959033197e162c61783852b2e045c38b926f18fd2046403858b2b6a2d1a403d27316b513fe1c4833728e9003e030906d24e62d6440386a9233a4aec2d8881101ba174c47088e311ca451c8a088cb1186453441691d32b4a13fc40881111a8e53641a0881d0e2e1e7c0078dc118fd20768b387d318f913fe62e84ff18a9201e40e8b5d1876201c1d98297065640cc470878f16b5207640e80fb104a007425688070d621c5c414858b16b520a62db85d31a8e238c1a0914d0fa62d6a256c1110959209640e82990a7e201c25e93ff058520762db88112b6a174c40388e1228e0a6400e8e3706822d6c08b8c790b6e0f3c08b8c28853304ec3e38299114d20462c5858718f9201e62e8c25079e31623f8c26d13750e561ca810685471c4c15147078e42301a32cc6590e0d1fbe79a8f4d025a3c9a328c65126dd1a3619b82d283330664aa44671899219c214cc2990d1a0fc23edc76917151dbe3b1876f170d15fe2bf92b88f7b1aa45954795896a2f323bdc0dd25751d9e1d1894a8e8f4df48194745875a4e223a0d21b107e20cca6040b987461d14445888d228e057405c815a8e7f0e8c39dc5992b51020e05d805901050fa624791ed07f60fa2127c075024103f600380fc82bf0ec43e081fb0d6e02fc1a8815f049d1ca61d88763089d1a2e49f883f10d5069e34581a68d8715ac08380b506a61afc3f886470ded1a461aa8690818750041a993a5091e030c3f941f78762451c8a08d41294602dc08493f727da07da039c0e5026a06bc03988288d4b0d0c4084601821e0c84ae745e5840e463a2d6c15b228e222cad642bb86522b72123c3290d9d07de1dc889a808b0e6c2d693c50089049e2b582470576049a0cac677032a07da2eac4af2735163605f86a482ef0e1c39494bd230251e20bac17502ee22022c4c6a708ad13fe26c84fe8b0b16e49f542e78fea1fcc973864d1aea1e54294940e82bf0b9c0af4565908e15922b8d37f0fa505e60bc8e468aa313349cc45378b2e1a6404d8edd26aa11fa16bc29705ad145e07f81888473)) (q (ReplayFast.packedGroup 6 0x5d40ad800502b90cd62e0815a866711540208402860b10bc18241c187721e340e043178b7a04441f0400f801e1af202ec00f00b90c160078d3e85f3003c66c42ed801e2e0a172c00f16a90b3e00784be8593003c5f342c5801e2e5a161c00f17710a1e00784c48503003c5e94245801e2db2117c00f1675083e0078bc683f7003c5f441c3801e2fb20dfc00f175106f61d1847a80ef1e8c3d0807683273dc486981e52175062e1c38381162104f603a806708b9021e036845c803709f400d9175072e0e2c0b1406f8bb6160a036c5492405006e17c8087031604ec1cb801b11b204f200dc18b00de006c19a82f924ca01b4032814b095901be1dc839703fe04ec33694f911b205fa00dc2f925ae06cc1dc834f04fa062c47a801b003a01bc29c82f9016e50ac67d8cf719de53ac41e8f3a80df0b3ca158cb9147232da00dc18b07720e5c0ff813b0cda029417c808704fa53e40d987eb069e4a6442d806523061d3c119801b03c212b200dc06500de0cc40b5853d0a86178c11c801b175e1ddc5d095b91755062e30a82f8830b0c9c03941838b8212920b6c0e70b2613642de847082ab113c221879f2a49045e08b8125877a4d1a08bc6af27c9042e1a990868107020c0ad409d87b62d6a042c5912b5101663b183b12791013e1d2816c8093003c5f540458ede1b02010c00f17a62e4c5ec87df17b5003e83680450b9a16dc0b58547009e00845ba83b1001e06141ee8b2b076a0e3435a828716e608bc2c58385003a01245b4820f010a51345af40498042151c007804f030a0f7459586b516e60e142c58287071a045cada8b7129c62d7a022c0450b1600842a3804f16ea02745b740458b9a50b402280210a8e013c0c2800f16c22dd45b9838d01962dc4a098c3b003a2d7c042857f189d011602280210a8e2dbc5b48587013901160108547009e2dd2010cd3d00b2003c022906702160124010838d076a23a42c595b5170d042e83380450d6a003c027818507ba2d041be8287076a01243e083b100b22e2418c82930586043c41f8841250e0d4443f86a303f24d6417640f3a28e1c72042d141228e16ac6a094a327aa39a405b81090d461d6498d857d01e61e140aa4059801e419c9f48048808b419c02485b5009e061400780450b1600841c085d3024a238c8a681c30fa61c9c38f85b50b16174c471914d11c245040c586170d26264c5e481bd2b6a4f5473486b3069901160429067009201140658bf10f2a1be45e640458326419c0248547009e003c2e681bf003a091426a84bd0bae23848a391411a82528c16193d51cd20164085929f0c721d6c0fd86a701761ab44c98bf1167a060c022908c848b14fc04241fba7d22df20dfc049124e419c007941327d22e1a042c08520ce0e34a6a800e8327013c0c282c5001d0216024808517de2f5c2c38564810b419c02485b5010a105c182408591c24504042858717aa4eb45e1408591c245049ae8193010a2e120c9d3e9001d062e02785a282af504c5cd40498092003c8338287071a055c2c587cd0a8e013c0c594e30489012602481570b16013c1224049a0ce055c3e6804f17e601242c5804f2b421dfc47185eb1685055e0278b9f0d6a2fe209ec1ff077219b40a4828103fe0ee431f81bf0465027674a8b66810b3a545be4049809e02143548b428043162c2da8156801f258409e8021013a003c27885b7009e2d6c5ae8959165201243df858b07020ec45a7812513c2452c71a93930d261a6c085863909420cec7e6409d92c200843548049809e173c5ad402192c204f402480210d520eb42db81930a9a0b943e0818f05922cd45b3837d03f602742e995b5172223845be833306950b960278bf9179e12c45d841938316063c5e58bcd05ca2d9a0c5c04f062d01260c98961027a15341ab818b0cca162c0244357809e1bb45fc41938a8e258402787710aae2fe4a098bf4827b25840c9813d06ae003c5a8860516b50d5e0c787728327013c5ed8bf9027a064c5ba434b87661d1a164c58b179908be3a98b7282b313bc22f40bd821a02f40ac422784e6015205cc73f01710186088801c809f419c2a3896106ae01842bf82270bae238c470914706961f1c027801d04fe0e2c5b987db1e7645fc05b822f1621089e836814f00c20d5c2a3857f16de2cac2db95cb16e5018635a83c50bc20f141a583570f8e1aa43988061099e0444243858b059256d41138b23110e0f3a243c6a9090e1e545fa92bb0bae0c9c06e85b311c90f161a5906d071a53542a983c5096a1e541728bca878b154c836838d0b6e0f141a585d711c2451c16185fb17110f161e295cb167d154e1ab855317e1133e5f882c917dd0f3e5c382c917110d2e35a834b001e04f41ab8b7316de1dc41e787bc86970d2c2f0834b099e013c00e85578b16062c1648b58899f0184027801d0e622d6c5928bf5075a4aec19380dd2a490d2e1ab85570ef20074267858b0ce2162c0c595a106962ca2338c18b16ad155e267835705ca19c22a9c2e517dd133e1ab86ab17e10f161e293e0890f133c592443f964221e45f74357876e41b41c688e90d6a1b1c43e801d06ae151c5b987db0222162c2a9843e86af1b1c14380611bd61d6443e85cd06ae1e0c24385568d8f151c363800f0f1e48843edcb73193a2d7a3c7c01d0ee31bb45b946c7a0da0edc36392210b92) (q (ReplayFast.packedGroup 6 0xf9c25a888b097a53745c644bd896a20c45988b63171a0d4406e80fb0f962c5a258c2db16622d8c2588b8c896b450425a43e7837e0f9c49f8bad096b569412943e7837e20cc76e8b1702c22eb425a914711160f9c5c644b5837e1c7412944b196f20094442813b25ea2c5a252c3a5094a0dd419183c71116451c71b847087570eac5d144a58f361292157c161055d12965b193bb175912861bd824c882f105c1fe4497a352124e2cf9454890f4efc0b141a7a77e1f3450e81a688e3151400e446b8f9a151400e843b16f20c745d7837b14b9117e00a8138871f0e3c1634455a65e5662161c3210e420b0c3d2443f803a10fc08c8b7888832de421fc01d074600941bd86d52b0a297429c9147062a222c1e4826d22e6465409f8b62882f1ce483543f18dd2448a1f1c53d07fd0f862e08d0284e309c403b43db831e083a1b7c5c1041d08261c48208868f1c14342876d0ba109c6138820e840b165c461883326de039c26c834706de1ff2038c07110450806235932a811f023c1b841a782d60804024400f801e0592048c205281202441309183230a069a1ebcc210e4a307a1e8c2610bca09921e7c63d260d0f1630f818c876b19ac44a43818ea2040441c877720490d7e3f48b9b063a2e1a1a8c32d0cdd0d3e2cc809b069d00161c383510b861f042cb8695070e16240024357a0ba3de40959022806f1a5401b4353888e4c7a16bc39105ad0d362cf84da83630d343ae86a103610d462e1951880db01b48ef434f8d2a2bec2fe434d8eba0d3421784211ebd0d367a9842921bd0b26759930f00510ae605f937b0e8909461939524849b16f417742038b8e0d7c0ff82030ff64d1a0d7c769063a56148a393971116237a0c2c391077d05fe1d293b480e701cc2ad81ae827305fc126801d027214e45cc4139849a007408885bd02fe0b2409c8bf302c217cc590875904ce2e1421d818517dd04e6126801d02722fc40bf83b104a21eac590425182c20b22126c2c90a8a09345cc817f02722fc41648161087d0936164813917e205fc3af8352827309340b1839b272a0b22086c0e90e4a0c8c1d183750b8653749c284c1111a223c02681390ec2043443a8809005a0ae4128861f0b61094e29e801c849b3aac164417f96de094c5f7817f17e630ec5c280e106a105fe1c0871704a62fbc5b782c902fe2c840b0839317320ca4126834d277e2fc21a6c37b0c0e18c41a6888c849b0ca41d182c9022200749ca853d17e254c45ea417f86ae05fc0879221170905fe1c082c90b8e094c5f78b6f069e2e1419092f517321f7c90685f3049a2fc43858b57070e05fc39a874b17a90d5e1c0871704a62fbc5b7801d02220d3c5c283210ed20684281835717aa15745cc87492b562fc21a7c34f16dd0e065b7838106ae2e621c0c2c916de0df45f883a304a62fbc164837b06524d24a98835300390df62cf849284a7094c5b7435196ae063c5e4425384a61514164425385924eec5f8835117320dec00e85bd0222094c1778b8484a70d445cc832f04a50d461c0810905920d5c1be835117e6007409194a305621ac4272883f02c21c5c5ea88c3028e2c821c0c35717e60ec42e182c907020ed40b08b20876b0b249dd8bf1258a039c2a58bd48703043c0888b8507c600721bec75902120d5c5f983b10b860b249dd8bf106a20074091844f17aa058427285bf16410d461ab8bf3294620fc41982c927762fc40b08b211cb20d4a129c34f17e6528c8a3888b107e453446182c90782094c5f793bb06fa2fc400e83512aca2c841c988b517aa03842c883bf119d094e1a78bf30b860ca43188377167a094c261437d87820a5c16493bb17e20d441bd9565164222d407b8bd5119e16442b8434f859210ec5f791ab17e20d5c5cc837b06520d3c318435781f22d5c126c2c90b8e483435183b707120cdc1ec826d05122cf41268bc886a714f45ea4351a5ea2e640288b85286a00741a882c9108a25149d0854517dd0d46a108b84869f17045e44319a17e548485e40058d2a0012174c32f052e222c174888c85bf0ec4ad842c3a6ae1a944904283864603a456e414f87660e2447440c9845e0b240a7869700920e3c2d4407785060b94141807716b61f7c14180c900ee0b0c5ae8b4f02c22c3c16f801d28261c745ac883f09ea0fc216fc161161e1f7c5ae93ad127e20cc29e82fb16a103261448283165101de141828916520b0c144828f050609b403b8161018e1a5c16f859d019248441db93470b8e1a8c6ba8f051fd6503c26b86970f7e2d445a78b0f0b22170469d893d125a125c43040c9870a1a5c5ae8b51046e164422b407784da0a0c147828905860f441eb854b02c20b7c2cd869700ee110406493471e0a35d42f185d90a0a503a03bc69724222d645ae8237161e436403b86ea85bf1a5c0588fb10d0e2d32161c283051e2d5a149d02320ba09a609690d4829f1ae475582c3045e1a64164400f801e053c024400f848a0bb400783b7041e170413482df1976003e17682450e5a0a0418c82930386170c133882f001e150400e42df85da043c16482df0386189c107434d8ab64e3216fc3b705da091410785c105be09a60fd826706361d64134801c85bf0bb418c810f0ef2048c16f434b8b8254d219dc2c900921a54161415d8c461c02017c6950d0100161c385fd0d024fcc496802f228e) (ReplayFast.packedGroup 6 0x218479d851d093e083a079c00f0192059409d839320de07e4195829709ce03ec0cf926f012641dc024871709fe06440c0815f045e0e14112409982ca04442de8515001e03241958393027622d414080f303860ec4a51844f107e21143ac914d128a0ac49d387170132053c09c4099801e059439e8049019222d414085911b8a565c1728099045d03ce83781970451032617680c9003a146c0cd40c985da03240798779058a5154024837b06de0bba0cdc2ed28aa012428a811503361d6410480f3019205940078393076e0ce4251812307b201dc1078d530555082625082c4837f10446b2419b85da04540cd828122ca16e4107419b82ca145407980c9001e0e4c07d874302d60edc19c8123095a0b540ed83d882fb148c2b0852081e705ac07981fa82bf04e4024800f02ca1a5c19d919d045d03ce07980c902be1e1c9e985c90eb20bb40b283a928aa0124007813b021e0b0c14085a709c6503c001833702f9057e176800f05f2048c1908337208503ce06483b705da1fcc2e4801d05f2048c12540c9838605aca2a8049001e0bb407981fb03360a042c89421107e45340df822f070a565c3ea871701920bf4172815f041d06fe00780f303f602641ed82e483371504a1a801c81e730ec176400f801e05aa02cc5bd00b1003e107824501e607ec193800f00ee08f405f80c70d95003e007833102ca003c1d98d7a81e703cc1448819001d03ce079800f02ca0e3411794e304e204e2079c16509f6003a067c3930335032e9928482816b1c8424a404f809e02d40798209037e032c06741bf81e602d40df80cf819e2132106d41304a506fe10481bf0fbe12f45d84209841203cc5b14209816a033c58b94c1175d03ce0798eab037d03ce07980cf162e02d45d78e59174903ce10680f3016a033c58b944b1bde037435882090e6e0144123819113d5091e0678b17016a37bc04981bf176217cc3c485e307d103ce0678b17016a03cc06e944b041b1f745d740f396f20ea40df80f3048e00748e98845128a152c5d8938b175903ce0df854b0a7a17cc1c492ad0e6e0a6c34640b581e62d8c0df820d0fbe2ec40df820d0b3e524c5d68833016908365d78831228e09ac00e882b041a03cc64f80f918c508364189147003a474c5bc820d01e620ec49c81bf019e2c5c157846302722d8c46b862b16610abe41891472436319c6118f3a84d706fc29e826a841b2ec4135820d175a03cc4189147106606fc38e853d016a328a135cba5019e2c5c5d7820d26d62eb2106c1bf1062451c135801d0a8a06fa0e8c1d10b9503ce4189147037e0834079801d04d7474c38e8b7908762ec2079c20d037e20d44168bad055e09ac3ef8bb101e620c48a091470e3a34149d68d00855f20ec49c80cf22e22c5a135c0cf162e341c08886da841b033c58b883510ee09ac5bc820d175a0b2c0df87170e4618a45d7420d8ef209ac1068b7884d706fc2a282a5019e091c08081bf055e2eb41938331200d091e29e81be81e706fc079853d003a091c0df8831228e09ac5d6843b0e3a2ec2135c0cf162e530c13540f3856e155415b8247037e10ec5d8801d01e620c215bc1bf0a8a033c58b826b107624e48b88bac84d7091c1c78bae848f2de40df883110f608342f9875911e50836418914728420f8490e40b5987602d2067c04f02c206fa027c04f171902d61ef8b7881070e8c39d888b111a451c041404f816a50b40278bad25e6033c9df832918d60dec1d193492a62007429e8c64819f013c5d68329019e0dec1d08d39174504fe29e8a390039013e02781a7175e11aca1640b5819e50b40278463016a0e8c09c87332b5210fc2c8853d1749033ea1683c1175e14040b1404f809e2ec205ac04f176250b405a85010f8e0e8c5988baf06f6033ca1280c50792507c18a8b6304da04fc5bc40cf89760a44a168501175e118c09c83a3111622348a38875229a38dc6b2801d17424fbc95d80a9175a03741948df5174a139c5b18723056d02d61de942d0b8e2c5c10693af23561fd43f98c310c9a1b14067888d106652f405a8c40819f50b46478803019d083658b8379285a118c106888d175e1664598813903fe0e8c1e4826d048e2d8c0c8913c848f0b8c6478bad27de1102106cb17175e50b4231914d22a21c5c1bc896f166204e41d18ba30106451c44586070ce60f2418a87f116c5020e2e083a301064802067cbad08762de2027c0cf16622e8c0d28b4b009e310c1238b6301c20832123c26b048e50b2135c04f175d087e196821e819f013ca168baf019e091e3af8ba503fb14e412940cf809e2ebc1bd820b0782170c1778b7909622d2c0c78ba2809f50b4252804f174609ac0c78b7901c22d2a027d42d0caa12945d683c1009e2d8c5d0810d07ce2e92027c04f019e54241d58b30819f2ebc1bd85c303fa2d2c5d1938f019e2514a15884528422de2027c04f0daa0e945d78ba106f6462400a8939232a45cc407801b078e0c745bc404fa85a12945d6826b16f2013c1238b4a809f50ac027426b98762eb2027c5c3074a0ee407081b3009e12fc4459147228209ac0ad8e6906ca508a027c315064a013c618420d80a62de2067cc4322b644e2059c31d074a0dec2b680b30bd20834067817f068e49fa25fd42529ba0ddc61844bd837e14f45d6941300390f9e5d683e718762de21f3cbad037e))))) (q (q (q (ReplayFast.packedGroup 6 0x188430590ef214a56ec01c818d10921b440b8812500b64b6c11e8ecb1d66440a02dd3e5223a031c02d8fe482e31b44310911f2236189484681710bda182c8fc911d0c7a1a1402d85a51fca1c1416c91212206570c40a416780720fd207ec64107dd03be2f1800e815b03bc1a680ac81df178c05640cd80c61012056c0fd03aa07ac06586250c4619d433c908d085202b41b5862f10921b4411940ad82ce032c0f58623251e02b42098f50815b4a3c2038167019619e42f680cd015a109c0959018815b032c0ea928f019a059c31281eb0c4610a484680fd0c4219e433b860b0c5e086442891dd015a0fd427885550a6203bc27c87d881df3fec7f7802b203902b6056800e819b059c31280cb03d6188c214908d01fa18847b48f6d1e4a3cbc3178219056613e4066884f10b2209c05691b901dd059e0b386250196423407e81eb0c4610a433c836b0c5e2124368836486d71104873436581fa07540f580cb0c4619d433c8233846619e433a80cb0c4603f40ea836521320abc84e43658e060d9496d823d1d96440a1b2c36521d108ce7a88f5d1e7a11a4765823d25b5059e33c86770a12188c33c85ed02ce123cad391c9001e14f41f441678cf20094119816686b314b420a42338c4a079c310867506b20dac78287e104661ae20b3c67908d503f60f381eb0196188c33c8677072242b47388f431ce6117494790390256400428484830c46079c0f586790722032c8568f4308ba4a3c81c812b200217b4247814b2b4e472407e94ab066e14f40b343918bc60d3633a949486132e6c5ac8273027102b623681d503ce07ac06586250cea19e433b84d1211a0c241058449078636ac42486d1069a02b4241846b08d24b6c46c801b07160e4419f446b8bde17b423544838bde17b47a182af216611aead391c92bba4caa056c6790cea032c0f581e706120d34a62846d09a217b42d0859b015a472422e86790cea11b426886210c4607ac2f681e7298a02b48e4840b0c4a032c846820b1b56212436881d50cee11a496d88d907221dda234c4691eba3cf48ea8f6a88d30abc1b2870321390c26312846d09a2012431085ed061241ac23686b888bb3d0c15790b286131104ad391c90a7a529c1848b36888343f41578f68824b00a409292da819719d40658138852b0b0c7bf40cb8cf20b2c0b28bb30cf2110416584a90c46188433b8873091e032c5c882cb17960b2c32d8329052a28c45e14295a5a6330a065c6790cee0b2c31184a9001e2f2c7e784690b02123c4398567088200943108161163621e4a1b8b6717860cdc14a80ca8883003c33c82cb0c4241ac5e6443f809243ba21bd0ef1ee20b8c88b4435886e10d416182bf1e9510de8628f4905c6434221acf4704f2431a219cf4d21920b0c8694395a0a60b0c8244365855e0b0c87f410786520d92061c3950d86041c2ee856b018510c69bc930f1e5a45e2217c42f05360adc7ad442f9eca0b0c871440b881644047b682af21d510b615f82e31ed910ae98793790fed0f5e1eb8c0a811f023c2c14429a11a40b401c8f508817102c87082b71ead102e161840a86670ccc3f94427a1fa55fc82a41d186560e2414b955b051e462c0e8442583c60b52211c2710f4d108686890c50556432a20fc4110e01106e7b882af22050fc637383f08823133400742f58716112449281ff10aa0bd2122c6e70489102e7b1829b1ed9005e0bc86bb002d1026751809887df0034175891e87d722e416743e9829652aa1f3c00708050f861e383db896a222a1e7c83f228e08b444584d2877f16e416643ab82c2003a1d0cb3f166e1ca45a1438f8b860fca1c6c3e52afa15d21bed43716190bf60b08b0c851b2fd45de8b2317ae4f0459f40ff86720a344b2835d086a0bf41c5800f02c2153c2a585df0bc611541be80fe8217106c04c40ff86ba042c38080ff0f660b4a1bec3d30bb219a4289436f82ca09c4377436586ee1d9a1a3c54b001d0cf62ed800e8677003c33d8501162908be38b87250e422d841178b9c86670cf43fa430585620aac87542f9883e1982167c41f059d0a1e20f828685db107c91a42e5883e4962027c437009d0b8e218804e859712cc02742c58956013a161c42f009d0afe216804e857310ac02742b78852013a158c427009d0abe212804e8557108c027429b8842013a140c40b009d09e6219804e84e31974027426b8b820ae2125c3a32589091e2e082be846f1f8c11b4245805a0c1205ec5c10179016e02d83ce8373124c0dc42418c460cca117c37d001d08a68d5800e83ef170c0fb40fd802603f2112c545103d086e2a2800e841f039408781690ab624ba104c2190c32090413c886f10da240436885e683f71a3c2c141f98a7a003a0e1cd6d162106c6384819f86460ca45b8419b977a0ca45c74197a80247220b5c1110c4d059625c804e82bf14cc04c414f8812013a093c045003903ce49480f31f2208647d140f3842e086c84440c982ba100a04cc45d0362013a024c3ef009d003e0b58165001e032419583b30726012403b83d88093012400e809907b6070a04cd221019101260b2800f01920cac1c9813b013207eca0981c320de07e4079804907d6049c107826d00ee519409c40f3813207ec0b29413038603cc140800f01920e4c2c8814f118224b41df9477045d053e2c887bf09b204442de91471196) (ReplayFast.packedGroup 6 0x1542cb95b11c6e20fc4198edd0bc22caa010c225003a003c2f987590fc60f0402a854b009e00841d4844e809f0edc0078965051e04e419c8389044a00742f987590f360e1c3df8115054a0ea42de91d3062e4b1441f88431082037407180df1066453420688ad10fe46846f79479012e1c5c1698291272e0bcc098851f02fa137403181730c86198c0c188ab12320b9412a92f102ca013a02ac0550b822eca02ac00f00aa2e3c0598bc10fbe2efc1d58b19017210ec5bd83f30a962ed205cc13f16ca01545c783ab1632003c0598bc10fbe2efc5de9437176a02e45bd922110ce0074147811103a204e205cc13f16ca003c02a8b8f01662f041d58b190fbe2efc5de9437176a059c08781390a7a0742059c13f16ca02cc5de8e2f177e02e45bd8055171e003c2e183ab163250d400e853d07e62ed2059c0b3177e02e461d8b7a817304fc5b28055171e0eac0288b18816704fc5b28055171e0eac58c87dd176a30ec5bd886707be20cc17d8289166501561e0813f16ca02cc5df8e2f033601540b08b19027e2d940598bbf1c5e2ef41bc800f284a222c44684b5106603d2059c0550b86058458c8975017202cc5bd40b981722ef402a816116320de41d1813f16ca0cbc17483c904da045c116811b0d162d3208bc16116320de41d1805501722ef409f8b6505d20f24136832f166654f4153811c817301541e0879b033607f202ac16116320f0409f8b65001e2f041148bbf017204e42318b4d1766015490d826d079e556205cc0b9027e2d941148bbf02c22c6439f821f166502e65e08161163204fc5b28b7b01722ef418f8667003a045c1148bbe822f0e8c181800e8173058458c8205027204fc5b28975001e38bc1128bbf003a1cfc2de8119166602e4333824b169a0c5406e9383022d05860078161177a06e45e0843b049a2dea0dcc13f16ca05845de8e2f177e0dec0298b7b052e0cbc0dc9147206635041dc81fa837304fc5b28161177a38bc5df837b00a62dec45a8bb50b220cbc14b83a30782222c49683c90fa61c5c0708ee52ab10586007832902c22f040fe8bbf0372222ca12837705f106e609f8b65065205845e081fd177e1f1461d8b7b282600741c9813b228e528c08483231192081c0e081b8864705845e0914703f635020fec3a3001e54c430383db1769058609f8b65001e0ca41c985a102760e8c3e385c7049a2dec14b83bb272a2efc51c9531003a2ed4271808e827f05845c781fd001e0c8c58c8325176a140409f8bbe864b07f40b0832316322e3c1928375050600741a68bc10b8649fc239810c869b09349108b7a864719ec0b0c00f02c22c641918eab177d0c8e43c81fd83fa069c5df41fd977a003c0fe8bc1087608945bd801d0b7a1ffc58c832302c22e3a0fec00f069a2e3c3af81fd17690d36007834d003a058458c853d29d22ed21a6c5c30762003c08884e102c22c62191cb19049b4efc5df837b0646093400e4323a77e2efc1cf83c105b6003c1128bbd06be0c0ea98853d17690be69d78b32840b19ec0b3c00f08c605843ef8b1909fe0812033c3a30b5900f614388bd05f1004686780111eca04c400790150bc64ca421791028023433c0089015025a4144033922d007600fc0208fa52116438c30f8d8910a2477400783030bc613c4881847702cd004601e92e1265213cc008806921c63f7c96790a11f4a003c19185e32216440c0f481e308ee42dc410908a8647003c15f88fe8607003c2f19103057e442c0f181d706062ed41628bc28607003c2f19103057e442c86780490606058458c80e7202a0c76a5592e086072e3c0cd831d06461ebc3d98b7b0f6a2d9202cc3270e460c0c02c8b9e860708fc5c9800f0a92003c2318b4902220c6c4158b9116ee21040a78e4723421d640be42b385fa2cbc157801d167e003c181952b069a2cdc19482b316860e941f042b3a4422cb4ae3888b228e0aca1a6cb3f05fa2cbc1818b412a560abc00e936d1272203c19493570eb20d3437d8b42869b003c9109347165a0e743784303890e0bf617e8b4105ff3aac00742fd85fa2cdc59f800f02c20df217ec2af05db07e400e42b3a43a170459a42af967e0acc59782af166e0e8400781610fbe2c3405a8b40855f2cfc1598b2f001e0abc59582fd05da04e428a811103a317cc1db85c70bc6152413881d120ba0b7602d82dc83a30e2409183e505fe241c181886703a248b4207809885fb2cfca098b4285db2cfc1598b2f055e2cac147886705da131c5a142ed801e0a3c43385152422118c2a4930f16522cd4063814f0222048c56042b3967e0acc51c8b4085670acc1148b2a85cf4edc4a288452b090ace1ba9349167d0abe19382af001e0acc5a087df00b22d0a159c327055e003c1598b4302c217cc1738b0c85670c9c9e682fc855f003c38b87230c522d02135cb7d017e2d1a04dcbbf164a026c5a0423d88c6003a119ca391799086618e832916fa10ec5e5420597662d945a68741177d07ee5d980bf169905c6087826a8287435486482ab219d04ce2c980e709b216ec08883b10e3a56c42278443107e21043b58833118620b48d0814309fa04cc28e82050c3600cc15782ed10021caa092c04908f9023e04781fa8197167427b405b819603bc3118679001e016c0eb91c1015b106c877405b81de02b406586750cf219dc312908d0c46)) (q (ReplayFast.packedGroup 6 0x150c00740a18b8e003a04cc5a1001d02462ce800e811b0c641f886e5222d01be24c863b01c50116007859d0c8a17643664023804601147b782bf1eed011617182c32229008e8798f5904f243b200cc00f02360e5c2d080a5036606d4011846307ba01142e2806f011a21942ff87c9012214f400c81028123003c3e485ff0b8a0f741cb85a12b660064050408d8cfa1dd4046406f801e011401193af023606d405283970a7a1514048875129ee028408195b2808b003c01183dd02360e5c0228231039607242f1806d022d011608d8023008a06cc09181b5072e028400793af03fe01bc048d45b0396023646c810480df13b4150871529e6036c287825d0e361d42022c00f07ba118c0db81b504fa06cc052839703fe04ec3c987990f921c441b8825d0f2e0204466810a8047003c0118545001e008c08d81b504fa0294022854b0a9e3a8c0408195080603bc04b40458236008c1cb81ff03a6071c0ea85110152003c08e854f0bc61022011c11b036e06d40d980a507560e5c0ff813b068a0cfc099802300de15e42bd837104b606ac27580d709da1e64022406f801e0eac13e8133023606cc19f81b7036a02940378793102a377c29e8543080604540a1406f801e0cfc1a2839700de048c8de95b32576003c29e8543245a14cc2f1933d022a0262037c00f008a171429d8543010207b2011c00f0266046c0d983ab067e0d140db81b504fa0e5c0ff85a102760d741b480d901aa04fc451802301420244046806e827f003c05283972b664aec05082a10f22011429e85e30a8604fc040811508690116022801c8267003c08d81b3072e04ec40280d9026656cc9f2800f0b8e1f1c0a94133872e0ef43e3811b036a09f40ff88a3014245d2094cb750a722e7a08dc00f0bc6003c08d83ab02660cfc1a293bf0252150c2a4801d02831d4409181408253046c1d58133067e0d1413e8129072e07fc8fa81ff119a10ca099c133075609f41cb92d322e904ce007811b0a8a048c13e812902b61ee43808357287e04cca7a415b801e15140a4c123095904a600793bf02360eac094854f0a86152400e8123067e0d143a881418eee044481f4129801e09f4052811b07560e5c0ff820b09e60204916826504c201ac09492bb119a05042f18149067e1ec43db81df0f361514188801d02b6058401c8dab04be212414d86d1209e427c006910882c34124879851921bd056e0ad81610562044482241618222411a0adc2bf055604448264149801e178c95d82930022051615883fa82870d140a14129801e0ef41ae8013014a046c1d581030252152c29e85070a1e0d1419f87930e2a050c02d814923f105060f1945a827f480ca2d41338dd204e2022c0450222410208dc00f02360e5c2d091a882634ebc00740b38166015208ec00f0a96153c11c407184c601c4130410b801e178c3d7854f0215046e1cb801b04fa02a48ba4117a366026208ac05b0d0503fe8be80071f2503d67bf911b056e4432076c29b056e0ac48648f4d21aa4a6c95e8424804702940da802281c70fac17240df851e058a05cc28b083d02be15980af00a902ce0b28138815b026c18786828137016c8c54097885e02b2028c037027201542fe892d228e01440738b7f00c70ea4087815b0b822f0a028c037027200bc02a4037804200dc02883870002018c5c5860117b5018e0078463018e003c231838709fe050441c87770ea204047db8063041e09aa031cb5f0c022da2028c00f000201542cb80ef0a7a0074091811102d2014400e811117162dd409387930642157a028c00f00aa152482c82c509fe2d9a01bc021001e000402a8bf7170e484423186a316b22f2c23080370a920b140b8403780022f2c2658bd68043008400085c3001e00dc5c383f3286a094c5eb4037801e30eca1b941304a62dfa010c00502720a3c00780010282219c1d88021041a0e02010c00f051e219c00080550b2e05045b894c12b6220c400e91470a7a0a341e182f509d1001600280548003003c2a580970272008400780550b2e000401b8b7f16be0dfc076814502ee20c45c491470fbe2e2c38e821b003900de000800f0876025c09c879b00aa165c01b87cd0c521c5c10d801d00a22f6c16f8b6880a304cc22c8b74806f003c21d879b00a200dc238405197b62f64002c3b1000900de03183b1000a04ca000c0970272003c3cd805507120ce471780370876538c10d801d00022f640998bf880030ecc1c480510d2a0e1c13682970b2e2f6c72c883b12721f5c38b93a705a2060413b800104422d0a01bce2f012e04e4010805516fe00dc5c44097851e19f40778700809f153c0074021801e152c010804f012e069c0a08bdb17b20ea408794210b864b1441f8839106603fc0b74097801e152c09c804f004201542cb8bdb075200145ec94211c5e20fc8ae8b6880c72dd40bb8bf8809f039c0278e2f06720e24278802105b6003c0a0805501f2018c07f88e901620d742a784550092025c7c586c9071e026a04bd4ab0cfa0a3c97081f50dea46fc40b946280c700840278e2f01f2025c19c84f10282015409c80630512064428b8234812f2d741c78b5a80c7018c6be838f1681018e6be8b42809f008402a859700c6013c087836680c7050427881011b0a003c02a854f09e2105c024900e809f2dcc1c78b748043089400e83a90042) (q (ReplayFast.packedGroup 6 0x41c5bb407580fe10440d680750959017e05380a302a24efc411848b0116017c0d683f903b618b41518750811717c427682a102de553a044c01d01421f1c04595750b061c3c277810b0e1a1c4c16983450281016602c84110e020a3c37b823d0f8e008c1458d490112037c0a8808f067e0bdc085408f88221c0402c8023014202a437b80a5003a0a2c06f8151051e4b4c11e80891a9207940ec80c7062a09b4196833302461fb4aa08717011e034c3c0876904d5034e7dd8f1f02563f0a047c0c7011e3ee47e0812b1e39023e3c084b706262e4a02cc31508221c04052801d051e09b437b86bb014202a411e87c700461b5414581d9039a07940d593bf018e06d404780170776042c19687590ea218b421c80d3022e0dcc0f6813f0f0212dc02c41ed8ece1f4209fcfe71fba3c6c2328fd081a7053406991e8811f026409d8315003a02843e3833f072604cc06e80f1057a54941ce813f0e1e023a0dac099014a032c082843907f205bc19f812300f2033a0d5c41101be1c020c6d53117b505e6048849082e7443c89082b71f0905b658d82ff00422f32007c3ab00464efc1d88b91179a2f2c1bd83292a6250945e1817311150006007800102da2f3c06d848682db003c02a800101661f041d881791636165c052801d02da56c45e187dd16cd05e60078055000202cc03083b10b861f0471b9413107e2f2c4618e2f27f23a9c5b38bc30e2e163c074846f0599013e1d2861d08f6005600e81f91785003e02780548003015402780b3002a04e45e68b1b001e05e40008bcb286e02a45e14015827201540278bcd001e0eac0bc400f8d2a16541bd8d65074624e400a880f0dc2181c22b800f179d0186052801c809f12bc09c402381de01843db87b10f72013c10d879b03da1b5410c82391d460634011824b035608b40da81fd04f20b8c126909883fb07f47b8422d845a08e20d5c6110c1e06ac13c90ea849b18cc32f92470019092e03087b9043243d40f6821b009e03bc03087b90472063411a80610f7209260779116831b0794035818c847301843dc8219009e07ca10cc0ef00c2013c3dc81ed044208640fa422183ca1c020fec2bf046107b607780610f72013c10d834703da088411c91171ee20b8c0fe90ee847308d40fe8230846b0b0c15f8f7884633d6c13c90f483db03bc03087b9009e07d40f2808d811a04e20ced50300bd0656073819480c307b4030819c83db07b4116c04f04f5088610d8352841f416415f905c833b013c10d81ed033a083c1a980ef036907b60ce804f03da03bc03081c683e703bc0fd41ed833a013c077809704360f94027922c833b03bc10c804f043607cc00e81f5008248b40ce811103da414210fc11120a107ce1a392bd048207cc256421984360d1c02781fc841f086c02795a680c3086c03041c7838e41420f9c21b07ca013c1a3955703e508361078bf683e70d1c99781f307ca048c18388eb0f75081e147815a83f707ec106829b057e442a0fdd0ef040e445a0cac1fb032908461278123053a4f620dac1b5072a0b8c13c9046841f2c8c0108bf483eb08440fa820f056e3de2108d11722060ae47b8420f856207d2102c2050841083687790e3056243d2103c2ab22050816102829b057e4332102d0c70562430a101c7510815063697b86fe82cf0fe40824027804e03bc07a40f3846a03cc159403181de009c0188f611ed20ac47b94031806209e415b91048063444415c90fc804f009c07782952235009e0b38031040a080c87b82072382429c782827b1d66416c895800d10ae475c10680d50a4e07e40958489265e40847d6908f11fa009c30585ed031a47241528718841b09ec82d81fd0a1a04ac8104207832e43da0b3d0f70802059c00391c90bda07e41fe42059de63ac43118210840700c47aa8f73032f188cad391d1000e07e4201403184063d5410281f9102608140fc932f1e6e184c2998f330a6244ac293821b01aa14546af8f0509123c5c8e080311e7e003442b91d7031a0a9407e8f7d2566065a07ec79d01f908167518f3f01de07f47b483470a163df420e8f1904f63acc9878f3322563dec175879d0492127466b843118ed080e13c80ef223507f68e584150bda0f9a0e7d003080e07a40e781e5202e3ff480281fb0c86010491684f31fe23ed4949849b10ba22a408880cc83f707ec15882bf201107ee809829b201907d688582791ec907b6158905c81fb1c1407e41d188ea082208fd4f7053e047a0e4c6450229071e825829b20b107061d28940837301eca7a827906ad01665cd8b9d00b22d820d3c1a703720afc14d91068373438415890f0832b065480b41b796922d6c5a883a30c0506d67978f2b057e3cc20d5cf75085a3d5a0d3d113060a44020cdc6dd0dd242ba0cad0110556402a0c8c2c500a9060e0fc91fc817702ec5c841818f162fe20bec2cb027105e602a8139095e2e420bbc3a5002a24345e6400f8432003a065c0cb001d005e00b800e82e712d400741719f9e003a0b7c179001d059e1f1800e80db01b400741658592003a0b0c203001d056e1e9800e810f021c00741538aa2003a014c029001d050e34f800e827f4d1c0074133856a003a08ec43b001d046e2f9800e822f56cc007410b9c8e003a082d281001d036e3ef800e81b3484400740d7891a003a06ac5c5001d02a62a4800e814b) (ReplayFast.packedGroup 6 0x440c877908d217642947f295e10416085c0538faa807300e4871909b1fb60b8424d8111014100e614d90b7211642840088fdf0c3e00e4170846d104206a47d2885707d2469c47c4035801a00b40f58013007a0fec20c8031025a405414d900e8063433c14d90c8805b003400981fb00d60204970803b007e00b41fd892b03ca074c121402d802600f400681fb00d64b84016812d00620afc864892b03ca1bfc0cd81388063004c00681fb00d64b84149892b03ca449437f90bd0dc204e2016d00f057e408a009c00d01de004c0f581e504420232009c00d00820204034843d006203bc01e8013005607e412081ef04da00b40a28269039d004e990800d008202040348013087a00c4077803503f235bc081802307560c341af808e806b008c9804031a65e07e4015c02b003900b680a812d219d00ae088803c801b03bc01e800d0cb607d401580311ee20afc7ad865b03ea008c01685550a2a14c47c291c123923d0495980fd1f0500c601e82e304f243bc7599121006236e488f403184f200b401185550a2a470407e90a4805b07e420a402b801a196c0fa803d0bda00ac171827921de23f40dc402b8cb607d432986570c9e3dc47c08f411f0a0afc36e8f5b0056061c7c1402b8bda17e4011850b280208a43a6400d807a00347b88f79005600347bc802d1ee2008c08a80311eca01b47ad802708ea0152018c4070146060c217402d801a3de401181150daa35a47b88025012200c42178f65257a188c01680a3095a3c9c0f0852901aa079c79c858301ea3d1437e803508ce129c11d90268063008c0068f79022a1b547b881971eb647048e895a7001e0b647a081f91e3e12747c086f3052a123c7a283e903a212b40f08f388057192c32286490c8e3d047c08f6502e60bac24c8519014100360159117001a4af4a7a402d832e008c46d80a301aa07e4045853a801b025c75991212b4e07e48e090a523a243bc016803d025e53d400684330e32215c0f082a523ae0f14846402b807a00ac0188023012e016436a864906b20b0c75e8045058a47048e895a71d660b6484d801303f2149c7ed849d21f21bcc01390b102560824807908529561c6442980990dae503c1da4045812e008c007805880630adc01e92bd006211b401186590256405402c81d50daa079c0f08fff287e1bf47fc93451f76082401340319f2647f400381f9025645f480a402b858608c40159329037100ae1618231004600f40159301037100ae77d81f5004a03540fc85310a4e122499791271f5e42448e080312152186410e802a807b00f40779058807b0114825803d00ae188c02e9051056e3cd401192bd2476075c94d8ff303f240d483180a303d6078c04d9043015a40c416a9065055a18da02ec057007a01140cb904a80af00f4022904b20ba09e41588f352052414201ec045007a412a022c04500ba0fb425482c3038e106479a404581563cd402e844520a201bc83080cf07da12a402b849b1f86011481d824520bd011637982570089015e067846d00ae40c4767889d11760b3a02bc057019e11b402e81cb206a190c071406f80ae033c236806e8157116c02ec05d019d010e02195950155017606980cd00b9034e25483ed091d0336066905c80bb12a4107905d07da034ca568fc300ba111c82840d38952083c82e8f35019e00b4236922926460a1a067c05508ea417a036d1fd03f203fa01ec4531e6a112c82c843920a2114482e806d08da10e4828845120ba18d4225905920be1834371803c80db01b48188465019b1b8c82f40cb82ca02e2061c6d9028d02e600e80ef004615540f9850d03ea3f2c020821f03ea020403484f300f60a0405c9059203e3f94852911b025a434c0c981df0f860f5484640b98562044482e40a7829614ba051c01d029e003a050d2bf25560332047d0d301da433a045d56d099101e6433928c80e70cdc147818903c61c0202dc1f924424a341ff922d02bd00a604d81c9005101663248114809f0f5c3ab87071811005609a834901d5003e0078bcf002a013c14780790f3603bc00f80d90236036c2aa87f91d66057427f805b00e61d4402c81a680e703bc027828f002a01e43cd801f0aaa03643fc815d02363acc1d584ff00b60404659819518090056027801509fe2d9c027801502361d640fc83ab0152050c00e8079064e023c04580730636303a047c0a1051e03bc00b833100b60574102408b82223352027c1631722013c0fc801d00f24efc11940899e3e3f947ec8fdf056207ac7f4404f82c601e43cd8015003e08f42aa93bf244221c403a4015979e003e044800f00f2013c5c8816d24e62f34a1b9413002902260078b1a80ff0c9c1e6407980462f2a03acbc30c062f3202fd4df0565016639287231a61007e33f807508221bdc380823d018e017c02c80a5003a0a3c13686bb0152008c00f80910196030c082816702c610e4229816f02460504067807905160714157808b02323e3c81e821d2055007e03a841100be016400f805480eb017c2088701014a007414780a1015208f4011835f002e042c0b3875900aa06c4114807509b204442de916511aa211cac28b9d1692091c5c8407597ae0ca45c9405f88221c0406f84110e020a3c05c86f71a92016405286bf0d7602a40118099277e4b4c0a8808900be01fc03a85f102de0522045c2af170e)))) (q (q (ReplayFast.packedGroup 6 0x4240054013802e0074a098012803f000c01180ef001a08447e581f5013605ca00bc013014a000c0068109250e4fa411b40138026005617f8bf880270eac5938013286e07e45ed401380060ecc00e83ab164e00d45ed801317f221e45ba8389052e0cac72e883f1e7620ac05b8b5d0d3a066403b81b30059004e01a8bdb2b6e1f7438b8b7501ca0052004c0090026005c00f8b8b0642008c02e83a9021e0eac59381f917b6573c0468387008a54245fc401f803e029402e401f80ba046c29a800c802f008c5fb802307562c8c06d8bf5170e015c5e580170b820fcc0548bd6802f0cf401183ab1646046c3ac80db17ea0ea490686a31796170419a83f3108621045eb880b2342001c17640138026008c5cd40138006004c00e8b770ed20c8409c9539034221045c988090152108a009c0a500122e7c112835f16ee2e440018225173604e413881f9172608bc3d4834b1241004600681090c4d002600181390046002402b806c801300440848c3b0011004602e800b814a0032004c0030272189c5be4007800605f40a7836d0a49000e0038003050a054a003c009277e001c00480ef000602941f28123015219fc00580111fa6034493a814d0206093c09e8297065a021cac482d08023002400980110756000c052801d0266045c1b9802302ae067c52e40138016001c00180a5075e0a2c0a940118012000c1d5801f0046003a005c00300120eac00f80230016003e0478bf88017002400180a5001e15cc1d5801d0152008c01382b3034a055a004c16300060a3c0a9400780560294001c33d004603bc003807b0012000c0488059001607e400894df058e0cc41d988670ade0d541ad8751053e004c3488563037614a40ce4013812214d4295830b08ce11e2008c0ef001607e4003800d0a664a3402d8040801701ec051800700b20eac011805d29be0b1c19883b310ce0d5400693d9071a0f9403780f2800701ec00181f9000e002c751805d06620ecc1088fc48017000c0fc805d00f6000c0fc80a306620042001c00900f60eac0018bd9163a008401b801717b5002617f807a800f0a3c03d400381de0024003800b000607a404b40038026002c00380090cd619d401c84f1004603bc01d804f08ce0094034816324e6000c36980f90eee080a034c007007603bc2478009007207ac0f1852f0fca058a027c0ef02e100ee0078191000e03bc21f8054802713c4032400b89e201e2003c00d007213c400491fd2aae55b400983b502c6001c005802305fe01a409085350ea2047a009c0ef08ce05e2004c03909e2004c004807d040e058a004c00f007213c4009831d007606440458013007613c402784930f8a01940f9924900d602242fb8081188a0024100404f809e004c278802301de54cc92481fa809f00ec07380e90072004c450800f032213c418e802301de01cc14581310d1216bc027804921d501ce27880ef001e00ec0c880390026228418e86df038601cc0b1403b8072004c01d80ef091d022e077901e807700ec2974089a2c2077203cc00d0a660192009c4f100264cbc03c91c103e201ee01c8162802703bc009407981de07d201cd3bf007101a6147807880b703bc064405981de163201dc28b02b5009607786fc802f0cf400f9221002e19d41dd842b03e60194077815d051e00940b14039875600e401d803f87620e8c5cf403b807200941d5823d00460eb40134039804a008c01c803b007e0164034808a80b3008c01280ef001a1554299805b244247f49468041a45a025a01fc055004600941d580ef173e2e4c11e8049001a155402d922123fa2474007803f1fb500ee0118039004a0eac077803b173e08f4006800f018e00fc2aa80412442527201dc02300720094077803b17ea2fe4194823d001a031c35b85550a663f7c7f282b7011100ee01c802507560dec01d8059269237d4194801d17b6181c910888b16fe0d2c0074059804600941d58bf70efa08f49c38027001e09bc159403b804624b449c9147101e38dc303801d06be0ca49108bf6807300941d58059004600ec01c80268077008c03d8c3b01422ddc01d80a780360aca050cc3b0daa0ca40508bd9171204340708b7281430a141bd953107ee06cc5bf407b8b862f5c5cd8bf506c20dec03d40598b8600941d580230072009c1ee82b300b22f5c5cd8bf506c254ac03dcb7105de15a202cc2850b861f8c61d803b2a560ca41fb817f03660164a988b8880772e745c98b77070a4db40fb892c804f06dc5ac4025804a09ec006402583f2028c0128f651f960032012c1f9004a00ec19e8023014601ec09d80ef001e02840c880970a0a143424492bb004e04cc7d282b31d32087484540a181de440a04ccbf7164e06f45ed408f97ee2e7c19483a314720bb4045408d81ce0bc2045cbf7031a2fe200ac32704a204441a0801480df537c0d1406d8c4e2f2a034c32917ed0196011855480bb048c0154057821e2e1a022c2b3008a015c1c1805996fe1d945ed40578ab22c9a022cb2307062f5a020c00d1e3e3f9429982b71fbd00fe05f8b48807b2d441398b9280773cb40064039831e003a01ac5bd0222039c2c981550682030cae7879f0ca100c60888066805b099410983d0802710dc11a8230801b03bc009800d007a00b40f481e303ae07ac01a92e100d6019401d8039006100ee970806500d6) (ReplayFast.packedGroup 6 0x24cc49a88c51162029400d400f8276002c5c887c70b82487440d800f16ed006e001800900aa165409c86950166049200cc00b001201545ce859500362d8400c889716920c04496401b8006002c09d801b1726002402a8b9d0b2a04e434a87c709ce03ec00f883f1082453443f91890f9e0d041a1871711ee2ddc3aa822b05ad007e0059539105622145a4401b8006002402a800b173a165409c86950f8e08bc5fd81a10f9e2d845bb892d110a451c4158b4880174bcc9df800a802f000c004805502720aa45ac40138006002402a8139164614dc159400b878219ec0018013003e0dec09c800900aa359449691471272203c00b800b283e044c00d8b8716b20964053401b800604e400480551aca24b48a385412b0a007200bc00300160f0409c8bd7163a0e8cac2954d018a507c00e803d16d203dc5bf40138006002c09c800900aa004ca2b883b127235945fa8833111a0de4111836316822e2408e801b17f20274a3840138026000c09c800900aa2c946b28939101e212c12c941f02262c34589801b161d004e001800b0012015409c8017002600841bd8d65125a24e440780231cda014caa6860716b202545c340218006004c09c813b0016002402a8bf5179a06049f386271682043c00c817b1711005e00f83a3002d007e005802317e9005e001800b0782002402a813906f6359449c880f003e047404283c90566005c184401f800604e400480551aca24e4407837b07820f1c011835e8027000c004805502722fe46b28939101e004c00f827504e62d0c5ae801b0899007e001800908be0152009c3c1007d003e44280188017000c0078009065204e402a800b00260dec52a8d64802f002400d400b8006003c00481390f3601543e6800b0262125c159839b04462c72007c33d0006003c00481390f3602a40fc8271003a005c00f802517f22e241dd82dd004100960018025015204e400480550d2a3594487836e804b000c00f8139001207e400e80a904e2005c007879b04ea09cc15980251716006c5ae402580061e6c09c8275056609cc054800f004a045432386451d1647dc5a34025800604e405482710012008600180b30491007e001813903f200740548271002e003c3cd8021003e09d413982b30732009401480ca804b000c0048b8b16ba07fc0d983b929f201c446681c903e50086136801f800607e400e8139015209c4194879b0796223c083880905661ea41cc94e0802f0ca40e0400f835e00740fc8003001e1f34005839f065204e43cd801705660854445914700c5005e098800f8006002409c8055001e06fc009c00b17b1003e0d782ec801713c400181390012015419492f307464efc00583cb1122244400980b300920dbc02686b916e6012c00740138026002e00192f300164efc09c879b04da09d404e82b30976387c00c401386520f2c44591472b0a0182005c3c1007e002419480550b1e1e6c005801d282604a452e9585089e0ddc41f81270566230c0c2400b8016004c3978bf88027000c00492f300aa30ec5c48047014a02cc024800f81de43ba005d2f300164efc194879b17f2003c070875080174bcc194879b00163a9c007c003078204e45fc86cf004d002e001800925e604e43cd8055001609b413e82b30d323a9c001800900aa04e40bb8bf8801706cc19480090e5e2fe400d952b07ed002601180090782004c00782b306ee121c0059349074600740fc80748017000c00481390026008c00782b306ee170403381092692002c00e400f8012004c0079509002e1f1c1d1801f00422c941bc847b26920bb45ec40218182006200fc00307460ca409c80230f7e0dec3018a390c0e0074445888f014a07e48a38175101209c403a93630f52020c5bf8777163a04ec4424017800604e41e083290746005c00e81f9036e17d403a401780060ca451c85bd013a1adc16040138006008c00483c102722f2c2e08013014a02a400e8bd705062dc401882b32a1203045fa8227004d004e001802317961704004800f0272004c159803100ce0074910805680270cf4001802317961704004800f027254245fa837b044e0bbc5ac8b87077a0b7400981f9085602e2009d22100c9003e00180230272004c0078bf700222f2a007c0090782008c00b872f001d005e00185c3002604e40048023002e0acc033800d8212003200bc0090782005c00e81f9002600fc0018009027254240088074802f002401180170026145403283c105ce003c3ee8128802f000c00b81388027000c0118139014a0074009801797ee05ac5e54013814a0074a0980230012029400e8013056602a404c877b0575004e00183c1007e04e41bb95ad1116451c9a4871d17ed00260048013002e2e7c00f801d0046055a003c00d0212001a00fc0a5000600240098017173e04e40088b90802f00249108003067a00740048013023a2e6c1dd87c7012204e400b8b91003e2e4c19d822f173a1efc2c8823f016a2d8458a8297065a04ec1c992d501ba03c40ac83be803f000c19e87c7015209c416e842b029e05f40f98ec7090243ea00bc0090be217fc0b74013867a004c91083ab241a046c06d87c70766008c19894df002e02a41c08389052e03e4a96890b0aee494402180d6802f046c3ac801e8027008c0098bcb000604e4011801317ee1a9c9ea8945108a0ec471b8627003a)) (q (ReplayFast.packedGroup 4 0x2400787cd000e004c593805103f20172009c3ab001d001e00783ab0006002402a8001179e008c09c800f164e0d3c02f40018006001c00783ab01b60024011800105fa1ae4058800900aa4f7458d4001867a000c003800f241a1a8c1d580db076e002402a8139071600045e68b1b070e17f48a7893704da20341ec94c1066e2d9a003c003001e006400d800f000e000c007811b0eb20eac3e3800900462dc400b80130b82099c1c5827f02c224941e182f7170d001e19e920d0d46046c3ac83ab01b6000c0048055027207e400e85b9003e062c8c4892d1166232c0548006803f002402a8b2516e6165c03f401b801e0eac06d80230702000c0078019876e002402a8139071200641ec82a900ed006619b800f8046002c5cf8b9b090e006c00e800f0006002402a800b173a04e449688d10bfa006458a400f801600245c8801b003a16e402a8b9b090e2e742ca87bf08c2451c2c2886109be007c001800b1726002400d801d02222e6c02a8487173a165409c86951722259c71b8f3b017a0d0405d87d5126624d441688b108fe17540498033001e139c3048b2f16c206c444c8485074e04da00fc00300120154005914702722c541a78879005e54e45978b6101ba0d4200dc003001201540058b9b090e2e742ca81390d2a07e45c9822f0f9e) (q (ReplayFast.packedGroup 2 0x400480230fc6083461d8b8900aa165ca5187ad02d220fc5ad8b731066453431580ae800f008c591800118762c4c9f4809e800b000c004800100aa04e434a80050b2a001c0c584570d4e2c6a003c0030272000401180090fc61f34106800518762c4c1ef8833229a02bc31582988003000400780150002) (ReplayFast.packedGroup 1 0xb000a008c0008157003a2e44001800102720294008400580120eac01180010fc60bfc1069413003a02941d582ff000e001400680030272)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32527 : (runProg 6 (evenMask 217) (s32527,get4 s32527 0) p32527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h64 h72 h76 h79 h80 h84 h103 h108 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s32527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z7230,(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z4364,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z5117,Z1761,Z1761⟩,⟨(R u113 Z2516 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3589,Z7522,(R (R Z189 u72 72) u76 76)⟩,⟨Z1231,Z4543,Z1231,Z1231⟩,⟨Z1951,Z5581,Z1951,Z1951⟩,⟨(R u84 Z2674 84),Z6488,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3811,Z7773,(R Z508 u76 76)⟩,⟨Z1400,Z4722,Z1400,Z1400⟩,⟨(R Z2160 u44 44),(R Z5762 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z6676 u118 118),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z883,(R (R Z4023 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1507 29),(R (R Z4843 u8 8) u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z6058,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3037,(R (R Z6880 u64 64) u128 128),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R Z7278 u118 118),(R u65 Z32 65)⟩,⟨Z1118,Z4412,Z1118,Z1118⟩,⟨Z1819,Z5190,Z1819,Z1819⟩,⟨(R u113 Z2550 113),Z6280,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3639,(R (R Z7604 u64 64) u128 128),Z281⟩,⟨(R u93 Z1299 93),Z4594,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1993,Z5610,Z1993,Z1993⟩,⟨Z2757,(R (R Z6532 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3858,(R (R Z7817 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u12 Z1423 12),(R (R Z4764 u8 8) u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R Z2213 u44 44),Z5805,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2958,Z6754,Z2958,Z2958⟩⟩,⟨⟨Z929,(R (R Z4043 u8 8) u72 72),Z929,Z929⟩,⟨(R u29 Z1555 29),(R (R Z4859 u8 8) u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2359 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3061,(R (R Z7000 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3463,Z7351,(R u65 Z65 65)⟩,⟨Z1154,Z4454,Z1154,Z1154⟩,⟨Z1850,Z5466,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3707,(R (R Z7686 u64 64) u128 128),(R Z323 u8 8)⟩,⟨Z1344,(R Z4640 u103 103),Z1344,Z1344⟩,⟨(R Z2054 u8 8),Z5668,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2820,(R (R Z6568 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨(R u29 Z1468 29),(R (R Z4811 u8 8) u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2271 108),Z5962,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2987,(R (R Z6817 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z980,(R Z4160 u103 103),Z980,Z980⟩,⟨Z1606,(R (R Z4875 u8 8) u72 72),Z1606,Z1606⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6146,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7066,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3524,(R (R Z7394 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1195,Z4502,Z1195,Z1195⟩,⟨(R u45 Z1873 45),Z5533,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2651 u20 20),Z6440,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z465,Z3758,Z7738,Z465⟩,⟨Z1368,Z4683,Z1368,Z1368⟩,⟨Z2107,Z5714,Z2107,Z2107⟩,⟨Z2850,Z6614,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4000 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1491 93),(R (R Z4827 u8 8) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),Z6014,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3004,(R Z6851 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u84 Z1030 84),Z4319,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4891 u8 8) u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2476 80),Z6192,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3209 u118 118),(R Z7147 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z7248,(R u65 Z20 65)⟩,⟨Z1091,Z4374,Z1091,Z1091⟩,⟨Z1770,Z5124,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z6248,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z7534 u118 118),(R u65 Z226 65)⟩,⟨(R u84 Z1238 84),Z4556,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1968,Z5585,Z1968,Z1968⟩,⟨Z2705,Z6496,Z2705,Z2705⟩⟩,⟨⟨Z512,Z3821,Z7785,Z512⟩,⟨Z1407,Z4731,Z1407,Z1407⟩,⟨(R u108 Z2175 108),Z5787,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u49 Z2907 49),Z6692,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4027 u8 8) u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3043,Z6905,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,Z7308,(R u1 Z37 1)⟩,⟨Z1122,Z4420,Z1122,Z1122⟩,⟨Z1825,Z5424,Z1825,Z1825⟩,⟨(R u113 Z2557 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z293,Z3649,(R (R Z7622 u64 64) u128 128),Z293⟩,⟨Z1316,Z4606,Z1316,Z1316⟩,⟨Z2030,Z5619,Z2030,Z2030⟩,⟨Z2796,Z6540,Z2796,Z2796⟩⟩,⟨⟨(R Z564 u79 79),Z3866,(R (R (R Z7847 u64 64) u118 118) u128 128),(R Z564 u79 79)⟩,⟨(R u12 Z1432 12),(R (R Z4799 u8 8) u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u108 Z2218 108),Z5814,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2965,Z6766,Z2965,Z2965⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4048 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z4863 u8 8) u72 72),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2363 109),Z6114,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3078 u44 44) u64 64),Z7013,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3488,Z7356,(R u65 Z69 65)⟩,⟨Z1167,Z4463,Z1167,Z1167⟩,⟨Z1854,Z5478,Z1854,Z1854⟩,⟨(R u113 Z2604 113),Z6404,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3715,(R (R Z7696 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1349,Z4651,Z1349,Z1349⟩,⟨Z2068,(R Z5672 u103 103),Z2068,Z2068⟩,⟨(R Z2834 u103 103),Z6580,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z696 u13 13),Z3927,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1473 29),(R (R Z4815 u8 8) u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2279 108),Z5974,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2991,Z6831,Z2991,Z2991⟩⟩,⟨⟨(R u84 Z1018 84),Z4167,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z4879 u8 8) u72 72) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2420 109),Z6156,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7085,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,Z7490,(R u65 Z117 65)⟩,⟨Z1199,Z4508,Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z5547,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2659,Z6454,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z475 12),Z3763,Z7744,(R u12 Z475 12)⟩,⟨Z1376,Z4688,Z1376,Z1376⟩,⟨(R u109 Z2121 109),Z5721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z6624,Z2859,Z2859⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u79 79) 80),(R (R Z4006 u8 8) u72 72),(R u80 (R (R Z827 u72 72) u79 79) 80),(R u80 (R (R Z827 u72 72) u79 79) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2314 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3009,(R Z6858 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1034 84),Z4332,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4895 u8 8) u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2496 49),Z6200,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3235 u64 64),(R (R Z7162 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3341,Z7257,(R u65 Z24 65)⟩,⟨Z1101,Z4386,Z1101,Z1101⟩,⟨Z1789,Z5132,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6258,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3617,(R (R Z7556 u64 64) u128 128),Z244⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨(R Z1974 u118 118),Z5595,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2731 u118 118),Z6512,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3829,(R Z7803 u118 118),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1411,(R (R Z4755 u8 8) u72 72),Z1411,Z1411⟩,⟨Z2182,(R Z5795 u103 103),Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R (R Z6706 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4032 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2335 45),Z6078,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3047,Z6950,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3451,(R (R Z7319 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1142,Z4432,Z1142,Z1142⟩,⟨Z1834,Z5433,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6358,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3675,(R (R Z7651 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1323,Z4614,Z1323,Z1323⟩,⟨Z2035,Z5624,Z2035,Z2035⟩,⟨Z2803,(R Z6552 u118 118),Z2803,Z2803⟩⟩,⟨⟨(R u12 Z579 12),Z3875,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u84 Z1444 84),(R (R Z4803 u8 8) u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 Z2223 108),(R Z5821 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2976,Z6773,Z2976,Z2976⟩⟩,⟨⟨Z962,Z4136,Z962,Z962⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z4867 u8 8) u72 72),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2383 45),Z6124,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3088 108),(R (R (R Z7030 u64 64) u118 118) u128 128),(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,(R (R Z7369 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1175,Z4470,Z1175,Z1175⟩,⟨(R u108 Z1858 108),Z5512,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2614 113),Z6414,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,Z7706,(R u65 Z434 65)⟩,⟨Z1355,Z4666,Z1355,Z1355⟩,⟨(R (R Z2079 u72 72) u103 103),Z5678,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),Z6588,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z3980 u8 8) u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z4819 u8 8) u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5992,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2995,Z6840,Z2995,Z2995⟩⟩,⟨⟨(R u84 Z1022 84),Z4183,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u80 Z1640 80),(R (R Z4883 u8 8) u72 72),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6170,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3180 u64 64),Z7092,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,(R (R Z7500 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1205,Z4516,Z1205,Z1205⟩,⟨Z1928,Z5555,Z1928,Z1928⟩,⟨Z2665,Z6462,Z2665,Z2665⟩⟩,⟨⟨Z491,Z3773,Z7756,Z491⟩,⟨Z1383,Z4702,Z1383,Z1383⟩,⟨Z2136,Z5735,Z2136,Z2136⟩,⟨Z2872,(R Z6654 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4010 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z4835 u8 8) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2318 109),Z6035,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3023,(R (R Z6862 u64 64) u128 128),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1038 84),(R Z4338 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1735,(R (R Z4899 u8 8) u72 72),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3259 u128 128),Z7182,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7267 u118 118),(R u65 Z28 65)⟩,⟨Z1108,Z4402,Z1108,Z1108⟩,⟨(R Z1814 u103 103),Z5162,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2529 49),Z6270,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z264,Z3632,Z7589,Z264⟩,⟨(R u93 Z1286 93),Z4584,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z5606,Z1983,Z1983⟩,⟨Z2750,Z6522,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z531 15),Z3849,(R Z7808 u118 118),(R u15 Z531 15)⟩,⟨(R u12 Z1416 12),(R (R Z4759 u8 8) u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨Z2947,(R Z6743 u118 118),Z2947,Z2947⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4038 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1535 93),(R (R Z4855 u8 8) u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2339 45),Z6088,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3051,Z6974,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,Z7335,(R u1 Z45 1)⟩,⟨(R Z1146 u118 118),Z4444,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u108 Z1846 108),Z5442,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3689,(R Z7662 u118 118),(R u15 Z314 15)⟩,⟨Z1333,(R Z4624 u103 103),Z1333,Z1333⟩,⟨Z2042,Z5652,Z2042,Z2042⟩,⟨Z2810,Z6560,Z2810,Z2810⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z3879,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1452,(R (R Z4807 u8 8) u72 72),Z1452,Z1452⟩,⟨Z2235,Z5875,Z2235,Z2235⟩,⟨Z2983,(R (R Z6805 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z970 84),Z4147,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1590 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z6134,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u108 Z3098 108),Z7051,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R (R Z7376 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1187,Z4486,Z1187,Z1187⟩,⟨(R u108 Z1862 108),Z5528,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2626,(R Z6430 u118 118),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z452 65),Z3735,(R (R Z7729 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1359,Z4671,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z5693,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2843,(R (R Z6599 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z3993 u8 8) u72 72),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z4823 u8 8) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6000,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2999,Z6846,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1026 84),Z4188,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1654 u128 128),(R (R Z4887 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6182,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z7127 u64 64) u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3569,(R (R Z7511 u64 64) u128 128),Z139⟩,⟨(R (R Z1224 u8 8) u20 20),Z4531,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1940,Z5568,Z1940,Z1940⟩,⟨(R u84 Z2670 84),(R Z6476 u118 118),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z503,Z3795,(R (R Z7765 u64 64) u128 128),Z503⟩,⟨Z1393,Z4710,Z1393,Z1393⟩,⟨Z2156,Z5750,Z2156,Z2156⟩,⟨(R (R Z2888 u118 118) u128 128),Z6668,(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4016 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z4839 u8 8) u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,(R (R Z6873 u64 64) u128 128),Z3031,Z3031⟩⟩,⟨⟨Z1042,Z4354,Z1042,Z1042⟩,⟨Z1750,(R (R Z4903 u8 8) u72 72),Z1750,Z1750⟩,⟨(R u113 Z2512 113),Z6222,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,(R (R Z7214 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,(R (R Z7237 u64 64) u128 128),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z4366,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,Z5118,Z1762,Z1762⟩,⟨(R u113 Z2517 113),Z6238,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3591,Z7525,(R u1 Z195 1)⟩,⟨(R u84 Z1232 84),Z4547,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1957,Z5582,Z1957,Z1957⟩,⟨Z2675,(R (R Z6490 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R Z509 u76 76),Z3813,(R (R Z7775 u64 64) u128 128),(R Z509 u76 76)⟩,⟨Z1402,Z4724,Z1402,Z1402⟩,⟨(R Z2162 u44 44),(R Z5767 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2893,(R Z6680 u118 118),Z2893,Z2893⟩⟩,⟨⟨Z900,(R (R Z4024 u8 8) u72 72),Z900,Z900⟩,⟨(R u29 Z1508 29),(R (R Z4844 u8 8) u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z6060,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3038,(R (R Z6882 u64 64) u128 128),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R (R Z7282 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1119,Z4414,Z1119,Z1119⟩,⟨Z1821,Z5418,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z6284,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3641,(R Z7607 u118 118),Z282⟩,⟨Z1304,Z4596,Z1304,Z1304⟩,⟨Z1996,Z5611,Z1996,Z1996⟩,⟨Z2787,Z6534,Z2787,Z2787⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3860,(R (R (R Z7836 u64 64) u118 118) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u12 Z1425 12),(R (R Z4765 u8 8) u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2214 u44 44),Z5806,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2959,Z6755,Z2959,Z2959⟩⟩,⟨⟨Z934,(R (R Z4044 u8 8) u72 72),Z934,Z934⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2360 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3067,(R Z7004 u118 118),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3464,(R (R Z7352 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1155,Z4458,Z1155,Z1155⟩,⟨Z1851,Z5471,Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3708,Z7688,(R (R Z347 u72 72) u79 79)⟩,⟨Z1346,(R Z4642 u103 103),Z1346,Z1346⟩,⟨(R Z2055 u8 8),Z5669,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2822,Z6570,Z2822,Z2822⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3884,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),(R (R Z4812 u8 8) u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 Z2273 108),Z5964,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2988,Z6821,Z2988,Z2988⟩⟩,⟨⟨Z988,Z4162,Z988,Z988⟩,⟨(R Z1627 u16 16),(R (R (R Z4876 u8 8) u72 72) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6148,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7067 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R (R Z7396 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1196,Z4504,Z1196,Z1196⟩,⟨(R u45 Z1879 45),(R Z5543 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2652 u20 20),Z6444,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u12 Z470 12),Z3759,(R (R Z7740 u64 64) u128 128),(R u12 Z470 12)⟩,⟨Z1369,Z4684,Z1369,Z1369⟩,⟨(R u109 Z2110 109),(R Z5717 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2852,Z6616,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z4002 u8 8) u72 72),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1492 93),(R (R Z4828 u8 8) u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),Z6016,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3005,Z6853,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1031 84),Z4322,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4892 u8 8) u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6194,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3211,Z7148,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,Z7249,(R u65 Z21 65)⟩,⟨Z1095,Z4379,Z1095,Z1095⟩,⟨Z1773,Z5125,Z1773,Z1773⟩,⟨Z2522,Z6250,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R (R Z7538 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R u84 Z1240 84),(R Z4560 u103 103),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z1971 u118 118),Z5587,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2719 113),Z6498,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3823,(R (R Z7786 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1408,Z4732,Z1408,Z1408⟩,⟨(R u108 Z2176 108),Z5788,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2921 113),Z6696,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4028 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6068,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3044,Z6907,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7309,(R u1 Z38 1)⟩,⟨Z1127,Z4422,Z1127,Z1127⟩,⟨Z1828,Z5427,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3651,(R (R Z7642 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1317,Z4608,Z1317,Z1317⟩,⟨Z2031,Z5621,Z2031,Z2031⟩,⟨Z2797,Z6546,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z567 12),Z3868,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u12 Z567 12)⟩,⟨Z1440,(R (R Z4800 u8 8) u72 72),Z1440,Z1440⟩,⟨(R u108 Z2219 108),Z5815,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2968,Z6769,Z2968,Z2968⟩⟩,⟨⟨(R Z958 u20 20),Z4130,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2364 109),Z6118,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3080,(R (R Z7015 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3489,(R (R Z7361 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1170,Z4464,Z1170,Z1170⟩,⟨(R u108 Z1855 108),Z5479,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2605 113),Z6408,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3716,Z7697,(R (R Z352 u79 79) u103 103)⟩,⟨Z1350,Z4656,Z1350,Z1350⟩,⟨Z2070,Z5673,Z2070,Z2070⟩,⟨Z2835,(R Z6582 u118 118),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z708 80),Z3938,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1474 29),(R (R Z4816 u8 8) u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2280 108),Z5980,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2992,Z6833,Z2992,Z2992⟩⟩,⟨⟨(R u84 Z1019 84),Z4168,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z4880 u8 8) u72 72) u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6164,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7086,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,Z7491,(R u65 Z118 65)⟩,⟨Z1200,Z4510,Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z5549,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2661 84),Z6456,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z476,Z3765,Z7745,Z476⟩,⟨Z1380,Z4691,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5722,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2862 u64 64),(R (R Z6626 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z4007 u8 8) u72 72),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2315 109),(R (R Z6028 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6859,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1035 84),Z4333,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4896 u8 8) u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6202,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3237,(R (R (R Z7166 u64 64) u118 118) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,Z7259,(R u65 Z25 65)⟩,⟨Z1102,Z4388,Z1102,Z1102⟩,⟨Z1791,Z5150,Z1791,Z1791⟩,⟨(R u49 Z2526 49),Z6260,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3618,(R (R Z7565 u64 64) u128 128),Z247⟩,⟨(R u29 Z1255 29),Z4578,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1975 u118 118),Z5599,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2743,(R Z6516 u118 118),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z521 12),Z3830,Z7805,(R u12 Z521 12)⟩,⟨Z1412,(R (R Z4756 u8 8) u72 72),Z1412,Z1412⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨(R u113 Z2939 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4033 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),(R (R Z4852 u8 8) u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2336 45),(R Z6082 u118 118),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3048,Z6953,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3452,Z7323,(R u1 Z42 1)⟩,⟨(R Z1143 u118 118),Z4434,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1837,Z5434,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6360,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z3680,Z7652,Z298⟩,⟨Z1327,Z4616,Z1327,Z1327⟩,⟨Z2036,(R Z5625 u103 103),Z2036,Z2036⟩,⟨Z2804,Z6554,Z2804,Z2804⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z3876,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1446,(R (R Z4804 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u108 Z2224 108),Z5848,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2978,(R Z6774 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u84 Z967 84),Z4138,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1580 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),Z6128,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u108 Z3092 108),Z7039,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,Z7371,(R u1 Z90 1)⟩,⟨Z1178,Z4471,Z1178,Z1178⟩,⟨(R u108 Z1859 108),(R Z5524 u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2615 113),Z6416,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R (R Z7711 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1356,Z4667,Z1356,Z1356⟩,⟨(R (R Z2080 u72 72) u103 103),Z5679,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2839 u103 103),Z6592,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z3990 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1484 93),(R (R Z4820 u8 8) u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5994,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2996,Z6842,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z1023 84),Z4184,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u80 Z1644 80),(R (R Z4884 u8 8) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6172,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3181 u64 64),Z7093,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,Z7502,(R u65 Z128 65)⟩,⟨Z1210,Z4519,Z1210,Z1210⟩,⟨Z1931,Z5556,Z1931,Z1931⟩,⟨Z2666,Z6464,Z2666,Z2666⟩⟩,⟨⟨Z492,Z3774,Z7757,Z492⟩,⟨Z1386,Z4704,Z1386,Z1386⟩,⟨Z2145,Z5736,Z2145,Z2145⟩,⟨Z2873,(R Z6656 u118 118),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4012 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1500,(R (R Z4836 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u109 Z2319 109),Z6036,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,(R Z6869 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4340 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1736,(R (R Z4900 u8 8) u72 72),Z1736,Z1736⟩,⟨(R u113 Z2509 113),(R Z6216 u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3260 u128 128),(R (R Z7187 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,Z7269,(R u65 Z29 65)⟩,⟨Z1111,Z4407,Z1111,Z1111⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R u49 Z2530 49),Z6272,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z267,Z3633,(R (R Z7596 u64 64) u128 128),Z267⟩,⟨(R u93 Z1287 93),Z4586,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,Z5607,Z1984,Z1984⟩,⟨Z2752,Z6524,Z2752,Z2752⟩⟩,⟨⟨Z554,Z3854,(R (R (R Z7811 u64 64) u118 118) u128 128),Z554⟩,⟨Z1417,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1417,Z1417⟩,⟨(R Z2210 u44 44),Z5801,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2949,Z6745,Z2949,Z2949⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4039 u8 8) u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1536 93),(R (R Z4856 u8 8) u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2356 109),Z6090,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3052,(R (R Z6981 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R (R Z7342 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R Z1147 u118 118),Z4447,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1847,Z5445,Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6378,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3691,(R (R Z7666 u64 64) u128 128),(R u15 Z315 15)⟩,⟨Z1335,(R Z4627 u103 103),Z1335,Z1335⟩,⟨Z2044,Z5653,Z2044,Z2044⟩,⟨Z2815,Z6564,Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3880,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1454 84),(R (R Z4808 u8 8) u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2241,(R Z5935 u118 118),Z2241,Z2241⟩,⟨Z2984,Z6809,Z2984,Z2984⟩⟩,⟨⟨(R u84 Z971 84),Z4152,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1592 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6136,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3100 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R Z7383 u118 118),(R u1 Z100 1)⟩,⟨Z1191,Z4490,Z1191,Z1191⟩,⟨(R u108 Z1864 108),Z5529,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2628,(R Z6432 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z455,Z3737,(R (R Z7731 u64 64) u128 128),Z455⟩,⟨Z1360,Z4675,Z1360,Z1360⟩,⟨(R u45 Z2090 45),Z5694,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2844,(R (R Z6600 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z3994 u8 8) u72 72),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z4824 u8 8) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2297 45),Z6008,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3000,(R (R Z6847 u64 64) u128 128),Z3000,Z3000⟩⟩,⟨⟨(R u84 Z1027 84),Z4314,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1659,(R (R Z4888 u8 8) u72 72),Z1659,Z1659⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6184,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7513,Z141⟩,⟨(R (R Z1226 u8 8) u20 20),Z4535,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1943,Z5569,Z1943,Z1943⟩,⟨Z2671,Z6478,Z2671,Z2671⟩⟩,⟨⟨Z504,Z3799,Z7770,Z504⟩,⟨Z1394,Z4711,Z1394,Z1394⟩,⟨(R Z2157 u44 44),Z5752,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2889 u118 118),(R (R Z6670 u64 64) u128 128),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z6050,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3032,(R Z6874 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u29 Z1044 29),Z4356,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z5089,Z1755,Z1755⟩,⟨(R u113 Z2513 113),Z6224,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z7219,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3328,Z7242,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4368,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,(R Z5119 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2518 113),Z6242,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3595,(R (R Z7530 u64 64) u128 128),(R u1 Z206 1)⟩,⟨(R u84 Z1234 84),Z4548,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1961,Z5583,Z1961,Z1961⟩,⟨(R u49 Z2682 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z510,Z3816,(R Z7782 u118 118),Z510⟩,⟨Z1403,Z4726,Z1403,Z1403⟩,⟨(R u108 Z2164 108),Z5775,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z901,(R (R Z4025 u8 8) u72 72),Z901,Z901⟩,⟨(R u29 Z1509 29),(R (R Z4845 u8 8) u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨Z3041,(R (R Z6883 u64 64) u128 128),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z35,Z3388,(R (R Z7291 u64 64) u128 128),Z35⟩,⟨Z1120,Z4416,Z1120,Z1120⟩,⟨Z1822,Z5419,Z1822,Z1822⟩,⟨(R u113 Z2552 113),Z6286,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3642,(R (R Z7611 u64 64) u128 128),Z290⟩,⟨Z1307,Z4600,Z1307,Z1307⟩,⟨Z1998,Z5614,Z1998,Z1998⟩,⟨Z2789,Z6536,Z2789,Z2789⟩⟩,⟨⟨(R Z562 u76 76),Z3861,(R (R Z7839 u64 64) u128 128),(R Z562 u76 76)⟩,⟨Z1426,(R (R Z4766 u8 8) u72 72),Z1426,Z1426⟩,⟨Z2215,Z5811,Z2215,Z2215⟩,⟨Z2962,Z6756,Z2962,Z2962⟩⟩,⟨⟨Z936,(R (R Z4046 u8 8) u72 72),Z936,Z936⟩,⟨(R u29 Z1557 29),(R (R Z4861 u8 8) u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2361 109),Z6104,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7008 u64 64) u128 128),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3465,Z7353,(R u65 Z67 65)⟩,⟨Z1158,Z4460,Z1158,Z1158⟩,⟨(R u108 Z1852 108),Z5474,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2602 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3710,Z7689,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1347,(R Z4644 u103 103),Z1347,Z1347⟩,⟨(R Z2056 u8 8),Z5670,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2828,Z6572,Z2828,Z2828⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3885,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z4813 u8 8) u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2274 108),Z5966,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2989,(R (R Z6828 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u84 Z1016 84),Z4163,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1628 u64 64),(R (R (R Z4877 u8 8) u72 72) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2409 109),(R Z6150 u118 118),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7082,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,(R (R Z7397 u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1197,Z4506,Z1197,Z1197⟩,⟨Z1894,Z5544,Z1894,Z1894⟩,⟨(R Z2653 u20 20),(R (R Z6448 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u12 Z471 12),Z3760,Z7742,(R u12 Z471 12)⟩,⟨Z1370,Z4686,Z1370,Z1370⟩,⟨(R u109 Z2115 109),Z5718,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2853,Z6618,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R (R Z4004 u8 8) u72 72),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1493 93),(R (R Z4829 u8 8) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6020,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3006,(R (R Z6855 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1032 84),Z4324,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4893 u8 8) u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),Z6196,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3233 u64 64),(R (R Z7151 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3337,Z7251,(R u65 Z22 65)⟩,⟨Z1096,Z4382,Z1096,Z1096⟩,⟨Z1783,Z5129,Z1783,Z1783⟩,⟨(R u49 Z2523 49),Z6252,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3615,(R (R Z7545 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1242,Z4564,Z1242,Z1242⟩,⟨Z1972,Z5589,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z6500,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3826,(R (R (R Z7790 u64 64) u118 118) u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1409,(R (R Z4753 u8 8) u72 72),Z1409,Z1409⟩,⟨(R u108 Z2177 108),(R Z5790 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2927 113),(R (R Z6700 u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4030 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2333 45),Z6070,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3045,Z6909,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,Z7311,(R u1 Z39 1)⟩,⟨Z1132,Z4426,Z1132,Z1132⟩,⟨Z1830,Z5428,Z1830,Z1830⟩,⟨(R Z2574 u118 118),Z6350,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨(R Z295 u72 72),Z3656,Z7644,(R Z295 u72 72)⟩,⟨Z1321,Z4610,Z1321,Z1321⟩,⟨Z2032,Z5622,Z2032,Z2032⟩,⟨Z2801,Z6548,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z568 12),Z3873,(R (R Z7850 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u84 Z1441 84),(R (R Z4801 u8 8) u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u108 Z2220 108),Z5816,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2970,Z6770,Z2970,Z2970⟩⟩,⟨⟨(R Z959 u20 20),Z4132,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z4865 u8 8) u72 72),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2365 109),Z6120,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u108 Z3081 108),(R Z7022 u118 118),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3491,Z7362,(R u65 Z71 65)⟩,⟨Z1172,Z4466,Z1172,Z1172⟩,⟨Z1856,Z5492,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6410,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,Z7699,(R u1 Z408 1)⟩,⟨Z1353,Z4662,Z1353,Z1353⟩,⟨Z2073,Z5674,Z2073,Z2073⟩,⟨(R Z2836 u103 103),(R Z6584 u118 118),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z3978 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1476 29),(R (R Z4817 u8 8) u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 Z2282 108),Z5988,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2993,(R (R Z6838 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R u84 Z1020 84),Z4178,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z4881 u8 8) u72 72) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2435,(R (R Z6166 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3158,Z7089,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,Z7492,(R u65 Z125 65)⟩,⟨Z1201,Z4512,Z1201,Z1201⟩,⟨Z1924,Z5550,Z1924,Z1924⟩,⟨(R u84 Z2663 84),Z6458,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z478,Z3767,Z7746,Z478⟩,⟨Z1381,Z4698,Z1381,Z1381⟩,⟨(R u109 Z2128 109),Z5723,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2864 u64 64),(R (R Z6627 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4008 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),Z6030,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3017,Z6860,Z3017,Z3017⟩⟩,⟨⟨(R u84 Z1036 84),Z4334,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1712,(R (R Z4897 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6204,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3255,(R (R Z7169 u64 64) u128 128),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7264 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1105,(R Z4392 u103 103),Z1105,Z1105⟩,⟨(R Z1812 u103 103),Z5158,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2527 49),Z6262,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z255,Z3619,(R (R Z7577 u64 64) u128 128),Z255⟩,⟨Z1278,Z4580,Z1278,Z1278⟩,⟨(R Z1976 u118 118),Z5601,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2748,Z6518,Z2748,Z2748⟩⟩,⟨⟨(R u12 Z522 12),Z3847,Z7806,(R u12 Z522 12)⟩,⟨Z1413,(R (R Z4757 u8 8) u72 72),Z1413,Z1413⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨Z2942,(R (R Z6712 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4034 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1533 93),(R (R Z4853 u8 8) u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),(R Z6084 u118 118),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3049,(R (R Z6958 u64 64) u128 128),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3454,(R (R Z7331 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z1144 u118 118),Z4436,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1839 u44 44),Z5439,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2578 49),Z6362,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3682,(R Z7655 u118 118),(R Z299 u72 72)⟩,⟨Z1329,Z4618,Z1329,Z1329⟩,⟨Z2038,Z5648,Z2038,Z2038⟩,⟨Z2805,Z6556,Z2805,Z2805⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z3877,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u84 Z1448 84),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u108 Z2225 108),Z5849,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2979,(R (R Z6778 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z968 84),Z4142,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1581 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),Z6130,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3093,Z7047,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,(R Z7372 u118 118),(R u1 Z91 1)⟩,⟨Z1181,Z4476,Z1181,Z1181⟩,⟨Z1860,Z5525,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6420,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3724,(R (R Z7722 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1357,Z4668,Z1357,Z1357⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5681 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2840,Z6596,Z2840,Z2840⟩⟩,⟨⟨Z722,(R (R Z3991 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1485 93),(R (R Z4821 u8 8) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5996,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2997,(R Z6843 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u84 Z1024 84),Z4186,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u80 Z1646 80),(R (R Z4885 u8 8) u72 72),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6178,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R (R Z7094 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,Z7503,(R u65 Z129 65)⟩,⟨Z1216,(R Z4523 u103 103),Z1216,Z1216⟩,⟨Z1936,Z5557,Z1936,Z1936⟩,⟨(R u84 Z2667 84),Z6472,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z495,Z3793,(R (R Z7758 u64 64) u128 128),Z495⟩,⟨Z1388,Z4706,Z1388,Z1388⟩,⟨Z2153,Z5747,Z2153,Z2153⟩,⟨Z2876,Z6658,Z2876,Z2876⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4013 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z4837 u8 8) u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z6038,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,Z6871,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1040 84),Z4342,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1737,(R (R Z4901 u8 8) u72 72),Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6218,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3261 u128 128),Z7206,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,Z7270,(R u65 Z30 65)⟩,⟨Z1114,Z4408,Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z5175,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6276 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3635,Z7597,(R Z268 u8 8)⟩,⟨(R u93 Z1292 93),Z4588,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,Z5608,Z1987,Z1987⟩,⟨Z2754,Z6528,Z2754,Z2754⟩⟩,⟨⟨Z558,Z3855,(R (R Z7814 u64 64) u128 128),Z558⟩,⟨(R u12 Z1419 12),(R (R Z4761 u8 8) u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2211 u44 44),Z5803,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2952,Z6746,Z2952,Z2952⟩⟩,⟨⟨Z926,(R (R Z4040 u8 8) u72 72),Z926,Z926⟩,⟨Z1553,(R (R Z4857 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u109 Z2357 109),Z6094,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3054,(R (R Z6991 u64 64) u128 128),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R Z7348 u118 118),(R u65 Z63 65)⟩,⟨Z1148,Z4448,Z1148,Z1148⟩,⟨Z1848,Z5448,Z1848,Z1848⟩,⟨(R u49 Z2588 49),(R Z6382 u118 118),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3694,(R (R Z7677 u64 64) u128 128),(R u15 Z318 15)⟩,⟨Z1336,(R Z4628 u103 103),Z1336,Z1336⟩,⟨Z2047,Z5660,Z2047,Z2047⟩,⟨Z2817,(R (R Z6566 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3881,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1457 84),(R (R Z4809 u8 8) u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u108 Z2269 108),Z5954,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2985,Z6810,Z2985,Z2985⟩⟩,⟨⟨(R u84 Z972 84),Z4155,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1594 93),(R (R Z4873 u8 8) u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6138,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3105,Z7054,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R (R Z7387 u64 64) u128 128),(R u1 Z101 1)⟩,⟨Z1192,Z4492,Z1192,Z1192⟩,⟨Z1867,Z5530,Z1867,Z1867⟩,⟨Z2645,Z6434,Z2645,Z2645⟩⟩,⟨⟨Z459,Z3741,Z7733,Z459⟩,⟨Z1362,Z4676,Z1362,Z1362⟩,⟨(R u45 Z2095 45),Z5696,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2846,Z6606,Z2846,Z2846⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z3996 u8 8) u72 72),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z4825 u8 8) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2298 45),(R Z6010 u118 118),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3002,Z6848,Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1028 84),Z4316,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4889 u8 8) u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2470 80),Z6188,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3207 u128 128),Z7142,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3574,Z7516,(R (R Z164 u8 8) u20 20)⟩,⟨(R u84 Z1228 84),Z4539,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1945,Z5570,Z1945,Z1945⟩,⟨(R u84 Z2672 84),Z6480,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3800,(R Z7771 u118 118),(R Z506 u76 76)⟩,⟨Z1395,Z4714,Z1395,Z1395⟩,⟨(R Z2158 u44 44),Z5757,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2890 u118 118) u128 128),(R (R Z6672 u64 64) u128 128),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z6052,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R Z6875 u118 118),Z3034,Z3034⟩⟩,⟨⟨Z1065,Z4358,Z1065,Z1065⟩,⟨Z1759,Z5093,Z1759,Z1759⟩,⟨(R u113 Z2514 113),Z6228,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3321,Z7221,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3331,(R (R Z7247 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z4370,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z5120,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6244,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,Z7533,(R u65 Z221 65)⟩,⟨Z1236,Z4551,Z1236,Z1236⟩,⟨Z1963,Z5584,Z1963,Z1963⟩,⟨(R u49 Z2687 49),Z6494,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3820,Z7784,(R Z511 u76 76)⟩,⟨Z1406,Z4730,Z1406,Z1406⟩,⟨(R u108 Z2166 108),Z5777,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2902 49),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4026 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1510 29),(R (R Z4846 u8 8) u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z6064,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3042,Z6903,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3417,Z7307,(R u1 Z36 1)⟩,⟨Z1121,Z4418,Z1121,Z1121⟩,⟨Z1824,Z5422,Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6288,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z291,Z3644,(R Z7618 u118 118),Z291⟩,⟨Z1309,Z4604,Z1309,Z1309⟩,⟨Z2001,Z5618,Z2001,Z2001⟩,⟨Z2795,Z6538,Z2795,Z2795⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3864,(R (R Z7842 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u12 Z1429 12),(R (R Z4767 u8 8) u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u108 Z2217 108),Z5812,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2964,(R (R Z6763 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨Z953,(R (R Z4047 u8 8) u72 72),Z953,Z953⟩,⟨(R u29 Z1564 29),(R (R Z4862 u8 8) u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2362 109),Z6108,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7011 u118 118),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,Z7354,(R u65 Z68 65)⟩,⟨Z1160,Z4462,Z1160,Z1160⟩,⟨(R u108 Z1853 108),Z5476,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2603 113),Z6402,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3713,Z7691,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1348,(R Z4648 u103 103),Z1348,Z1348⟩,⟨Z2067,Z5671,Z2067,Z2067⟩,⟨Z2831,Z6578,Z2831,Z2831⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3886,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z4814 u8 8) u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2276 108),Z5968,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2990,Z6829,Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1017 84),Z4164,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6154,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7084,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,Z7489,(R u65 Z116 65)⟩,⟨Z1198,Z4507,Z1198,Z1198⟩,⟨(R u109 Z1905 109),Z5545,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2654 u20 20),Z6452,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u12 Z472 12),Z3762,(R Z7743 u118 118),(R u12 Z472 12)⟩,⟨Z1374,Z4687,Z1374,Z1374⟩,⟨(R u109 Z2116 109),Z5719,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2856,Z6620,Z2856,Z2856⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R (R Z4005 u8 8) u72 72),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3007,Z6857,Z3007,Z3007⟩⟩,⟨⟨(R u84 Z1033 84),Z4326,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4894 u8 8) u72 72),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2495 49),Z6198,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3234 u64 64),Z7160,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3339,(R (R Z7256 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1099,Z4384,Z1099,Z1099⟩,⟨Z1788,(R Z5130 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3616,(R Z7552 u118 118),(R u65 Z239 65)⟩,⟨(R u84 Z1245 84),Z4568,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1973 u118 118),Z5592,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2726 113),Z6504,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3827,(R (R Z7796 u64 64) u128 128),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1410,(R (R Z4754 u8 8) u72 72),Z1410,Z1410⟩,⟨(R u108 Z2178 108),(R Z5794 u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z908,(R (R Z4031 u8 8) u72 72),Z908,Z908⟩,⟨(R u93 Z1530 93),(R (R Z4850 u8 8) u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2334 45),Z6072,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3046,Z6921,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,Z7314,(R u1 Z40 1)⟩,⟨Z1133,Z4430,Z1133,Z1133⟩,⟨Z1831,Z5430,Z1831,Z1831⟩,⟨Z2575,Z6354,Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z3661,Z7648,(R Z296 u72 72)⟩,⟨Z1322,Z4612,Z1322,Z1322⟩,⟨Z2033,Z5623,Z2033,Z2033⟩,⟨Z2802,(R Z6550 u118 118),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z573 12),Z3874,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1443,(R (R Z4802 u8 8) u72 72),Z1443,Z1443⟩,⟨(R u108 Z2222 108),(R Z5819 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2975,Z6771,Z2975,Z2975⟩⟩,⟨⟨(R Z960 u20 20),Z4134,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,Z6122,Z2382,Z2382⟩,⟨(R u108 Z3086 108),(R (R Z7026 u64 64) u128 128),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z7364,Z88⟩,⟨Z1174,Z4468,Z1174,Z1174⟩,⟨Z1857,Z5503,Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6412,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3719,(R (R Z7704 u64 64) u128 128),(R u1 Z420 1)⟩,⟨Z1354,Z4664,Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),Z5677,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z6586,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z3979 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1477 29),(R (R (R Z4818 u8 8) u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2285 108),Z5990,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2994,Z6839,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1021 84),Z4180,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1638 80),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6168 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3179 u64 64),Z7091,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,Z7495,(R u65 Z126 65)⟩,⟨Z1203,Z4515,Z1203,Z1203⟩,⟨Z1925,(R Z5551 u103 103),Z1925,Z1925⟩,⟨(R u84 Z2664 84),Z6460,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z484,Z3771,(R (R Z7747 u64 64) u128 128),Z484⟩,⟨Z1382,Z4700,Z1382,Z1382⟩,⟨Z2133,Z5724,Z2133,Z2133⟩,⟨(R Z2866 u64 64),(R (R Z6628 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z830,(R (R Z4009 u8 8) u72 72),Z830,Z830⟩,⟨(R u93 Z1498 93),(R (R Z4834 u8 8) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),Z6034,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3018,Z6861,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1037 84),Z4336,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1723,(R (R Z4898 u8 8) u72 72),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6210,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u128 128),Z7180,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,Z7266,(R u65 Z27 65)⟩,⟨Z1107,Z4394,Z1107,Z1107⟩,⟨(R Z1813 u103 103),Z5159,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2528 49),Z6264,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z3620,(R Z7583 u118 118),Z256⟩,⟨(R u93 Z1281 93),Z4582,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1981,Z5605,Z1981,Z1981⟩,⟨Z2749,Z6520,Z2749,Z2749⟩⟩,⟨⟨(R u15 Z529 15),Z3848,(R (R Z7807 u64 64) u128 128),(R u15 Z529 15)⟩,⟨Z1414,(R (R Z4758 u8 8) u72 72),Z1414,Z1414⟩,⟨Z2203,Z5799,Z2203,Z2203⟩,⟨Z2946,(R Z6726 u118 118),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4036 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1534 93),(R (R Z4854 u8 8) u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2338 45),Z6086,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3050,Z6973,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3455,Z7332,(R u1 Z44 1)⟩,⟨(R Z1145 u118 118),Z4442,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1844 u44 44),Z5441,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2579 49),Z6366,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3684,(R (R Z7659 u64 64) u128 128),Z300⟩,⟨Z1330,Z4620,Z1330,Z1330⟩,⟨Z2041,Z5651,Z2041,Z2041⟩,⟨Z2807,Z6558,Z2807,Z2807⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z3878,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u84 Z1450 84),(R (R Z4806 u8 8) u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2233,Z5852,Z2233,Z2233⟩,⟨Z2982,(R Z6801 u118 118),Z2982,Z2982⟩⟩,⟨⟨(R u84 Z969 84),Z4144,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1583 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6132,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u108 Z3094 108),Z7050,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z7374,(R u1 Z92 1)⟩,⟨Z1184,Z4478,Z1184,Z1184⟩,⟨(R u108 Z1861 108),Z5526,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2617 113),Z6428,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,(R (R (R Z7726 u64 64) u118 118) u128 128),(R u65 Z447 65)⟩,⟨Z1358,Z4670,Z1358,Z1358⟩,⟨Z2083,(R Z5684 u103 103),Z2083,Z2083⟩,⟨Z2841,(R (R Z6598 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z3992 u8 8) u72 72),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z4822 u8 8) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5998,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2998,Z6845,Z2998,Z2998⟩⟩,⟨⟨(R u84 Z1025 84),Z4187,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u80 Z1649 80),(R (R Z4886 u8 8) u72 72),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6180,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3183,(R (R Z7117 u64 64) u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7506,(R u65 Z130 65)⟩,⟨(R Z1223 u20 20),Z4527,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1937,(R Z5563 u103 103),Z1937,Z1937⟩,⟨(R u84 Z2669 84),(R Z6474 u118 118),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z502,Z3794,(R (R (R Z7762 u64 64) u118 118) u128 128),Z502⟩,⟨Z1390,Z4707,Z1390,Z1390⟩,⟨Z2154,Z5749,Z2154,Z2154⟩,⟨(R (R Z2887 u118 118) u128 128),Z6660,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4015 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z4838 u8 8) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z6040,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3029,Z6872,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1041 84),Z4350,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1749,(R (R Z4902 u8 8) u72 72),Z1749,Z1749⟩,⟨(R u113 Z2511 113),Z6220,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,Z7209,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R (R Z7271 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z1117,Z4410,Z1117,Z1117⟩,⟨Z1818,Z5176,Z1818,Z1818⟩,⟨(R u49 Z2532 49),Z6278,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3637,Z7599,(R Z270 u8 8)⟩,⟨(R u93 Z1293 93),(R Z4592 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1990,(R Z5609 u103 103),Z1990,Z1990⟩,⟨Z2755,(R (R Z6530 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3857,(R (R Z7816 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨Z1420,(R (R Z4762 u8 8) u72 72),Z1420,Z1420⟩,⟨(R Z2212 u44 44),Z5804,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2953,(R (R Z6747 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨Z927,(R (R Z4042 u8 8) u72 72),Z927,Z927⟩,⟨(R u29 Z1554 29),(R (R Z4858 u8 8) u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2358 109),Z6096,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3056,Z6993,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3462,Z7350,(R u65 Z64 65)⟩,⟨Z1149,Z4450,Z1149,Z1149⟩,⟨(R u108 Z1849 108),Z5464,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2589 49),Z6386,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3704,(R (R (R Z7681 u64 64) u118 118) u128 128),(R u15 Z320 15)⟩,⟨Z1341,(R Z4638 u103 103),Z1341,Z1341⟩,⟨(R Z2052 u8 8),Z5666,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2818,(R (R Z6567 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3882,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1462 u76 76),(R (R Z4810 u8 8) u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u108 Z2270 108),Z5958,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2986,(R Z6813 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z979,Z4156,Z979,Z979⟩,⟨(R Z1604 u79 79),(R (R Z4874 u8 8) u72 72),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u45 Z2396 45),Z6140,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7059,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R (R (R Z7391 u64 64) u118 118) u128 128),(R u1 Z102 1)⟩,⟨Z1193,Z4494,Z1193,Z1193⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R Z2650 u20 20),Z6436,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u12 Z460 12),Z3756,Z7735,(R u12 Z460 12)⟩,⟨Z1363,Z4682,Z1363,Z1363⟩,⟨(R u45 Z2096 45),Z5697,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2847,(R Z6612 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z3998 u8 8) u72 72),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1490 93),(R (R Z4826 u8 8) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2299 45),(R Z6012 u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3003,Z6850,Z3003,Z3003⟩⟩,⟨⟨(R u84 Z1029 84),Z4318,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4890 u8 8) u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6190,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7144 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3575,(R (R Z7521 u64 64) u128 128),(R u84 Z177 84)⟩,⟨Z1229,Z4542,Z1229,Z1229⟩,⟨Z1948,Z5571,Z1948,Z1948⟩,⟨(R u84 Z2673 84),Z6484,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z507 u76 76),Z3803,Z7772,(R Z507 u76 76)⟩,⟨Z1396,Z4716,Z1396,Z1396⟩,⟨(R Z2159 u44 44),Z5759,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2891 u128 128),(R Z6674 u118 118),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4022 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R (R Z4842 u8 8) u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z6054,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3035,(R (R (R Z6877 u64 64) u118 118) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1070 93),Z4362,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1760,Z5111,Z1760,Z1760⟩,⟨(R u113 Z2515 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R (R Z7226 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32527 ok32527)
