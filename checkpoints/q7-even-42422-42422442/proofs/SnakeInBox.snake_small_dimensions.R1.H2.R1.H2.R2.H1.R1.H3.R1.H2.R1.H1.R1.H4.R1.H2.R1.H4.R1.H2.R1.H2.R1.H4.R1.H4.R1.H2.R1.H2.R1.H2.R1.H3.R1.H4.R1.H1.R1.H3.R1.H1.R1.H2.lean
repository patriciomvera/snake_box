import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s21321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6346391609265000529936) (lf 57349) (lf 57349)) (node (lf 1450121) (lf 85221681463310) (lf 1450121) (lf 1450121)) (node (lf 117112149942421) (lf 91270471270436) (lf 117112149942421) (lf 117112149942421)) (lf 3408153)) (node (node (lf 40133852274697) (lf 86871887822876) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450129) (lf 1130500274499485732) (lf 1450129) (lf 1450129)) (node (lf 1827019) (lf 9445525689442251440164) (lf 1827019) (lf 1827019)) (lf 3342663)) (node (node (lf 11745239183) (lf 11677368366) (lf 11745239183) (lf 11745239183)) (node (lf 1614019) (lf 1130534361507938372) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 89619861864464)) (node (node (lf 963857191810515078) (lf 138005219033115) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 110514207752328) (lf 972852293282758664) (lf 110514207752328) (lf 110514207752328)) (lf 7852679219) (lf 116559171977268))) (node (node (node (lf 1335443) (lf 8264925050528321617936) (lf 1335443) (lf 1335443)) (node (lf 59926403915789) (lf 85222084116500) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254343) (lf 140748629475366) (lf 65426915254343) (lf 65426915254343)) (lf 3227941)) (node (node (lf 9597722763) (lf 8265060165114212745244) (lf 9597722763) (lf 9597722763)) (node (lf 516139) (lf 1130538757407031332) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 9445705840024416354352) (lf 6510338135) (lf 6510338135)) (lf 3391835)) (node (node (lf 44531361882121) (lf 117653516058676) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111747289221) (lf 1130538759688732742) (lf 117111747289221) (lf 117111747289221)) (lf 6912794663) (lf 112161125400600)) (node (node (lf 1302683) (lf 137997836746760) (lf 1302683) (lf 1302683)) (node (lf 12248998395249496195084) (lf 9530114062) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 65428660084791) (lf 1335360))) (node (node (node (lf 11074084997) (lf 109960827043856) (lf 11074084997) (lf 11074084997)) (node (lf 26941189316623) (lf 1071941933532561430) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106603545) (lf 135253084520516) (lf 48934106603545) (lf 48934106603545)) (lf 3178801)) (node (node (lf 95118293049483) (lf 1008893184392478750) (lf 95118293049483) (lf 95118293049483)) (node (lf 9224227824150015983770) (lf 1098969578946330662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 141302345474265) (lf 3260777)) (node (node (lf 3422724115) (lf 13422362678) (lf 3422724115) (lf 3422724115)) (node (lf 15503909063) (lf 1130538760896692312) (lf 15503909063) (lf 15503909063)) (lf 9224444023324234301610) (lf 13087506460)) (node (node (lf 855771350710796430) (lf 792718755963994124) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14966907023) (lf 82473304375316) (lf 14966907023) (lf 14966907023)) (lf 208915800162364) (lf 1008922875703066708))) (node (node (node (lf 4764852231) (lf 109955995041816) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 1269864) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 16509747304) (lf 15101272277) (lf 15101272277)) (lf 3375425)) (node (node (lf 7527046286980976582788) (lf 1008900880973856812) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 4362592287) (lf 1130534360165761072) (lf 4362592287) (lf 4362592287)) (lf 1892547) (lf 3375485)) (node (node (lf 85771907383428) (lf 7822338331533634011208) (lf 85771907383428) (lf 85771907383428)) (node (lf 44535120437257) (lf 675614717875765256) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 918841537910636588)) (node (node (lf 15369281669) (lf 1130537656284774412) (lf 15369281669) (lf 15369281669)) (node (lf 14295916691) (lf 135249997512726) (lf 14295916691) (lf 14295916691)) (lf 3211529) (lf 711647907975200784)))) (node (node (node (node (lf 1106053) (lf 86871082516496) (lf 1106053) (lf 1106053)) (node (lf 3154468875) (lf 1130534357884059662) (lf 3154468875) (lf 3154468875)) (node (lf 134705007206597) (lf 11006509092) (lf 134705007206597) (lf 134705007206597)) (lf 3391773)) (node (node (lf 9740205143287027277830) (lf 95667980976156) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64324987412517) (lf 1130512369127571492) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 972867686445547556) (lf 2056403) (lf 2056403)) (lf 3490125)) (node (node (lf 10671480967) (lf 1008901980485582894) (lf 10671480967) (lf 10671480967)) (node (lf 1613893) (lf 108862053679174) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 1008895936393117712)) (node (node (lf 13745439023113) (lf 698139315229851656) (lf 13745439023113) (lf 13745439023113)) (node (lf 5167996939) (lf 7969669056758351577100) (lf 5167996939) (lf 5167996939)) (lf 16577880243) (lf 548916))) (node (node (node (lf 872488965) (lf 9664102416) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 738675561106538518) (lf 97318390243469) (lf 97318390243469)) (node (lf 103366625961301253300994070) (lf 118759067680816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3162407)) (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 1130511269750145062) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 107759119499332) (lf 15101321375) (lf 15101321375)) (lf 3375457)) (node (node (lf 10035389090457605750796) (lf 954873077803057204) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8412634141899923931268) (lf 16845176912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 1335320)) (node (node (lf 1279055281468424212) (lf 1130533257969762312) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 130306960629957) (lf 140747018862606) (lf 130306960629957) (lf 130306960629957)) (lf 135805928259798) (lf 918844288233209928))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 16845668388) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287332425) (lf 13288407110) (lf 53332287332425) (lf 53332287332425)) (lf 3391797)) (node (node (lf 112709673787525) (lf 10603724830) (lf 112709673787525) (lf 112709673787525)) (node (lf 532541) (lf 891809493645049904) (lf 532541) (lf 532541)) (lf 140752589668568) (lf 3244397)) (node (node (lf 12013723795) (lf 14362001462) (lf 12013723795) (lf 12013723795)) (node (lf 44535120453701) (lf 134150821412968) (lf 44535120453701) (lf 44535120453701)) (lf 7315693645) (lf 10940039198)) (node (node (lf 8191210140077751713934) (lf 1130512367516958732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 130855441318030) (lf 9932767252) (lf 130855441318030) (lf 130855441318030)) (lf 8657838145) (lf 14227767363))) (node (node (node (lf 9597689991) (lf 123151745204248) (lf 9597689991) (lf 9597689991)) (node (lf 35737416605713) (lf 15973179502) (lf 35737416605713) (lf 35737416605713)) (node (lf 778323) (lf 140753327095916) (lf 778323) (lf 778323)) (lf 3506497)) (node (node (lf 81604190059559036492267526) (lf 11543167020) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819226783) (lf 1130538758212337712) (lf 12819226783) (lf 12819226783)) (lf 1990819) (lf 3473789)) (node (node (lf 954848892909928580) (lf 117661166649416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333810761) (lf 9127657480) (lf 57730333810761) (lf 57730333810761)) (lf 1958119) (lf 11543273516)) (node (node (lf 10847144912193109418018) (lf 738675560569667598) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8929188018558074372242) (lf 738672809240461334) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3522827) (lf 79168461275152)))) (node (node (node (node (lf 1597573) (lf 7527046280379342618640) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 738675560972320788) (lf 11745452171) (lf 11745452171)) (node (lf 8117540287063797563540) (lf 130852890460196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3522845)) (node (node (lf 13490004103) (lf 1008892084880850972) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258023) (lf 137999715991588) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 1153011673151111204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391829)) (node (node (lf 1187857) (lf 109962840309806) (lf 1187857) (lf 1187857)) (node (lf 97926681115941660810297348) (lf 108862053875782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892455) (lf 89620666875928)) (node (node (lf 10330573011789929414664) (lf 1130493675550572552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663115) (lf 140746884644876) (lf 1663115) (lf 1663115)) (lf 7852679221) (lf 116559171977270))) (node (node (node (lf 1409392645) (lf 918813493921579024) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 882790749182656534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 135804116164807) (lf 134152230699056) (lf 135804116164807) (lf 135804116164807)) (lf 3326247)) (node (node (lf 42333143965709) (lf 7822194193255813709854) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564851) (lf 972868789379727398) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 108858631127110) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 97316511015053) (lf 13690830900) (lf 97316511015053) (lf 97316511015053)) (node (lf 12027736550504451858498) (lf 138004682096720) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 197919140266084) (lf 878296495806578716)) (node (node (lf 990878240020267148) (lf 698136016963354636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 990904631520952460) (lf 7969732108252646506510) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023641) (lf 13422362691))) (node (node (node (lf 7231862348606289805445) (lf 1008892084880637976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318524477583) (lf 11812429872) (lf 97318524477583) (lf 97318524477583)) (node (lf 12691792317210438565960) (lf 852048) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3408183)) (node (node (lf 95118293049477) (lf 8265105202209998159902) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009373) (lf 972874286937866288) (lf 4094009373) (lf 4094009373)) (lf 876647) (lf 3342703)) (node (node (lf 15944596496403) (lf 1008916274136809536) (lf 15944596496403) (lf 15944596496403)) (node (lf 48933703852103) (lf 1130538762373087342) (lf 48933703852103) (lf 48933703852103)) (lf 15906726093) (lf 878297596391964716)) (node (node (lf 1368227) (lf 1130522263121756172) (lf 1368227) (lf 1368227)) (node (lf 44535388905489) (lf 134150351650836) (lf 44535388905489) (lf 44535388905489)) (lf 3195139) (lf 14362632278))) (node (node (node (lf 10134610055) (lf 13422362648) (lf 10134610055) (lf 10134610055)) (node (lf 97318524526737) (lf 16510050422) (lf 97318524526737) (lf 97318524526737)) (node (lf 614427) (lf 7305658340891777351716) (lf 614427) (lf 614427)) (lf 3195205)) (node (node (lf 87420906365067) (lf 109962706092076) (lf 87420906365067) (lf 87420906365067)) (node (lf 1441222253865320508) (lf 138001863278660) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7852597349) (lf 89619861536784)) (node (node (lf 30238650343447) (lf 117661435084876) (lf 30238650343447) (lf 30238650343447)) (node (lf 99135164195684672269221896) (lf 882780299124572168) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960177) (lf 900815593925050414)) (node (node (lf 1035923583015338118) (lf 882790748645785614) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 64327403610133) (lf 7969786155846221561878) (lf 64327403610133) (lf 64327403610133)) (lf 3211535) (lf 963849490866044944)))) (node (node (node (node (lf 1597575) (lf 783705503489703952) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 891797948303196180) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 11140726822) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490079)) (node (node (lf 13490069641) (lf 7527172387765978988572) (lf 13490069641) (lf 13490069641)) (node (lf 11437512784544503578662) (lf 1130534359360454692) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832804045) (lf 891809488611885104) (lf 14832804045) (lf 14832804045)) (lf 3539285)) (node (node (lf 26939175854089) (lf 116559910174766) (lf 26939175854089) (lf 26939175854089)) (node (lf 125908377215173) (lf 1071965573368102982) (lf 125908377215173) (lf 125908377215173)) (lf 7047274535) (lf 10939170840)) (node (node (lf 237595) (lf 882790748243132424) (lf 237595) (lf 237595)) (node (lf 44535388872717) (lf 6051207674188580175886) (lf 44535388872717) (lf 44535388872717)) (lf 16443662549) (lf 116559171977280))) (node (node (node (lf 4630683653) (lf 7527172381168909221904) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 85222218137622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9076798002144061571222) (lf 13153992772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506477)) (node (node (lf 81000834017453136196747268) (lf 86865042898974) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 2056371) (lf 1062940781927301158) (lf 2056371) (lf 2056371)) (node (lf 1585337444088922200) (lf 1098997064119550032) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3342691)) (node (node (lf 792713258540826760) (lf 14362001460) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 14430052551) (lf 138003205652568) (lf 14430052551) (lf 14430052551)) (lf 197919140249672) (lf 918841536836894748)) (node (node (lf 1302559) (lf 16845471756) (lf 1302559) (lf 1302559)) (node (lf 1062970472097415308) (lf 9445471634152094990350) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 140753999134936) (lf 1008918479804039244))) (node (node (node (lf 2617319431) (lf 954857684640038936) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 13288824902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384981) (lf 17180917840) (lf 14564384981) (lf 14564384981)) (lf 3440955)) (node (node (lf 7526974222789667537028) (lf 7895990184446622285868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12684984476) (lf 138000521297968) (lf 12684984476) (lf 12684984476)) (lf 1925349) (lf 3252619)) (node (node (lf 46732801155093) (lf 1008922871206674496) (lf 46732801155093) (lf 46732801155093)) (node (lf 48933166964745) (lf 6493893499862860808200) (lf 48933166964745) (lf 48933166964745)) (lf 15906676909) (lf 107213926957100)) (node (node (lf 10773348923200854310916) (lf 1130533258238197772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1513262256791027728) (lf 738671709728833556) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3449251) (lf 15033720928))) (node (node (node (lf 13355901063) (lf 1008923970718318616) (lf 13355901063) (lf 13355901063)) (node (lf 11879702673) (lf 17181925504) (lf 11879702673) (lf 11879702673)) (node (lf 1810635) (lf 7969786163542802956324) (lf 1810635) (lf 1810635)) (lf 3162439)) (node (node (lf 96216999387271) (lf 116559775957036) (lf 96216999387271) (lf 96216999387271)) (node (lf 565315) (lf 138001863475268) (lf 565315) (lf 565315)) (lf 7315693637) (lf 878296495001272336)) (node (node (lf 47832447049751) (lf 123159530176596) (lf 47832447049751) (lf 47832447049751)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (lf 15973843120) (lf 10939187252)) (node (node (lf 11879637129) (lf 85221681266702) (lf 11879637129) (lf 11879637129)) (node (lf 12544308436063486623764) (lf 891795196571336726) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3408145) (lf 702640711002193936))))) (node (node (node (node (node (lf 90117) (lf 6420178585559972954128) (lf 90117) (lf 90117)) (node (lf 96768164659336) (lf 137998239596558) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510599237829) (lf 96768029491236) (lf 121510599237829) (lf 121510599237829)) (lf 3424537)) (node (node (lf 9739988966106397196292) (lf 94568469331996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 882795697320525860) (lf 3691421747) (lf 3691421747)) (node (lf 2056415) (lf 882795693897973796) (lf 2056415) (lf 2056415)) (lf 3457353)) (node (node (lf 96217938911371) (lf 900815587817996334) (lf 96217938911371) (lf 96217938911371)) (node (lf 1630403) (lf 1098986071620747332) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 918823943845543952)) (node (node (lf 117658348609682) (lf 698134917183275016) (lf 117658348609682) (lf 117658348609682)) (node (lf 118760746303624) (lf 78074720927756) (lf 118760746303624) (lf 118760746303624)) (lf 16577896691) (lf 123156241842228))) (node (node (node (lf 1597587) (lf 95667175669776) (lf 1597587) (lf 1597587)) (node (lf 90671650296583557193433100) (lf 1130534358286712852) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48934106488855) (lf 107763951239216) (lf 48934106488855) (lf 48934106488855)) (lf 3260709)) (node (node (lf 13624254603) (lf 112160655638556) (lf 13624254603) (lf 13624254603)) (node (lf 516123) (lf 792724804284579878) (lf 516123) (lf 516123)) (node (lf 6510338079) (lf 1153018270220877872) (lf 6510338079) (lf 6510338079)) (lf 3490139)) (node (node (lf 44533509398541) (lf 123151745286196) (lf 44533509398541) (lf 44533509398541)) (node (lf 125907840311429) (lf 118757658394704) (lf 125907840311429) (lf 125907840311429)) (lf 16577847527) (lf 112163272884248)) (node (node (lf 1269907) (lf 1130522262853320712) (lf 1269907) (lf 1269907)) (node (lf 12249124497688531386380) (lf 118756785979406) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 1684411689229664342) (lf 548928))) (node (node (node (lf 13221568645) (lf 112159850332176) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060967) (lf 1130534358420930582) (lf 61026184060967) (lf 61026184060967)) (node (lf 53332287348809) (lf 140750642741316) (lf 53332287348809) (lf 53332287348809)) (lf 3211569)) (node (node (lf 112710479093899) (lf 10603642910) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362575925) (lf 1107976778201088038) (lf 4362575925) (lf 4362575925)) (lf 123709958095064) (lf 3309929)) (node (node (lf 10134659219) (lf 13690830902) (lf 10134659219) (lf 10134659219)) (node (lf 14430036103) (lf 129752774836328) (lf 14430036103) (lf 14430036103)) (lf 1941613) (lf 774708756708950046)) (node (node (lf 999886538786652302) (lf 882790748511567884) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16040648847) (lf 90169885884436) (lf 16040648847) (lf 16040648847)) (lf 208915800096828) (lf 1008922877850550356))) (node (node (node (lf 2617434119) (lf 117653515960344) (lf 2617434119) (lf 2617434119)) (node (lf 35737416622125) (lf 2056296) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368585) (lf 17180917864) (lf 14564368585) (lf 14564368585)) (lf 3408193)) (node (node (lf 1171471) (lf 11543150636) (lf 1171471) (lf 1171471)) (node (lf 4228309039) (lf 1098975076504469552) (lf 4228309039) (lf 4228309039)) (lf 1892515) (lf 3391869)) (node (node (lf 954848892909928580) (lf 112163608428616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333745221) (lf 107761266884616) (lf 57730333745221) (lf 57730333745221)) (lf 201218077835366) (lf 954857689941966892)) (node (node (lf 1026915284114751620) (lf 1107970729880502284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16309215443) (lf 6125057705276382412822) (lf 16309215443) (lf 16309215443)) (lf 3227913) (lf 774698303697911824)))) (node (node (node (node (lf 1138821) (lf 6420241635954756255760) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 1098963530759962638) (lf 11745468587) (lf 11745468587)) (node (lf 121510330671253) (lf 118758262374436) (lf 121510330671253) (lf 121510330671253)) (lf 3440925)) (node (node (lf 9740205143287027277828) (lf 900805692213329948) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64324987412501) (lf 972867689868099620) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728667) (lf 1071946878650482724) (lf 1728667) (lf 1728667)) (lf 3539277)) (node (node (lf 11745222791) (lf 11677466670) (lf 11745222791) (lf 11745222791)) (node (lf 46734412161093) (lf 138001997496390) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 10939924496)) (node (node (lf 48929945346069) (lf 10402988040) (lf 48929945346069) (lf 48929945346069)) (node (lf 1679563) (lf 90169349013516) (lf 1679563) (lf 1679563)) (lf 9224480056519836713138) (lf 10939269174))) (node (node (node (lf 1409359877) (lf 963849490866290704) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 747682760361295894) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748167) (lf 11812012080) (lf 119311441748167) (lf 119311441748167)) (lf 3211559)) (node (node (lf 24740957888523) (lf 117658213859356) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548459) (lf 891803996086911014) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 1153029265336959044) (lf 1827031) (lf 1827031)) (lf 3408225)) (node (node (lf 10035389090457605750792) (lf 1008916274136809524) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8412670170696942895236) (lf 129752774836304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781927) (lf 548888)) (node (node (lf 1279055281468424204) (lf 1071941932593037320) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 121509793800333) (lf 6125057700878335901710) (lf 121509793800333) (lf 121509793800333)) (lf 16577896665) (lf 954873083104755784))) (node (node (node (lf 11074183301) (lf 900805692213133336) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 11141341222) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287332377) (lf 135253218738246) (lf 53332287332377) (lf 53332287332377)) (lf 3424565)) (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074925) (lf 1130512369932877872) (lf 4094074925) (lf 4094074925)) (lf 140752589652184) (lf 3162479)) (node (node (lf 14161207443) (lf 15033172022) (lf 14161207443) (lf 14161207443)) (node (lf 48933166964805) (lf 1130534364192292972) (lf 48933166964805) (lf 48933166964805)) (lf 7315693613) (lf 10603749406)) (node (node (lf 303139) (lf 85221547048972) (lf 303139) (lf 303139)) (node (lf 130856783528078) (lf 118757188632596) (lf 130856783528078) (lf 130856783528078)) (lf 2105569) (lf 14228676692))) (node (node (node (lf 10134560903) (lf 442392) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430828) (lf 16846274670) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 778315) (lf 135255903092846) (lf 778315) (lf 778315)) (lf 3522881)) (node (node (lf 9961376916589078724614) (lf 1008900880973955116) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819218590) (lf 891820488761327684) (lf 12819218590) (lf 12819218590)) (lf 8929278100447367282850) (lf 3506557)) (node (node (lf 116558702747780) (lf 123158724870216) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933703852041) (lf 135249057988616) (lf 48933703852041) (lf 48933703852041)) (lf 1958063) (lf 13087637548)) (node (node (lf 10847144907794593103878) (lf 1130493675953225742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1744981) (lf 8781388851895389683734) (lf 1744981) (lf 1744981)) (lf 3195149) (lf 79169132363792)))) (node (node (node (node (lf 1138823) (lf 7822194185559232315408) (lf 1138823) (lf 1138823)) (node (lf 15772016811) (lf 747682760227078164) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406036) (lf 135250937036836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3359007)) (node (node (lf 9731907717) (lf 10469425180) (lf 9731907717) (lf 9731907717)) (node (lf 65425170161703) (lf 1062939682415673380) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101305045) (lf 972868784883367974) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 9346855575561) (lf 112161863598126) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115943859833552900) (lf 138001997692998) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 89620801110040)) (node (node (lf 1261056275853262868) (lf 747682759421771784) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1679437) (lf 738667310071709708) (lf 1679437) (lf 1679437)) (lf 7852564533) (lf 1335350))) (node (node (node (lf 2483134469) (lf 954842291477413904) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1130511268676403222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118211661586583) (lf 135251742343216) (lf 118211661586583) (lf 118211661586583)) (lf 3375405)) (node (node (lf 42334217707533) (lf 7895981169550786134046) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564843) (lf 1130522264866586662) (lf 1564843) (lf 1564843)) (node (lf 70925010280529) (lf 1153030364848586822) (lf 70925010280529) (lf 70925010280529)) (lf 3514795)) (node (node (lf 97316511015049) (lf 963886874261880884) (lf 97316511015049) (lf 97316511015049)) (node (lf 12027736542807803314182) (lf 138005084799056) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1621353597059760200) (lf 783715955829489692)) (node (node (lf 990895282651873428) (lf 698139315498287116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1062962225558880396) (lf 738668411193950222) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2105589) (lf 13423370312))) (node (node (node (lf 1105927) (lf 10469212184) (lf 1105927) (lf 1105927)) (node (lf 105015105872015) (lf 16845766704) (lf 105015105872015) (lf 105015105872015)) (node (lf 12691760790363645214744) (lf 15838576720) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3424567)) (node (node (lf 112710479093893) (lf 117658348077086) (lf 112710479093893) (lf 112710479093893)) (node (lf 499757) (lf 1130522265537675312) (lf 499757) (lf 499757)) (lf 843843) (lf 3482023)) (node (node (lf 29138736029715) (lf 13422362688) (lf 29138736029715) (lf 29138736029715)) (node (lf 57729796874311) (lf 76974940848136) (lf 57729796874311) (lf 57729796874311)) (lf 15906726061) (lf 94568939159596)) (node (node (lf 1400995) (lf 85221547245580) (lf 1400995) (lf 1400995)) (node (lf 53331750395921) (lf 135249863294996) (lf 53331750395921) (lf 53331750395921)) (lf 3219847) (lf 14362001475))) (node (node (node (lf 11208351879) (lf 13690830872) (lf 11208351879) (lf 11208351879)) (node (lf 11879702701) (lf 16846340214) (lf 11879702701) (lf 11879702701)) (node (lf 1558297153620230170) (lf 747687705076613156) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3227973)) (node (node (lf 96216999387275) (lf 7896125292435443646508) (lf 96216999387275) (lf 96216999387275)) (node (lf 11806492703664705601584) (lf 972885282054144068) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7047258181) (lf 734172510832263184)) (node (node (lf 47830836387863) (lf 123158993305676) (lf 47830836387863) (lf 47830836387863)) (node (lf 99135754527527676485861384) (lf 7969876220142187741192) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17248936113) (lf 11678277678)) (node (node (lf 1368229) (lf 1130511268139532302) (lf 1368229) (lf 1368229)) (node (lf 64327135043605) (lf 792716004769005590) (lf 64327135043605) (lf 64327135043605)) (lf 3244303) (lf 9663873040)))) (node (node (node (node (lf 1204363) (lf 7379481334988652527632) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 1130512368053829652) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 118758396592166) (lf 1761367) (lf 1761367)) (lf 3522847)) (node (node (lf 900799099506311300) (lf 7822320292945868685340) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578646) (lf 1098968479434702884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 972874282441506864) (lf 14832803997) (lf 14832803997)) (lf 3424599)) (node (node (lf 44531361898505) (lf 117659421818926) (lf 44531361898505) (lf 44531361898505)) (node (lf 117111478853765) (lf 1130534361642156102) (lf 117111478853765) (lf 117111478853765)) (lf 7449927751) (lf 10939269144)) (node (node (lf 253979) (lf 891797947497889800) (lf 253979) (lf 253979)) (node (lf 59928820162573) (lf 90169483231246) (lf 59928820162573) (lf 59928820162573)) (lf 16443547861) (lf 117658683621440))) (node (node (node (lf 4630814725) (lf 7822320286348798918672) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 137998776270870) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 118760409858116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359023)) (node (node (lf 86321394720907) (lf 86865713987614) (lf 86321394720907) (lf 86321394720907)) (node (lf 1400987) (lf 1130533259983028262) (lf 1400987) (lf 1400987)) (node (lf 1585337444088922192) (lf 140746079141968) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3178857)) (node (node (lf 96766755192972) (lf 15033172020) (lf 96766755192972) (lf 96766755192972)) (node (lf 15503794375) (lf 1130533263338471512) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 954852741669879836)) (node (node (lf 10551816850382935736334) (lf 738675560435449868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16040681671) (lf 792711605111881742) (lf 16040681671) (lf 16040681671)) (lf 2056435) (lf 13691543628))) (node (node (node (lf 4764803079) (lf 11543085080) (lf 4764803079) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1269840) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15101272279) (lf 14496366680) (lf 15101272279) (lf 15101272279)) (lf 3473723)) (node (node (lf 7527046280383705464964) (lf 8264925065921484406828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564735) (lf 1062946279485440048) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3449251)) (node (node (lf 46732801187861) (lf 14227767360) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259986953) (lf 81372987424776) (lf 57729259986953) (lf 57729259986953)) (lf 15906480301) (lf 900814494413422636)) (node (node (lf 10773348927598900822020) (lf 1071941932861472780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5839167571) (lf 9445525680646158417940) (lf 5839167571) (lf 5839167571)) (lf 3514795) (lf 15033172035))) (node (node (node (lf 13356032135) (lf 14362001432) (lf 13356032135) (lf 13356032135)) (node (lf 11879686289) (lf 747687708499165220) (lf 11879686289) (lf 11879686289)) (node (lf 2056413) (lf 792723701350400036) (lf 2056413) (lf 2056413)) (lf 3211591)) (node (node (lf 9731956871) (lf 117659287601196) (lf 9731956871) (lf 9731956871)) (node (lf 581699) (lf 1062957274601717828) (lf 581699) (lf 581699)) (lf 7315693605) (lf 783715955024183312)) (node (node (lf 118208171532435) (lf 123159664394326) (lf 118208171532435) (lf 118208171532435)) (node (lf 119310502109321) (lf 891787499989942280) (lf 119310502109321) (lf 119310502109321)) (lf 17181819056) (lf 10939269172)) (node (node (lf 1368201) (lf 137998239399950) (lf 1368201) (lf 1368201)) (node (lf 12544308436063486509076) (lf 972859988790345750) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3457297) (lf 7379400270195359711248))))) (node (node (node (node (node (lf 90119) (lf 7379409277394614468624) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1130533258372415502) (lf 1400875) (lf 1400875)) (node (lf 134704738771141) (lf 107763145932836) (lf 134704738771141) (lf 134704738771141)) (lf 3522841)) (node (node (lf 9740205138888510980100) (lf 783712100559470620) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308920467) (lf 1130511269615927332) (lf 16308920467) (lf 16308920467)) (node (lf 1826971) (lf 7969885242734605287460) (lf 1826971) (lf 1826971)) (lf 3391821)) (node (node (lf 10671480971) (lf 1008901980485500974) (lf 10671480971) (lf 10671480971)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 918841536031588368)) (node (node (lf 117657878806662) (lf 1130480481410842632) (lf 117657878806662) (lf 117657878806662)) (node (lf 118760746287240) (lf 6493893502061884063756) (lf 118760746287240) (lf 118760746287240)) (lf 16443662547) (lf 123158389325876))) (node (node (node (lf 7158066364012550996100) (lf 79169132593168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 1130537656821645332) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426915254295) (lf 108863462883376) (lf 65426915254295) (lf 65426915254295)) (lf 3309861)) (node (node (lf 13624270987) (lf 7896161312436369653788) (lf 13624270987) (lf 13624270987)) (node (lf 11584834534455200006170) (lf 1130500274633703462) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6376054815) (lf 9445840948013237714992) (lf 6376054815) (lf 6376054815)) (lf 3539291)) (node (node (lf 44533509398537) (lf 524340) (lf 44533509398537) (lf 44533509398537)) (node (lf 8412670172896167502018) (lf 138003205521488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040911047) (lf 116559171977240)) (node (node (lf 1269899) (lf 137997836943368) (lf 1269899) (lf 1269899)) (node (lf 12249124497688531337228) (lf 130851414065166) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16577880279) (lf 1597504))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060943) (lf 1130537656955863062) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348761) (lf 13288210502) (lf 53332287348761) (lf 53332287348761)) (lf 3244337)) (node (node (lf 86321394720901) (lf 900806791725056030) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362575917) (lf 882802294390292528) (lf 4362575917) (lf 4362575917)) (lf 1153045214564942040) (lf 3342697)) (node (node (lf 12013707411) (lf 14227767350) (lf 12013707411) (lf 12013707411)) (node (lf 8486466154191170060422) (lf 138004547862632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315742797) (lf 89620801306654)) (node (node (lf 999903581552459926) (lf 1130511268005314572) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130856783528134) (lf 96766955749396) (lf 130856783528134) (lf 130856783528134)) (lf 208914994790460) (lf 14227767331))) (node (node (node (lf 4764917767) (lf 123151745187864) (lf 4764917767) (lf 4764917767)) (node (lf 26941189365777) (lf 15838961772) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101272265) (lf 134156257230956) (lf 15101272265) (lf 15101272265)) (lf 3440961)) (node (node (lf 25839664226315) (lf 900814488306368556) (lf 25839664226315) (lf 25839664226315)) (node (lf 4228309023) (lf 1130537658700693552) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3416479)) (node (node (lf 116558702747794) (lf 8265096218100487585864) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933166948361) (lf 108860778528776) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493627318318) (lf 1008900885470511148)) (node (node (lf 56628540203047) (lf 698140415144149006) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134419) (lf 6493992586751244533782) (lf 14430134419) (lf 14430134419)) (lf 3293449) (lf 783705503086870544)))) (node (node (node (node (lf 1204357) (lf 774698304369164304) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 1107970730014720014) (lf 11611234443) (lf 11611234443)) (node (lf 134704470204565) (lf 11006705700) (lf 134704470204565) (lf 134704470204565)) (lf 3473693)) (node (node (lf 9731907719) (lf 1008892084880834588) (lf 9731907719) (lf 9731907719)) (node (lf 64324987297813) (lf 1130522264732368932) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056395) (lf 1098968476817358884) (lf 2056395) (lf 2056395)) (lf 3178833)) (node (node (lf 11745353871) (lf 7896107279136445759534) (lf 11745353871) (lf 11745353871)) (node (lf 97926681115943860034904130) (lf 972886381565771846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15369543845) (lf 9664225296)) (node (node (lf 48929945346057) (lf 16845438984) (lf 48929945346057) (lf 48929945346057)) (node (lf 13758980235) (lf 96766418878476) (lf 13758980235) (lf 13758980235)) (lf 2007157) (lf 4496818230))) (node (node (node (lf 2483101701) (lf 9664118800) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 792718756635082774) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881991) (lf 129754184122416) (lf 122610110881991) (lf 122610110881991)) (lf 3227943)) (node (node (lf 42333143932939) (lf 123155772080156) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548443) (lf 91269867634726) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 972885278631592004) (lf 14967038111) (lf 14967038111)) (lf 3440993)) (node (node (lf 10035389090457605734408) (lf 13422362676) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8412670172895966150788) (lf 138004547862608) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15503777959) (lf 1597464)) (node (node (lf 103914386137229) (lf 1130534357481406472) (lf 103914386137229) (lf 103914386137229)) (node (lf 130305886822541) (lf 7231862345302922264590) (lf 130305886822541) (lf 130305886822541)) (lf 2023669) (lf 963880284506996808))) (node (node (node (lf 13221666949) (lf 954848888546885656) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 16845684774) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972287513) (lf 140750776959046) (lf 48933972287513) (lf 48933972287513)) (lf 3506485)) (node (node (lf 112710479126669) (lf 112160789856286) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074909) (lf 96767425773616) (lf 4094074909) (lf 4094074909)) (lf 843877) (lf 3244399)) (node (node (lf 7748434236364146507923) (lf 918844280247222336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 57729259987013) (lf 1130537662727225452) (lf 57729259987013) (lf 57729259987013)) (lf 7315497005) (lf 13087522846)) (node (node (lf 319523) (lf 137998105182220) (lf 319523) (lf 319523)) (node (lf 130856783495310) (lf 9932963860) (lf 130856783495310) (lf 130856783495310)) (lf 3162371) (lf 1008923977362178134))) (node (node (node (lf 11208302727) (lf 524312) (lf 11208302727) (lf 11208302727)) (node (lf 1369121227842879504) (lf 16846323828) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 778267) (lf 135256305746036) (lf 778267) (lf 778267)) (lf 3547567)) (node (node (lf 9961448974183116652550) (lf 11543248940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1441187619047702576) (lf 1130512371275055172) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1876069) (lf 3539325)) (node (node (lf 1237015) (lf 8265096220299510841420) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 140746616209416) (lf 57729796874249) (lf 57729796874249)) (lf 16040943791) (lf 95668450803758)) (node (node (lf 10847144912192639614982) (lf 747682759824424974) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327403610181) (lf 9002749780780306956310) (lf 64327403610181) (lf 64327403610181)) (lf 3244301) (lf 900799095143333904)))) (node (node (node (node (lf 1204359) (lf 8264916043329066860560) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1130500273425743892) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 140748495257636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3408159)) (node (node (lf 110510650499205) (lf 954848888547180572) (lf 110510650499205) (lf 110510650499205)) (node (lf 65424633159703) (lf 1130533259848810532) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 882802289357127728) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 26939175854093) (lf 7896161322331974303790) (lf 26939175854093) (lf 26939175854093)) (node (lf 117111747322053) (lf 1062958374113345606) (lf 117111747322053) (lf 117111747322053)) (lf 7986815079) (lf 94568939094040)) (node (node (lf 1261056275853262856) (lf 792718755695558664) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 59928820162635) (lf 792710505600253964) (lf 59928820162635) (lf 59928820162635)) (lf 7852433461) (lf 548918))) (node (node (node (lf 4630618117) (lf 1008885487811166224) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 891797948437413910) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9076798002144061571270) (lf 140749300564016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391789)) (node (node (lf 42334217805837) (lf 94568603549726) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564827) (lf 91269867831334) (lf 1564827) (lf 1564827)) (node (lf 12987084341976450662480) (lf 972886378143219782) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3539297)) (node (node (lf 792713258540826760) (lf 1008922871206674484) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 98531217821732469624815622) (lf 138005219033168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1621353597059760200) (lf 89620667072540)) (node (node (lf 990895282651873420) (lf 698140415009931276) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1062970472097464460) (lf 9002749776382260445198) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007257) (lf 954875282128011340))) (node (node (node (lf 1006706695) (lf 1008893184392282136) (lf 1006706695) (lf 1006706695)) (node (lf 131403384938639) (lf 13154607172) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691792317210304249880) (lf 15972810832) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3359035)) (node (node (lf 112711552966797) (lf 123155906297886) (lf 112711552966797) (lf 112711552966797)) (node (lf 499741) (lf 96764002959387) (lf 499741) (lf 499741)) (lf 106994141370981130044981282) (lf 3277173)) (node (node (lf 29139004497941) (lf 1008918473160097856) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535120453641) (lf 6493884492663606050824) (lf 44535120453641) (lf 44535120453641)) (lf 130307900154029) (lf 94568939175980)) (node (node (lf 1466531) (lf 137998105378828) (lf 1466531) (lf 1466531)) (node (lf 53331750363153) (lf 140747421515796) (lf 53331750363153) (lf 53331750363153)) (lf 3326211) (lf 14362894422))) (node (node (node (lf 13355835527) (lf 1008922871206674456) (lf 13355835527) (lf 13355835527)) (node (lf 11879702673) (lf 17180917787) (lf 11879702673) (lf 11879702673)) (node (lf 1827037) (lf 7231916400593078714404) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 9731956875) (lf 112161729380396) (lf 9731956875) (lf 9731956875)) (node (lf 1441222253865320496) (lf 1130522266879852612) (lf 1441222253865320496) (lf 1441222253865320496)) (lf 7047258149) (lf 774708755769425936)) (node (node (lf 47832447000599) (lf 8265105231896812109908) (lf 47832447000599) (lf 47832447000599)) (node (lf 119310502125765) (lf 882780300735184904) (lf 119310502125765) (lf 119310502125765)) (lf 17248919729) (lf 11677491246)) (node (node (lf 11208532105) (lf 891797947900542990) (lf 11208532105) (lf 11208532105)) (node (lf 12544308436063486623812) (lf 7969876227838769135638) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293455) (lf 6346382602065745772560)))) (node (node (node (node (lf 1335435) (lf 7822203192758487072784) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 85222083919892) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426915254355) (lf 130853024677926) (lf 65426915254355) (lf 65426915254355)) (lf 3178789)) (node (node (lf 1006739467) (lf 7896107269240841109532) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 1130537657895387172) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 96764003221552) (lf 14832738461) (lf 14832738461)) (lf 3277145)) (node (node (lf 44533509398543) (lf 123156980039726) (lf 44533509398543) (lf 44533509398543)) (node (lf 125907571875973) (lf 1098987171132375110) (lf 125907571875973) (lf 125907571875973)) (lf 7449927719) (lf 109962102112280)) (node (node (lf 221195) (lf 1130512367248523272) (lf 221195) (lf 221195)) (node (lf 59928551661581) (lf 91268994875406) (lf 59928551661581) (lf 59928551661581)) (lf 134706416615636) (lf 123156241842240))) (node (node (node (lf 9463472261) (lf 7896107262643771342864) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 972862741730230294) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777753) (lf 13154189380) (lf 1777753) (lf 1777753)) (lf 3457327)) (node (node (lf 95117487743115) (lf 963857187447668766) (lf 95117487743115) (lf 95117487743115)) (node (lf 2056363) (lf 1071947981182058534) (lf 2056363) (lf 2056363)) (lf 1585337444088873040) (lf 3211625)) (node (node (lf 96766755192968) (lf 524342) (lf 96766755192968) (lf 96766755192968)) (node (lf 127008023060679) (lf 1071975468972752984) (lf 127008023060679) (lf 127008023060679)) (lf 13355938164705535279146) (lf 10940022812)) (node (node (lf 10551960982613777399830) (lf 1130493675819008012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13624729743) (lf 882783597659455502) (lf 13624729743) (lf 13624729743)) (lf 2056427) (lf 13690830915))) (node (node (node (lf 1543626759) (lf 1008901980485435416) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 2056272) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384969) (lf 135254426697816) (lf 14564384969) (lf 14564384969)) (lf 3506491)) (node (node (lf 7527046286980976582794) (lf 95669054717996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362592311) (lf 1130533260654116912) (lf 4362592311) (lf 4362592311)) (lf 1876131) (lf 3187075)) (node (node (lf 117108525670547) (lf 14362001472) (lf 117108525670547) (lf 117108525670547)) (node (lf 48933703852101) (lf 7305586267904576503816) (lf 48933703852101) (lf 48933703852101)) (lf 130307497500845) (lf 900827139401121836)) (node (node (lf 11611185285) (lf 1130534357749841932) (lf 11611185285) (lf 11611185285)) (node (lf 14430150867) (lf 96767089967126) (lf 14430150867) (lf 14430150867)) (lf 3547567) (lf 15033983072))) (node (node (node (lf 1122313) (lf 15033171992) (lf 1122313) (lf 1122313)) (node (lf 1450157) (lf 1130494776941264932) (lf 1450157) (lf 1450157)) (node (lf 1810587) (lf 9002803831672416895012) (lf 1810587) (lf 1810587)) (lf 3227975)) (node (node (lf 96217938927759) (lf 123156845821996) (lf 96217938927759) (lf 96217938927759)) (node (lf 614467) (lf 1130533261996294212) (lf 614467) (lf 614467)) (lf 7852564549) (lf 89619861766160)) (node (node (lf 118208171532423) (lf 138000520839195) (lf 118208171532423) (lf 118208171532423)) (node (lf 118760746303684) (lf 972852292208951304) (lf 118760746303684) (lf 118760746303684)) (lf 17181802672) (lf 109962102112308)) (node (node (lf 1450149) (lf 972862741193359374) (lf 1450149) (lf 1450149)) (node (lf 119311307530437) (lf 82470352060438) (lf 119311307530437) (lf 119311307530437)) (lf 3490065) (lf 7822122127965194256400))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822131135164449013776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 1071941932995690510) (lf 3154485291) (lf 3154485291)) (node (lf 119311307415701) (lf 108862657576996) (lf 119311307415701) (lf 119311307415701)) (lf 3375389)) (node (node (lf 9740205143286557491204) (lf 8264925057125391384604) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133052920774802) (lf 891802896575283236) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728715) (lf 891802893152731172) (lf 1728715) (lf 1728715)) (lf 3457357)) (node (node (lf 96217938911367) (lf 11677384750) (lf 96217938911367) (lf 96217938911367)) (node (lf 1728707) (lf 1107993270875504708) (lf 1728707) (lf 1728707)) (lf 15906676901) (lf 954852740864573456)) (node (node (lf 117658348609670) (lf 698136016694919176) (lf 117658348609670) (lf 117658348609670)) (node (lf 7181279307) (lf 81373255860236) (lf 7181279307) (lf 7181279307)) (lf 16577880275) (lf 1335348))) (node (node (node (lf 1089541) (lf 954842291477315600) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 10403102742) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426780905495) (lf 11811815472) (lf 65426780905495) (lf 65426780905495)) (lf 3326245)) (node (node (lf 7453250302387237781643) (lf 8265096193911231774748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564861) (lf 882796796832153638) (lf 1564861) (lf 1564861)) (node (lf 1843423) (lf 972885277557784644) (lf 1843423) (lf 1843423)) (lf 3318163)) (node (node (lf 10035244958226898321416) (lf 918844280247222324) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7822338331541218279556) (lf 10402725968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911015) (lf 123158389325848)) (node (node (lf 1286173) (lf 1062934733338279944) (lf 1286173) (lf 1286173)) (node (lf 112713566560397) (lf 135249460641806) (lf 112713566560397) (lf 112713566560397)) (lf 16577781975) (lf 918844286085726280))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (node (lf 25841409253391) (lf 11007123492) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106505241) (lf 118760544075846) (lf 48934106505241) (lf 48934106505241)) (lf 3375413)) (node (node (lf 95117487743109) (lf 954849988058808350) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362575901) (lf 1130511270421233712) (lf 4362575901) (lf 4362575901)) (lf 140752589668572) (lf 3506539)) (node (node (lf 14161191059) (lf 1008923970718318646) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 138004682096744) (lf 1646665) (lf 1646665)) (lf 7315742765) (lf 900809546275553310)) (node (node (lf 999903581552459918) (lf 891797947766325260) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 122059348295822) (lf 107762072190996) (lf 122059348295822) (lf 122059348295822)) (lf 2105473) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 426008) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 16846258284) (lf 35737416622097) (lf 35737416622097)) (node (lf 1008925627905638600) (lf 135255768875116) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3473729)) (node (node (lf 25840603766799) (lf 963864884029079596) (lf 25840603766799) (lf 25840603766799)) (node (lf 4228243487) (lf 1107982275759226928) (lf 4228243487) (lf 4228243487)) (lf 1925283) (lf 3441021)) (node (node (lf 116558232961156) (lf 116561655005256) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259970569) (lf 9127460872) (lf 57729259970569) (lf 57729259970569)) (lf 1958123) (lf 11544059948)) (node (node (lf 10846928735012479320070) (lf 10403037198) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16309182611) (lf 7231862349700968775702) (lf 16309182611) (lf 16309182611)) (lf 3326217) (lf 79168327057424)))) (node (node (node (node (lf 1335429) (lf 7379472327789397770256) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 698140415546802196) (lf 15772000427) (lf 15772000427)) (node (lf 9003002018649834406084) (lf 129753378816036) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490077)) (node (node (lf 110510650499207) (lf 10469408796) (lf 110510650499207) (lf 110510650499207)) (node (lf 11363716799950764785684) (lf 90170356203556) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1663131) (lf 1107975676206317604) (lf 1663131) (lf 1663131)) (lf 3244369)) (node (node (lf 6420178585566483398790) (lf 8265042160611307880494) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97926681079912863791333380) (lf 1130522267014070342) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1099008066820014244) (lf 13087408144)) (node (node (lf 48929945329673) (lf 738675560167014408) (lf 48929945329673) (lf 48929945329673)) (node (lf 1925323) (lf 135249326424076) (lf 1925323) (lf 1925323)) (lf 7852679253) (lf 109962102112310))) (node (node (node (lf 4630585349) (lf 900799095143661584) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 1130500273559961622) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311441649815) (lf 130853695766576) (lf 119311441649815) (lf 119311441649815)) (lf 3309863)) (node (node (lf 24740957921293) (lf 774706001621647390) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056381) (lf 137999850012710) (lf 2056381) (lf 2056381)) (node (lf 1826975) (lf 972886377069412422) (lf 1826975) (lf 1826975)) (lf 3473761)) (node (node (lf 79724190736521) (lf 1008918473160097844) (lf 79724190736521) (lf 79724190736521)) (node (lf 1630279) (lf 130852286480464) (lf 1630279) (lf 1630279)) (lf 1108016365720617126) (lf 774708756574732316)) (node (node (lf 846763051944411276) (lf 1130537656016338952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1062970472097464516) (lf 7305649321597894688782) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2105591) (lf 13423108168))) (node (node (node (lf 13221798021) (lf 963856087935844376) (lf 13221798021) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 11811553307) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287234073) (lf 14496235600) (lf 53332287234073) (lf 53332287234073)) (lf 3359031)) (node (node (lf 112711552868493) (lf 116558836432926) (lf 112711552868493) (lf 112711552868493)) (node (lf 499765) (lf 138000521101360) (lf 499765) (lf 499765)) (lf 876645) (lf 3285391)) (node (node (lf 1220629) (lf 963880277192015936) (lf 1220629) (lf 1220629)) (node (lf 40136939708425) (lf 1130537662861443182) (lf 40136939708425) (lf 40136939708425)) (lf 13429720636300764741676) (lf 783720904101576748)) (node (node (lf 1351843) (lf 972862741059141644) (lf 1351843) (lf 1351843)) (node (lf 53331750395977) (lf 129752305074196) (lf 53331750395977) (lf 53331750395977)) (lf 3187075) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 954873077803057176) (lf 13355786375) (lf 13355786375)) (node (lf 11879702701) (lf 16509747227) (lf 11879702701) (lf 11879702701)) (node (lf 679963) (lf 140753863966836) (lf 679963) (lf 679963)) (lf 3178821)) (node (node (lf 9961448981879765196806) (lf 7527172396562072010796) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11806492703664705601584) (lf 107762542051396) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 7315726437) (lf 3383707)) (node (node (lf 17044108140563) (lf 116561923440716) (lf 17044108140563) (lf 17044108140563)) (node (lf 57730333745161) (lf 792708306576998408) (lf 57730333745161) (lf 57730333745161)) (lf 17248936173) (lf 95668450885678)) (node (node (lf 11745419399) (lf 792718756098211854) (lf 11745419399) (lf 11745419399)) (node (lf 48933972254741) (lf 792716003158392854) (lf 48933972254741) (lf 48933972254741)) (lf 3162383) (lf 954842291477086224)))) (node (node (node (node (lf 1335431) (lf 94567664025616) (lf 1335431) (lf 1335431)) (node (lf 59926403964965) (lf 882790749048438804) (lf 59926403964965) (lf 59926403964965)) (node (lf 9003002017000365523092) (lf 96768163708966) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440927)) (node (node (lf 13490004101) (lf 10469507100) (lf 13490004101) (lf 13490004101)) (node (lf 11437260579116744491030) (lf 1071946881670430756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101304989) (lf 9445615768031868780592) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 44531361898509) (lf 8265096203806836424750) (lf 44531361898509) (lf 44531361898509)) (node (lf 125907840344261) (lf 1130533262130511942) (lf 125907840344261) (lf 125907840344261)) (lf 7047274567) (lf 95668450738200)) (node (node (lf 1261056275853246472) (lf 1130500272620437512) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 59928820162629) (lf 6051198666989325418510) (lf 59928820162629) (lf 59928820162629)) (lf 13724904574675183108148) (lf 1597494))) (node (node (node (lf 2483200005) (lf 9664200720) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1130512368188047382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191327264458147414166) (lf 108864805060676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457325)) (node (node (lf 81000834017446539126980612) (lf 95668115193886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2056383) (lf 137999850209318) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 118754235842640) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195235)) (node (node (lf 79724123619464) (lf 14227767348) (lf 79724123619464) (lf 79724123619464)) (node (lf 12027736550504384708614) (lf 118757658525784) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 197919140266056) (lf 89620667170844)) (node (node (lf 8117414155484147122316) (lf 10403020812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8707854107422429315212) (lf 9076536752677232869390) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2105561) (lf 954875284275494988))) (node (node (node (lf 1543577607) (lf 10603446296) (lf 1543577607) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 16845930564) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441764553) (lf 16509747280) (lf 119311441764553) (lf 119311441764553)) (lf 3391803)) (node (node (lf 6346382602072256233604) (lf 783720896652492844) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684992669) (lf 96767425970224) (lf 12684992669) (lf 12684992669)) (lf 1892581) (lf 3211639)) (node (node (lf 46731190542357) (lf 13690830912) (lf 46731190542357) (lf 46731190542357)) (node (lf 57730333745223) (lf 78074452492296) (lf 57730333745223) (lf 57730333745223)) (lf 15906676941) (lf 94568939257900)) (node (node (lf 1351717) (lf 1062934733606715404) (lf 1351717) (lf 1351717)) (node (lf 1513254010118275088) (lf 6493992585651732906004) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3350935) (lf 15033172003))) (node (node (node (lf 11208417415) (lf 14227767320) (lf 11208417415) (lf 11208417415)) (node (lf 1450159) (lf 17181139072) (lf 1450159) (lf 1450159)) (node (lf 1810643) (lf 7305703376888051138596) (lf 1810643) (lf 1810643)) (lf 3342661)) (node (node (lf 87420906365063) (lf 8265096202707324796972) (lf 87420906365063) (lf 87420906365063)) (node (lf 1441222253865304112) (lf 107762542248004) (lf 1441222253865304112) (lf 1441222253865304112)) (lf 7852630117) (lf 774698305241579536)) (node (node (lf 30238650327059) (lf 117661971955796) (lf 30238650327059) (lf 30238650327059)) (node (lf 110514274869385) (lf 891787498379329544) (lf 110514274869385) (lf 110514274869385)) (lf 17181819116) (lf 13087653934)) (node (node (lf 1450151) (lf 1130512367651176462) (lf 1450151) (lf 1450151)) (node (lf 12544182333624451366932) (lf 891795194960723990) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3375377) (lf 702640710196887568)))) (node (node (node (node (lf 1597579) (lf 7895990169053459496976) (lf 1597579) (lf 1597579)) (node (lf 59927477723173) (lf 972862741596012564) (lf 59927477723173) (lf 59927477723173)) (node (lf 65427317923927) (lf 135251071254566) (lf 65427317923927) (lf 65427317923927)) (lf 3195173)) (node (node (lf 80396297311661228071944203) (lf 109961632350236) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 516147) (lf 1107975678689460260) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 972874283515314224) (lf 1826911) (lf 1826911)) (lf 3359067)) (node (node (lf 26939175837705) (lf 442420) (lf 26939175837705) (lf 26939175837705)) (node (lf 125908377247941) (lf 1130537660177088582) (lf 125908377247941) (lf 125908377247941)) (lf 7986798631) (lf 109964249595928)) (node (node (lf 1286299) (lf 85221278613512) (lf 1286299) (lf 1286299)) (node (lf 12249124497688531386436) (lf 96766553096206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 2023543) (lf 524323))) (node (node (node (lf 10000343173) (lf 8265042144118633463824) (lf 10000343173) (lf 10000343173)) (node (lf 26941189349391) (lf 85222218334230) (lf 26941189349391) (lf 26941189349391)) (node (lf 53332287348821) (lf 129755526299716) (lf 53332287348821) (lf 53332287348821)) (lf 3506479)) (node (node (lf 112709673787531) (lf 10603626526) (lf 112709673787531) (lf 112709673787531)) (node (lf 2056347) (lf 1130534359494672422) (lf 2056347) (lf 2056347)) (lf 141302345490649) (lf 3228009)) (node (node (lf 96766755176584) (lf 1008916274136809526) (lf 96766755176584) (lf 96766755176584)) (node (lf 118210990497927) (lf 1130534362850115672) (lf 118210990497927) (lf 118210990497927)) (lf 16040960235) (lf 10469531676)) (node (node (lf 10551960982613777399822) (lf 747682759690207244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16040845511) (lf 972855590743834638) (lf 16040845511) (lf 16040845511)) (lf 8658002029) (lf 13691805772))) (node (node (node (lf 2617368583) (lf 11677319192) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 14496235547) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709622493385) (lf 140751984918616) (lf 123709622493385) (lf 123709622493385)) (lf 3350935)) (node (node (lf 7527046286980775231620) (lf 94562295382060) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362592303) (lf 1071953478740197424) (lf 4362592303) (lf 4362592303)) (lf 1990887) (lf 3219847)) (node (node (lf 117108525670533) (lf 15033172032) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729796874309) (lf 675614716265152520) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676) (lf 918828892922937388)) (node (node (lf 15369347237) (lf 1098963530625744908) (lf 15369347237) (lf 15369347237)) (node (lf 16309199059) (lf 108861718052886) (lf 16309199059) (lf 16309199059)) (lf 3178761) (lf 702640708586242064))) (node (node (node (lf 13745036271621) (lf 711654507326717980) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879686289) (lf 792723704772952100) (lf 11879686289) (lf 11879686289)) (node (lf 1827027) (lf 9076590807967389319204) (lf 1827027) (lf 1827027)) (lf 3293511)) (node (node (lf 10671497359) (lf 95661135921198) (lf 10671497359) (lf 10671497359)) (node (lf 680003) (lf 1071964473856475204) (lf 680003) (lf 680003)) (lf 7852564517) (lf 89619861782544)) (node (node (lf 86871553228934) (lf 138005084799003) (lf 86871553228934) (lf 86871553228934)) (node (lf 972888033719779464) (lf 74773770665992) (lf 972888033719779464) (lf 972888033719779464)) (lf 7986913395) (lf 112161125400628)) (node (node (lf 1351817) (lf 1130522263255973902) (lf 1351817) (lf 1351817)) (node (lf 134704470319301) (lf 972859989864153110) (lf 134704470319301) (lf 134704470319301)) (lf 3522833) (lf 85771570872336))))))
set_option maxRecDepth 524288 in
private def p21321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1702194c30106510c96180832499f701ec67d4d0b8602342a6d2c67f0d4e1b0c29b433185f63694198423986c637820f6c519039a377c0f6423384660aac11c4de788f20f2a2b2c56b0af1133e2b284cf0a6137962b5857a9b2f00e46cb4dbb8a2a377c6c94d1780860df233cc47508f20f1a19ac517066a345c6bd465d8a0a36ea307c60f054a1acc32e46318cbe18c219ac2fb0cf20cd420d81849a9f073468f82431a9d378e1c583b49aa307341218d509b3b145c6ce4d6f8a2e35ba6f0c0391a5233c46cb4ddf9a9a14d26eec4f30a2e35c26edc4af1bb30e2c1e24cd3893a334a348c6e50d21365e17c84f31b2d374602c85351b8237426e7cce105d9102e17d8dce8803102c200431185f20c426ebc1cd03d937560898084899701dc0e884ca9ba7145c1994dd18056063c0434dcf88460cd26d0c1cd1b41373628c8dae9b97028c2484dc989e6371e28985329b8b047c0424dc389e235ea6b9c5e71ae614ca6e0cd730bcd0f061e084908da3126420943cd839a1474125853b0da207b21e4c3c909020f322f7c6dd0bdd1b3636c86cc8c5318a413646d18aca18c432f86d08cab1bbc32a82a49b5f07346d74419807e026a20ac41508ee1062195c3010655352e24d81b08c53352c3144dbb860201246dd4dbf87160f2a6dec53b0a9d138627084e3004936ee1d683289b730eac1d384908d6f1b7c35b84d48117000c0764089811200040454db785f200bc1884db58a4235226d9c6090c2935561e1813c8ce335543384db1805e367a6d7c24103d51b1636286309b5b101c0b14dab99f219ea6cecd9d0c6136a611583ad01b5369e27785349b4b14d46d1cd330d75368612181ea9b3f0be427e83ed0621367632f8681066534f618183771a79366e1ee84389b33160c28484ea9b2f0fbc1884d958a12101469f4ccf8602333a6c9c2951b151b1632f86c50a612e4e01680291725179635385e49b2314a403783449b1f00f40978d689b1707346c545f38c5a1b642f94d8d801a00240bf4d8b8a32018c0f648df89560ce421a46d7894e131a2d1c4d50b461adc36f86d6830f0b2416988de8307061c00a81829b1331bc60a828d17a9361e17084a3174136161c583c69b07050c0b04d8188ca35fe2e584c899a7006c0618cd29afb02cc691854d044e1ba431bc6d30c6d35ee28b85349af3081c1274d778a1a078a200c401092135d6082802483e30ba40f8468b8bfe0e94336868a9ae7197c3624d718a6a35be2e786ba83b3072c019822103b135b6050810e9ad712ac2484d698142036a66fc1a119be1242295c15d1ad1132e29581f08993132c23a84c88ca71b6c3294d69893606ca0e3c2e9038d06d60cf81b49acf028406c4d6587be162a6b1c1d3041a00926a4c05b1a91173e2e7867906653586290833385f60cca6afc485078d357617d806706691b5631186cf8d9e1b526adc1d10a4e13aa6accccd0bbd355e042861f8c3e355636f85e09aa71afc322c6d90c8935462998d4f83d6353666686ba9a971b743204d4985f60ccc04286790dba177a6a3c36d06a626726a2c069078d350e1fa8d418dce1a4e36d86929a7f0c041bd8d3d80860caa69dc4eb0b76161c2484d39854a198437786549a6f0b7c177430f85f20c3a69ac61d1a671b7433c4d3188fa123c1d847f1839607623f0c7f10fd205e43f045858b761612697c2f909e60d7c1874d2d8bda1882695c4a7098516162c284909a5313cc1b1853481c3050c0b140dd81ba002c0704ba1974212e2693c499062a0ec2692c19b05ca05c40de4d1985be3462691c2d30a9a170a690c4bb17430bcc1f8c6b10d6619a20e2c1a1038906a62ec861682d7066425c83f1035105960b2800d02d5174e02683268ba3001c2e985d08c071b6c301425180b604841288c44881313d40ec4251823e048402c805500a6309c5d08c1904a233ea1ffc3ff0812124268fc5130a6d347624c83b49a3701340b34d1985920bca68bc6dd0d7534060cf8d009a2b050c0c24d138602073c0278024875314141d483249a2312642484d0f9a1a14d2365c6dd0d95281e5048a070921343668486bc9a17143402783288ceb1a9c33a4d098dbe187a313c04b02cd175e2eb8626814f0694053469d8d9e1a72680c491055e06da30dc38b0761177630d84bb0bba1ad2309cd010c25341e0e881f0829305240bf4d05828605fa681c10d04b9340637786a899ff057c0ae802499fb126420841c7895e068408681c699f7074429681f08bdb1b642f646c98db21b2267cc6df0ce11a6e30486aa8c6b1b9431a45d98bb21a6a67bc6750d4e189217bc49d05ed33d632586db0c1533ce29a8cf18ce21b7c35e4cef8c961b6c3734ced85ea1baa675c0d3036933a60e981d50581339e105823499cb0b746684ce399aa0bc2670c6630c131b9430445fd99aa0bba2edc5db0bf9337e0a581c48c930a3c33186e50c91337618283070921336e0a7858d082533660cc81a899af053c0c94cd58dc6198a669c1670361240e16f82dd12053346141829a999f14241954ccd8dba18a2335c5dd0cd518f6369863c8c771bbc31d4ccb82860092664c1a1038d331e1ee84128dc71b943714cc58cc2330e37786128c331acc30c42f7833e035416b81b485eb176c30741b3833e06ca14ec2f7053a0bd2660c19b09460b840de4cbf85ba0bd265ec38f0789) (ReplayFast.packedGroup 6 0x1242605c5131ae130060268cce878313fc5da43bd877a0f025f5c51d1b412fa637685c497cb146c01481211a912f6628e80590236092c0428d5903d52f5e1a9853297730e4c1998dab061d2ede679830e976b00cc10c87f0976734342664bb184da354c2664baf88ea10e25d6c3dd1ad52eae24c8de297330d8c28087f119ee0c425cbcd0f081105be0b78006900b20f43f681731009207627a8d0e8fc312ac6df46dd9a121af429846db9a12076a369c03b09ea14cc35e8cf91a120c3c3f88393042a363a359c4f50a691a3628c86ee8cfb00ec18883eb02cd12ce28c8bae877312cc67d43b3876611e41dc45f38ab615e229cc51706a60ccc33e8d330d1e1aec359453784aa149c68344b3821a060a23fcde90dbd102e032840a88ab12e432b86aa88a3084c27543d988fe121c1e543cd890a123c1e34295881a0cb2001c1fb0005018e36f839900c503be1cb8d2e80c714e41eb405d8cb6181a001c3cd1812080402e8347176631cc63d8d51190e0ddc64183791912090408e805f0132018c5f480030a3e323c2d78c9109660f6434685ef199a03bc0f381b902e21f82001c11d00be36bc2f986d30c56000c67c8d9f191a0a542d68c8e852b0a5436e406398e62ecc63d8241023a024404c837906ee322464180630a3a147c6458c8f1a2a16b45ec841507de15ac40e4063976631cc63d85f30372060a02ec201079a30245cb834700c614dc02e8b990db5018e1a3837906ee11545d58bb1175a018c28c84f31a5236ec0f686c1176e1a742d685af176a2ee41f6845088ab300402e8519173631e463a84f31a5236ec0f686c118fe1a742d68c7d07da16bc6408451896611540ba8450972f08045cb83cc975f35346e64b97868e2e5c5eb8537975614dc5d74bd797d62e665cd853718ed2e5e048834706f20ddc5eb8b9917562ec45d68519047234545cb4bd798022e6c63c8bd718e92e6e5cd8dcc97af146469482390d7633346e68be51a2a2f5a36dc6db18e1301e35d8c059a6635825f6cd611a661aec3774beb990a31c229bcd611a6614da5f3ccf917c71af42664b9b999a14da20bc6c309990f361e6841700da1b1c675482b89e214d236fc0351af913f627e8310882f2e6c20b83cd0402301a359c3d70a660e4c6cb4417882e0f34037868104021aca1e6cc09079a1b7c5d5806d0d8e370a36fc417079a2e646048c0b1b862ecc6cc8d910a3236545db8bb5052a13c43628d8a879b0f3403686df18111fa62b583c88dbb1fa40b9882a879b30241e686dc8da7090436943cd9812105c605806f1b221a041a2851117c6300460483cd180917ce08e85f2879b0804021809b027619746088c13181e0a541e64be397ce2fa45f18beb1b2a017c1258bed09e21b140f54c0b981630226cbc4ed0651303605180d88d67365c02e8c0d180230443598c029b2f2fa45f18beb1b2e2f92602cc0506be30325f3cbe906be2f9a339c411090e0ec229cc68f0ce514de35d84cd8a72133429b4ccf881a333a543ca87151212426f5c4af0385105e0358417001a06126f4ccf10ddd35366a686ee80731bbc27980390d7a33e41884dcd80be37326d2c51903d51bbe27985328d0314941a2441780d61a040c2814b0286006c04d820102761bbc33c8417094e36926e1cbb306a62eba20bc67908ce16d40c18417095e332432e8d85054e0acc11881b301bd1bbe0c2814b02860d1426b85250dde129c1e584791b4b16dc2634d9997660d7c5d646ef88ce16d40c184af079611e41c586ee8d0336641008c090d0207ec6034d9980d630241a286c70a4a08046058c03173630346008c111b2f017c3594c0b981a0da460545f380be09040f585f301dd35f61cc8d2e980f2e6c6038c011806354603086309a9f14141944ceb973630346038c8580c21b6e28b86da8ddf0ca420b46e588fe121c1e346df8d8e1b766068353180d02ee05d80248da703b42f981ea8d031b4c6428353191118c66b0852104821a0431881ea8db7369419946d989de14c2369c36906a2321a363c52d06890f3602f83cc8d7314646a846b38a32353a358c5190a6d1a9e1698d7c8d4b0d5c6e146a380aa3732350c3011b3110260e584088377066c0dd41bf833606fa34fc49d19d5076e0e581da835706640d5430d85f20c32189c2f9062506f60cd81bc83cf07340f341eb839a07aa0f4c1cd03d10cde17d83368cdb0d8c6cb409f8cda027a308c66d0c21181633686048bff19b42ff46598d66196234bc6b30d611a2635986968cbf1acc34445d58cbe17522f3c65f0bcd19fe353867e8beb1a9c2fa46878da61a1a341c6d30d0517ee36985fa8c971b6c32546578dca195a2e6c6e50b991a1637286848cb71bbc32d464f8dde193a347c6d90d1d17ae36f85ea800f1b74003453d8d8e14f226ac6b909a911ce35284728cb71a7c23946598d4611ca32bc6a108e50a9632c82a48bd3196c15245cd8cae0a9204fc5e9013d001e2e680068bab17540034d4b833e352a6c8c3031b2107c60e881f09aef073c6bb4d658b7635920ecc4fb03b135860338d608ba70c042e943a986020ea20a6c1a30299162e2dd858a835f067c0d741b1833e06c20dbc19f036d078e0e781e2864f0c04193432d86020cb22a0c5bd0a810d161818344850f075414343e9860e0fa20e1c1a1038507260d081c8838306840e04de185aa)) (q (ReplayFast.packedGroup 6 0x38ae29f8d5a95b7068c0d0842f03012ae627984f5158a013c53f49a78a2a14d23fac35f08fd13860d181a509c1173e2f38250815b29440568a648107015c0c4808283b3027408a80b6815b0ab415d823503b202b44c585cf0086295423e848f00860edc10e839d012620440918a5a8b9f009c4c180430082270c2e789bb13a61024312867501de272a056c0ad136d054602d84ef06b6145c60840ad823e087403e857903b2009c15682bb046a123c23e83b502a21fd41cd89a7164e2c240278c090396322430e86250bca0f0c09c89f900aa02b46b547f5891e11f41da811f043a01f415682bb046a1fd20a8c48f08fa0ed408f821d00fa076415682bb046a05443fac13f1021054602d811f0736269c593804f19063022056c027033e20443fa86f70736269c056804d000e054450e4671861e19c40424a939a12190a503c125023e272a4ebc1a3034206244cac17f14511d862518e108ebb091408a826c8e730db457746f980b618c60428dc10ddd07660ec85788b9f173c71589d68b9f086410e8a9283c30784122824115790786247848508fa122c4f68243140d076615682bb046a123c23e81d915b627040f083b514fe088455c839b159907864e08adb055a0aec11a848f0346067c23e81a5039e344c01283b7158a0c0c1ce84f9006a2b243b08739015e1c140f087a9061e026433b89950bce38c20f0c34d15ad076615682bb046a123c0d182b508fa069437c875d03b2095c0f081cf1a2600941db83030b9e26fc4d889c3138e017c318834d13a5173e10e8e330ea1078615a82ad057608d437c81d904ae1d7424781a308fa06942e7821d03c21d440128301076e38ce55c839d1ab32a9c12089f08b9f26fc4d889bb0482086c3a841e18eba087415682bb046a1d740ec86f909ba123c242847d076a0f1c55c8e33134d07663ae82ad057608d437c848f08fa0ed41e181a3034a078410e8ab9134e0e6c1808d13155a2c240128c090a42019c26e81d9065218741a385ce83c3068c0d281a11ab226ec10d8ab9134e0c0401284e909ba138c27383290ad6078404c810e9ab30f0c4e389cb034606940d081cf1a2600944e189a706921ea42b5810f165702641c04b159ab2021257dc2e105e12ae60d181a50ebe1d8401249a7934e0e6c1cb89c2934f272c1ce8aee8ebb0ab415d82350df2068c0d28ab90eba00940e784dd16562bec7198b150a42275c0e78a930432067c397803309ba38d43af832901620d1c37a8d490132269a71ac48f08fa0ed2719c48f08fa38b41da83289c5b0ddc1014b2b855a0aec11a81cf1526275c10c848f08fa0c241db8b2b0ebd2d0e04c82028ebb0ab415d82350df21d72595c39916551d765a18ab906062c54033852106022bec1a684f30eba19fc199475d8a421b0c5eb8b2a8df3123c0d1847d034a0744012830106060edc71689d715f62c5401a86f9152607d44d38b43023e0d9c398c5171a911be61808afb006a067c10c87610e6202c45a186f906062c541808afb069a10243ae8625013217944d38e3180b60212716c47d091e0c041db83031c5a086c27d87611c62270c4e3803b13a6145c1a68b969c630c04019839d15ee086c181830115d613ec28b8e2f8dba1022716c3011c5a08743b0839d07362bba716c1f313751d460d181a50ea21d3c0124e2b843626ea714c0b50355078610181cf004a07842754e278aa2155c2754e258b92388e67185c28fd30ce408687e89c430b7414b82f11c3f194c3324e1d83a6074412b40a5893602940508491055e06d270dc17b02fa009212ec21104b938661808305075d385e250895c9c2b383434d84b89c271a6c25d45ff8bfe1ad219ec33d06f938460df8e0f8c2612e2706c2d1015e06aa705c4a3119135062ca85c51a820aae1ed844107f107be16282631c1103e615582a703de03e212fc50b03c5096e12f82b304b536666cc8d229c13081c1134e07819a06c2702c20704ca1a9a701c595051d37e61f2814c8d1337e4373464d8722029a323c0771a0918fe2e68651052d186630c863e88df0a3c323864d0caa1a2423783f89c0315342e24df5892e37d26ffc38b075d37f62ca8dc69bf715ac08083ca9bf31a4c1fc4def872237ba6fbc5590aa613aa6fac5cb0dad34ae24984611a5537ce16785950b8137c606380bd004937be07a80a69bdb14141954de999aa170a6eac413090e0ed26e3c2cf19de17026d5c2d71b55370e2b5825881f303e412b4dbb8c221a626d5c4971ae136861ee84369b331bac34b84b49b2f01e46824d958a8608d26c8c15519b133be677828e9b1711ac1d14d7d842e17326b9c2830ca935c606581b4976b14045da4d6b80aa04640414ccb80e2332a6a9c1431a2505160a282869aa3078c06a81649a9b01cc29b4ceb89ea00b42f085df1a12333420481db1b4a333e16582070bd118f6016811f1aae3222128c08704a202222f4c51900b236946eb828305c6093c31e85e89923146435944fd87e613f2647c5190a6918ce32a8633044d31ce2868c728cfb140433e4c8d827a0372645c049064d322627a8bb4990f1434027832c990b105c0424c838a2e0d6c0168c7f89ea304263ec02f010d105e2f2841698f713d46e34c7989ea144c6878bb498ef00a402a8dd498eb10bc1ba86c698e7013c1954c718052144c0908c119ae60212216c42d0856) (q (ReplayFast.packedGroup 6 0x1c2ef475d834606940e8807b0049134e6ab87f083cf123c0cf847d034a037406b8049075d05de02c808481d314743fa4007839a17bc66681eb03ce03a42698177000d1d461b6851918fd18c623f863115dd1ce616a85c28e673314178470586da13d463846f9888e05cc51e46758346067c6d6462999122a4c13645f586aa2f922e7c2430c522faa29bc03514a226dc08a811f13ce01a44c540418076140429b8bb4806b00d40fd80408a6f33dc18742ad903a3222056c02506060f1a055c3030789025e0ac8d40808300d452882bb055a0ad40d281a1008208bc04b8537015609640878111015a1ce44db40ad8e0a1d42055c097015a02aa29bc097015a29440558a4b048629a2055c3c314b1025e15682bb008208bc52d803514a2173c04b80ab043203b464486250cea14dc36f8d588a6f1d9c37c40ed9402090455a40ab94f609044f4409794b629442e78123056a0aec12b82ad008208bc0cf80970e9e1ccc10c80ab14f627a402f80ed0bea18bc53d8dcd151d025e52d8a510b9e048c15a82bb04ae02b41568041045e00d40d181a50df2025c29b80250e0a0864541835f151d1c16049880a8df3068c0d283010086009204bca5b14a2173c09182bb015a0ab4020822f006a123c0d1819f08fa06941d88537012e00922e7c0ad14b600d452881a3034a271c4df89b106061be401280431386173c25989d28df3296c15a82bb04ae29444df89b1023a090409d86fa8b9f270c1af89d2815b123c242832f078e173c19782ad057601041178a5b006a2944056848f08fa1be44c4870507621d741a9834915ed1d76091819f0eba025e04b809310721fec05a880e8ebb068c0d2875d00491c160d181a500860094382875d8eba06940d080990ad6043a3aec75b0e7308645234705868e0d4c1a88ded151e2cdc202840704322d24510828d0ea51be64df89bb13a60d4c37bcc07192117ae273855e8b9f296c18085cf138626fc1a4852117da274a2e7c5eb0576123c23e83010762296c01a82b51b860c040d281a1021e29541cc83490b9d17ae247832f1abd010652d81a50346344c247847d0762073c01a8041004a14dc52889b7034a068c0e78041004a344c52a812307320d2438285cf81321ea229bc30314b1146e15d82b5034a068408783c304b102de2f580b684bf040409c42518346067c0258160806b00d453041d98a3635220e5cd2d016d05be025825e806b02b4128853f006a294415d81a3055a069423f85051a2608bc0b78983131e267c10c803319120d4c310899b0bda0f0c4c381d90726157a0b7c2ad057606940d1803508fe344c1178251068e29440d0836f06da0d6c5038b2313962e4c6048b090396086464483c30d021874312813913f210bc2f286f71002027402a8a3902de35aa128c035034606941288d1308ff11fc1b3873888ff267c1af899884a300d452881a5034209444c189ab131e267c10c8c8902461884322875d04da261c11d813f021d09460d181a506de0d9c1b6835b140e2bbc59189cb17262cbc6048b090602086464486210c4a19142f2826d04862ab40e88c75004a28e40268083143900d6528898b006a02b450389b30052173c1288731091e121423e848b150e18f463c805900aa2c64555853713e90e065758bb1150509460148a07091e068c23e81a51a260ec41c082510e622baa128c02904a22c2428b86f884a3073c01481a3033e069436f839908fe19dc3d488990a2e179c01282510096249c0aa8a188b9f262c0568a51006a26cc014848f0346067c23e848b034a0c0c4da8b2313b62a2c0e78d13004a2bcc1d8838500961b7c1cc8411143e19dc44c896102ae173a4edc63d18f2015459e83c313f926d60568a51006a262c4d989db148e02b4528898b006a26cc4da8a0713b60c0c0d181a5039e344c012804b13c62bfc50b8d1f00521af43618cf90bca020c56d89de93c70c0c0148a290d7a1b0c67c85e513c61b7c0418adb147128a66e48063165d26d650384171369278e0d181a5039e344c012804b143a1b7c50b49df834606945148a391a261b7c51849b5805231dc042805715b626d24edc63d18f2015402b8adb148226d61e189e49367281c4e78bb3136626ec0168417010a015c4da49b397660c0c0d181a5039e141c68980251386009c02589b313b6020c4dacadb1369276e2f085e519f21b0c27e8dc90dde277c4ed85150a3214fc4f189bf0b06356a5d9c1a3034a271c5d9851700b6344c4e1802f0c612ece4dd89c71763016c6414995810a016c52c4989891e12141e24051878604e201aca510346069401a8989130626646898051131d262652889891386133408f80290d7a1b0c68485e519120214541805903e62a9a4c4ca510346067c0d28d13131226ec01684cd0d861794718818d031e26d44d98993809a360a4c4c051034a068c68984170052068c0d08251031a26520b4cd0d134d01465d98c88806b294420b803517ce00bc27983090cda0c441f58169023e02140288059033e0594509405182d2047c042805b034606940e881f3131228640288e329313067c0b24169833e05944d94035930600d428885130a3226ac4c98d071a9a07cc11d8987131e045410c8bb0806b00d427981a3033e14d411c86bd131233e46848311176a0fac4c7804b02d138ce18180249c63022412881251395) (ReplayFast.packedGroup 6 0x786003898a83af00ec28087f080e7067c0d280d70ab60362029c0530fce055c3fb405382b605643ef400780fa29940038053068e197423f8053000e29941a3865d15ee0d84593405394c2001c532819f034a01cc0298027005e00b4405881c80a701cc12a800703ae014c2eb830303c1014e003825500e6075c181805303c31d740248aee80a7095403981d700a6068c0d281e11a2630245978acd155a13d41c041e1954e08b402c8ac513e204640428ac503c20942029c05300f6160a0ebc07304aa075c27e80530b0701d45668583155913f60eb807304aa13f42ebcaad00b22b341e1858393f2046458a86a289fb075c279830900e60954566822d03c213f402a82510a37046404242518bbe179466686c31b4a094227ec9ed165e0e0602c86b8845b01f428d8b2f0222144c55680590c61075e0398255000e075c1c0811106061d740238a65033e08b435e8cf91a1219b406e8215081230221c0c3c3159a04644fc41d784aa0c0c3ae8007008a011c27985d700e601f4532819f03ae178467c8d090cda08b41e18c090812085464641d786061d74022804709e6175c04281d7078608b66e48b2e83af01544fc407384aa001c03981d700920114023822d070213f41e1858309e613342ebc00903421af43618cf91a12179418880850112015c2eb8d8d141d175e35089d68b0706845418a1709ea2bfc28985330d8617940418d8d146113f60248381008e01141818a6509fa2a0c50b89f109ea015404285e10bca342436181db0a660a3428a851316062c1c2c18afe89fb01241c08047008a0c0c03e8a65033e179c6978393027a037410a86770bc2179468486c3081237243778a110a2a13f42eb4677810a01544f345e7834219dc2f3808500aa015c6c689e48d4305640ed45d7952e2a7c54d85838a7e160c2818d5a870329940cf8111024a046c56289ef07862b7c28986ef0d7a33e4684889910720372116c1d7001209541168111024a046c28d89ee845b001c0eb8045001201cc12a822d010a022402c8057142628ac56d818f156108b600381d7008e0114024800f00e609542f286c3045a0e0402c87508703179436185e119f20c0c5328aa704a2284c29f852509fa1bbc56085150a062b0c2c184ea845b2a0c3468a7a83af01cc12a8303000e29940d181a50eba08b41c983ad0702075c2eb80850bc2177c67c8ccd113234bc5418aa7039e1a8c01280750f51175e0d181a500a6016401281cf14f5075e12a83030eba01f40eb8202870329940cf81a50222049406b883919ee2262116c25506061d74003807d14ca067c0d280df045a080a039c2550606001c532819f034a0004013802f005a1a843ae812507020eb406f8215045a29ec2e7807317360f0c3d443819506141c199c22d03c50956003807d14ca26241998255004e00bc016802b07020eb452a4381833e069406f822d15062844282865d065a101c1c1425594ca067c0d2825507021cc408880d901ae19b410a822d0cee175c604473187021cc4584466d87260c3c405438184aa04941c085e113290e060928a65091e067c242847d0916069467c8d0907022954697839301be085411684090e622a1a1c0c12500fa2994247819f090a11f424581a50a0a0eb432e832d01be0e0c2028215045a10245438a9b00b6145c27880851b822f5a12aca6500120124023866d07020e4c064825519f20c3c575880b150619ee0928bb08cdb011c0048215018e09546848409148d095612a867b1ba6296212ac1a50342016c02c8055155627d412a810e8703011c0228049033e068406e811107021784042805b00ae363451a4381870233e43988a1909fa19b458e85b516190cce532819f034a2b2402d83330d4202142f085e519f2342436188391132037c55c8d7a91330e4c1d68acd1a5e2b1241cca65042a08b42048a7e8d43067c0d286a08667016c532819f034a04441998027005e03641d68ac486670444532819f034a0ccc06c80d707260eb45668215045a2b146978a7f0cee175e2eb84088667044428b819f008e29fc1998049158a2ae428b8bb88667037410a84091a6a0cca40ec0df045a3022405c3ad15dd01ce0cf81a515fe01cc54b47a9833e06944f8807313d11a86013802f005a2b1453f8073875a08b406f4007800e00a44db40078a6e00d402980070f5201cc40e880b0d4236d455a481d9622271c584802906da3212405c51706b614dc6a4430f89e60c3a3d4c00707991a861aa8b26800f00d403e807b000e080a128cab5157a37245534007806a01ec03a807900a6002429b86a10f52001c500836d13f1001e1a3807d14ca09441b6847f06de28e44e58aad1bda2c8c014809d0482101c0038a1d0bbe020a128c9d3147e2ad40768029013a001c2ef8251010628823d4c07500f201ec029880b13a628fc5008ab501da1ea2405c075091e12141e5801714ca14fc28380190a4a13ac03a807900f6014c40589ed13ca26c428c8029010a177c2f28ccd0d86364c2998a0d09e2160c505480b80f6202c2ef8ccd1b9a292a405cc77136d1a8601a807500f601e400b8a65154627bc56b89c1145a2b3428c802906da2f6463b8adf0bc2177c2f2853f0a4a33e466686c30dbe364c5628ae70d4220ac5714801955a09044fc4675809a19d2099c12f026600d23fdc06907991ea60148c77013a)))) (q (q (ReplayFast.packedGroup 6 0x6d2034c069141e026a283c04f03c6141c1d748d189ea38ba42ac8d110a907760ee89f895370b7454d458799ba161c248458987860df2143c589050d2c0e281859c95ff0b246f98af799aa34da350c49b05ae03443504af3895a366a577c2c3058a2382575c2c90b852b9e677801a95c716941f1843494ff16942d38df6942329fc50842b9847a0a5a0a6c3e5029a0ae424845298a5234ea56fc3d102590aae0ac82aa93eb185c32989f495b7081c16585cc8d4f156c35349f5850627d200dc2cf0b89002e005801b02cd2b5e06881b6844b18d42e6828904490a6614182dd13da387c14c4ad183be08ca566c54304652b261718d72953f0b3454b8cf5153d2b1623a8de687cf0f9c2c54ac385063882560c59502b2371a036c46300d926c616389b0955b33646f0814f15592af654b8ced1be52ae651e87de956b0b744a54ab182e6064a556c58d149518e631c860a9557104c1f083df050d19b616e866c954f16646b24aa394c2121c6934a9b9536339254fc15b1c052a6e70f82ec952f0b340ad8cd89527056c6fe4a8f8cc627b244cc2e511312a2e3048cd89507166c2754a3f85aa28fc1c04a7f8026002406d4a7b8ad636fa534c4ad067204346c246e589561b92514c10d145123460ba817111a1299622b83dd14c30c5467e4a1f871e2eb250cc3dd08ae126418a840e8227286450f811302362e5252cc3e50921295616282f291b7185c31cc603032518ce46d8a551211089e16982270c6e1ba42e24471844e18cc31c84710cbf197c1d14a5584ce09944754a4b88b2331a523c499075d29062578dbe947f18445f44a3d99c20bc251acd6d0012359a518c2c7145b055c66c41638022008c0b14a2b8182029a514c56b04b515066fb854109d528360548a0c944f305c5cf824b185d288608481c0943f2d645c28121177528665ac8b55022e2dba50bc339142712ac1e24a11807a026a23ec4ab08f9283e005810e941b0bd41c04a0b80d60612503c6910c0128061a38534832f11340cb49fd84e6082c4f2c2e913c927e6068822e93eb05c414d49f18736170a4f7c49d1bc51b96372843693db0b7417849e98932375236ac6d50b2d279e16485c093cb15ac68149bf8c720f444df49e384fa08ca4efc55b0465276e109854088fb11f421b49b193620cca4ebc2c70665262e24c898a93a70ce41e449d18b8e273e13b8de4938f12bc2b589c69397198c17949c7821a36fa4e1cced070127062de820f058126fe185865f0749123e247812a937726c466c4109821235d24dbc0a91a3926d617381be820f0b544da8cd88207041c08149b599da37824d9c1ef0c6e18324d8cce105e526ae24c898e934f33141794947998a06fa43cc1750325215643c817910a9040e0818024918321a44a38173118115061c785408bb7126418a883d081d123e2ed866888fb121c1e241e788fa123c0f383b488a333a422882c091b7099c13488da93370b7c4cd42a184d20a824cdc2dd12091b2e180830306f902ae18280aa8ac71ccc692453b8a761aec3658562933333141764995803606122c3c58709d5263e18a83ae931702a46f1498984ce3462351c49b0d4520e62a68838930f0b7467149838cd60bc2493c6e30b851a9e16b80d504690a861648d230d4e1bb4150866b05e522660bc84a5037920f624383ae8b1f163c35b48398166089a40fc5670ad213aa40ec27d0af9206e0228d5084ab0dbc12a40ed86a603b2405c5191b4d02960cf80a4900b0b24712480380762e62400c51717ad12ce1af84b28ff70d346ee47f78016334a3f3c4f1134d04ce27f8132812f0b3c04b40838056020a3efc2cd1b211ea60248da8833b017c6d7409f833a027a3c7c2d11c511dc624a8de28ebb01e456d40f984ea03e23a8c2d31c011d1e16b8d708e6301e463a469f833e1a7a0e4c4af03910aee28382ba845b142411646c780f61b1a027c04f1aed1be66e78e288d4706cc0da80a119fd1a860af81b68cfb055c33bc2d519b119b6162826905d918c635e89a683930ba408681c88bcf05c466045d7894212e22c1c9d1139e124229bc2b3054e09ec11844fd894a05cc0de44e1888a12f2245c4af01fe3322242c04d080237b223fc49d03690e0616a81aa86f30b54199c0b103550aee0238332856b140c715429580b2369212ac4f319e636c2128ccf90cf908b6026829483d712641c58bac83c301ac68a4133851a076a076c067181502b627a8d7a80e71b740ed406d862a0e1201acddf03d5001e003898b00da00d40348132806b29940f0806d00e602341a380350cba296c52a835f06ba2cda039c06d04a2123c0d18485034a023404c80ad14a2279c15a81d11c3a1dc41208a4a80db2994128806d00e600d2036c09103c20aec24282b50916095401a853700de01b4034806b04ae10dc1bc80ed15ae2b245168ad1045a108c41e40ed83c2095401a8537056a01b415d806904ae0de40378485091601ac21b81a101da08b44028a2b04822792116c22d06a60da4586437980de1214245806b086e068440d881f10061be43f2425584a201cc53241e183c209540378379060609440d281a3004a00d4532865d09c20d142178a6114aa296c0d0835f0e8e1e3c38e8171144d0956003898b0ff6095424784850ad60f1212ac1a1091e12140d283c70266043a128c009007a00d2116c8011599) (ReplayFast.packedGroup 6 0x3fc1e3445f8d9610f422f87238d561174521445f8d960c0430486e307021ce4054854307661edc33e872287331ecc365830107321e1422f87b913ee1aac30486e307021ce4054854307661ede23187b693ef10f452184570f95117e365845f14da1eda3dcc7c30f7212644fb47858f661b2c21e8abd14361aac576845d0f0a290e52184b895db11943654a6d892a27da521c4a10fa9288e16a86090dc627c41c0439987320e5c1f74a1b8c121b8c33b83f31bc127de18283011c320ec42a189c381520fbe4e1873887db0fb41f78106860f0c1418083070932103c52383b10b1a150c0548a3e8c3f13ec30f42398a2a08e20cec19d09a2153a269c05502360db4042442580b600b4269404187320102211c9f718b6313c1a98c46884310845ef842518951086211842117c1282627d8d3493ef27dc6288357188927de1b483511891130e24984c2862300ec18846c585aa338c39c45298a32049429446b1891a120c6a2430d861a33e435e8da68cbf016401a458f84860a5229ecd9f19e234a2030c0611ba514be6a389a106b62c2a291c6c51b99105e20b808882ef07cc0bb45218b7a16ec1818b488a1704941eb4177949a05dc0ff898c870f26841b489a282ef298c0bb838706b601646ce438782ee333435d862b19f2298c29083870612148c5928b0f06da347a1c3c3870b76142c2ce83eb0a5e13cc1b38db68a5f2bd4291c36f0d6114860bb8ccd0d7618bc2f28a630a3207f42da85210a62016427784f11a822b9458f8b4d06da33f41ba865d13c114862da8177199a1aec53183878a3235720bbc05914c607f40bb836d06b608f65678dcd17d62cc458583c313f505de5318177070e08f43584387805e148a0bbca630a4214bc11e817714d908f602c81fd14c6148452986bb17d6373458089f307863014576417794c6148429786bd19f22c1428c81cd05f236dc2c781fd14c61484529852f0d8617940178177024a1af467c8059061e33f414a823d17d615141c3865f0a7914be5828c8e8a4713cc2dd850b0b3a0fac1888cf1191d14860fe8a5300b2298c5f585231662049429045298a6637040bb452180b22fac6e68a090a1a0c0428c8dd70b7a123415f848308f6073c2978b510a522c6c20b8cfd0112277415d8b4b10161aec699852102ea290c03889f68a5f01645f58dcd141234ec2cf8d930a5e290c03a89f713ba105c67e49f780b20aec0508b4b1a26202c0a186c31446179401580848a47298c2668a6300b235bc69d85230a4a37344fb8b211616364c0928a37082e01c402c8cfd010a272401580a11aa6286a114c5251625011e0238229167f04c46b4402980520484042482b8a3220aa587cb0f15ea2cfc2928d3a98fb0d9c63e4d5f9a66374a6accd5915ea0d7c5924d5d960a14c26acc36314ad355e2d384349aa335441a9835f15d93546585834d15e135062788b329a7716f42dd81cf06021434275430d89ee0fb41cb830c960b13cc2788b049a6b086c3f84d2f80be090401a4d2d8a4e080a01ac5190069283e17082c305060bb450786609a3b125436b4d1185c2128c6904d0d82ae19dc34d8cf49a070e2c688461f8436187a67ec0291b8933de01680848a4314846ae4cf5887e175a679c48708f2103a677c499081d33b60b882e5166d339624b81b699c31f7c6d984fc93b70fc425e46899be6165434447f7859a33622b6c19f0fed04ce01b813287cf0a141f343358ada276a033c0670669133e28984ce8df30b4437c4c91858e3242669c0ff02791d863bb87610e99331e16f82dd120d2ece18181d117652dce5b9835f170132be16881aa994f0f3c4a949278592249a648ca3d0355323625184a111a532162a688429907039c3b04c7f8946202263bc2e109f92f5e36383c8936b039c4da4b83890612341e54437895610da5abc07906892d2629684ea964f128c303860919861aac0df811d0975044e0898b4916ae047c5c147ed964e326a2a0cbd70fd9083e275820f0a812c9e5938bbe98eb135c1a24c71890e11e42094c1d84ca23b260dc26704d22372605c9530892256a603c391078d2f960e78be497db120c24683c497d302040ca483b86ce329a3f6c83b0fd92f9e16381aa97cb074c1184bd998e60eca5ebc44f08921fba4b0c44b12c12eee42183cf10811fee02d87fa90671fac225883297731e3c30886ed1a452ed61ea83d312c52ece2968e269747225c4ab80b1106d2e7e454844b10a52e6e40b882304c620da5ccc49d075d2e561648afa8997132c21a4b938652003c27546fb97261bec13186f4972709a4133874e8193032401245eb89ba17aa4a6c3d312992e166148c4f1836316c5d184b318752dbe04c813c96b332bc65b835b16f92d5662d8517188d2d4e28283249693046408a8b52967b184c0de4b378946383c0de443188620ef2597c24504823072593c119023a2df2591c2c905e12c7616485fd13cd11fe066847e96331b8c6914b1589460b8425d8613037d1d8617387609623128c1708e10932b1a5c25e483b889620ea1b8c44f01020f541b8448f891e0a72009c01313292c3624d8746941f0b9c0cd8a0e950716645414b098716033c68e4b078f1e338452a4acd85aa182437183810b8602a45664a0f9986193c32a81bb048e0a5a460c28315b5215642a88c093eb0b944fa461f810e187c3f849f98936)) (q (ReplayFast.packedGroup 6 0x157c2818b330a7a08c227cc17718122bc401d8261057a0abc10a822f0812188468486450d7a37246a88367134200f403781fb01362abc088824304d90ebe2d78b34846316dc59241d7845229e452b82310ade075a188c06f0d61075e53583af0a260d7c2de80410ec21acc1c986bd1a12075c10a855f0a060c443698b82862300ec246848308f612244f0853d056b16dc2c1423194f208a452b835f09e609840bb85bd057a1234157847b04620ec4117855f0a0615bc15a85131b921fd435e89bd090a278215ac177153201044ee4231802229e41148a5706be13cc0bb85bb04620c444c884f9135a0ad44d7848517c513e60bb8991007616f42898dc90ec21af41c98d0903ae08542af8503135e14f41e5c5b713450c461148a5706220ebe0bb8a48862329e41188125005e0d7c27985bd0ade29ac2898dc90ec21af4361839319f234242f2831103ae076c0448085042a056402b855f0a0600440e8848d09060f2c0508485144a29140228cca846309840bb8202845329e40bb8229046216cc287423195f20c340088af902ee2a1457e821b09f62bc423d848d075e0af413082af046216f42dd88ef0eb60e6c2bc84eb1a5a27146ad8d8f155234bc4f9430d8b6e3562114c47b091a0ebc1308a7902ee1b2c27c874d0a1e1444114830d1812008c01d8e2e861b08a40bb835f0e1e2a74186872d8b6e2a32114c01102ee0af413082af046216f42dd8a911652086c1cb88ef0ebe0d242bc822909d51446008847b091a0ebc0bb82bd04c20abc11885bd0b761444275872d15222ca410d83970ebd1cb60e885150a321cb455783970f4d1d362d98a788e5b0d7c6ac85b116691c3e27c803b04362e5a365cb2d168a0d7c2d98011168a05dc2de85bb0a1e2d3436585110a3213ac0e88aba8d9705dc54a803b0a7a16dc59d4629843a26f2242c03b19f23424188859503b5117e6d186a487e704540f7407389ea01ca1f6c03f00d6026a1e2c6bd191d051e0a38cdf07330a9c0d9430385c20b1c0d58609164e272a180c3b5090a186a0f7c2190c51032600880bf019102ee00880c50175069e47c844b10b5035661f83f318c900661348a548023004400c87590fb9004600880190fb90046008843d07320c0c18080d506fa0fb206ac3990d961eca008c7a503de1c3c0d380d500221ad4335829c81ab09a43b580d50f2e1efc182c7cd07a6276a008c01106060c1425c849f07890c1e16182f084b712b425f41ef860e1ee20c0c0e3165e289a0b1c0cb045d02ae080825a804705dc604821b159d007e15e8b1a803302ac008c1ef0fba058c24b819f0eee337400c86d703de1f740b18497055e06d43c28177057a004400f85730ade08c422f80da803307bc3ee8163092e067c3bb8cdd1afe0c0c011801906021cb43a6846508b61ecc0c087d502e628ec5198349146d1f2e2e584c68eef07bc25387dc8e830f6c0ac868882c707bc3ee8163092a117c2b786d682c71ddc0f787dd1afe0c0423081630f7e1d043e587b314ba1cb23bbc1ef1b021f72365c45d0d9513064cc8c7683df1d643d28b0103de1efc5218573161e130438782670eed2c3e58787b3184e0f4c260870e961f0c0c18083cf193a32541a68c9896030c1c3d94a4383de1efc62c83d3079e1c3c3dcc4c10f651dde2b587768ddf0edc3ef41ef8eb207bc1c98303060a0c040d38b990ade32ac6598cbb161e13cc28b86ef176e1aec0008d5e8ec313cc01d8bb683df0c1418081ef17321d640d344bf81fa12fa0f7c75903de2c0418183010e82290c38783d50f660df42b5843d0f721d820f7c1ef0eb317243d241ef8a86156c0f787590b8507be18083050a86156c5808741093a0ec405486e90c6e1dac3d281ef138e1dda3acc2c905a61d6258fc0a902752c0658087a494bb055c52e4b1b82ee08c2587c303060232ac659834d1975069e0d387408f5b31dc6628afa8e3f0b7c250844517410fb63d6871e860f0c1c181830118720fb462247ad888a1eb2585c2c71a212c161648d10960317240d34af58d0e1aba309c4450c2631da4f3c5c913cd0fc61f882f08c27184c25b4aed819604ea536c0cb04fe08ca1fcca971b760fe252ec30b178d035618283010ab603524c1cdc70dda0a7c4c14a5b8b2a2f42521c3050602127406683b09437127470349f7986e2d8c1ad8c3c869f0d3c5b445fd859e17f46f947cd859227b21dbc69b0979035624e80d5076d1f0e35586e31be51ee63a680e70eed1316254849709891ede28b85308db3144c36c472782e62f0225fc2e91991117e24a8e188157129c05543b3894e12421ccc3030845069e0d38301073230e20d3c1a707320ecc1f6c34d18a10ece1818c450733069c183c30306020c1c61b835318790c1e1a4835f1891069e1d9830707da0e640d3845f02c62f2222fc7c302ae1c9a1f6c39907da296c52e84bf18b10fb636587b287671ecc36584630f650c1e22f83990f6e1efc1d984bd087a0fb418387ca87671edc3df83010d56182437183810e7202a42a183b28f6f117c3db86ab0c121b8c1c0839d0e711ede1cc87b3097a10f436544c186060c04595445f87320c0461c43998f660b54365839908be10f422e846508c61f3439387c307b61eda25fc4c1097e33723c2c303060a12bc3c247b7945a055c391c60b0d260fda22fc6cb087a117c51187228f0b) (q (ReplayFast.packedGroup 6 0x1dfc2ca87b480e301c403c867889f712ac19c8d8489f318e433b41bd8e6606f2275c2df04c62c1a241c2e104ce269c4da447b888611461ea84bc884b05cc2228b36882f03fc6f543ff8b9215341e243f996321aaa1ebc3e502f610e21e5c4450bad0896112801a878b0b246f482f2876b0ce421b43af8c121b8c556439b8826264c207439785c20e1e46d81bc865f1824371867719b61702188c15b07f10c36017836100b219c2177c0a1008a004215eccc9054e06d215ac53f0abd00e601b853300721af40ac86da8537015428d42958a7e149408f42938b0a0ffc2ce411b98ae2e9c08d8b6a8523172c2bd426b89462cf425b40118022332a12ac0111725083e008820e849700445414249802229fa11ec011103d08c60088a208213004408441038022040a115c01108a108a600886a283db00446fb41e98022386a0ebc0111c4d06760088cfe82ef00446f841518022358a08fc01109d500960088024817308ac59f40b780b233ac002408b808601bc1bb83451a7a07ac194405b82363522028c125082d008e44f892d157a259a002c05919ed000653c8a63000216cc02d4001816e29e4002802314c602e4526805902ee000464786bd0d761b0c6848ccd0bca0a5417185af1542260401681db0812021c1418adb0ca20a6c0c685b7168100065318005004629341e2808b0002298c0028a4d0a32073402886b68117008c3d8400194f20004002808b0046298c05b80b9149a0a4414985190afe14d435d85b3199a25fc5a78953052a09241648d3905dd01460008005004602e4526829300a205dc101895305920bbc33186e3023e09f4478411f8a8e170a05cc0b714c6008c53c8001000a022c0bb80b915322afc27a805903d902e605b8a63004629e40bb815100b2047c05c85af154105460028a4c823f144c0bb80591bae333435d87e7017216cc54e40b989ea07b205bc98d00a3000402840358496017c01a40518402294a011ca790002008c56c85b716522ce41b582011349008e53c8001004616dc10080508047008c567408b8ae62b64567808b00470da4011408b8ae62b3c56c8177150213d455285190ac2120c15b85b30b5e14d45728ae90d7a1aec6848ccd0266364c50a8a2f0286022c035806702fe2b2c1e18cc881171b0c2f286bb199a1af46848ad902ee2a0427a8aa512fa265c016829509a6102466781da80b705dc27a84f1153901461c3836d06de2c92002c00114f200142b98a52800b29e400081f717da2b8456c8513159e00140e8852103f6265c0288ac70a0a15e2028c177150213d401d8bb7072e2b742818ae504aa008e2db8ad2800b07dc56c8acf06da07ec4cb400194f2075c00080430046150c32e8d4f072615bc02d81fb091a120c23d8489000a27544e68369056900160bb808b000a30240288a90800b00cc10c80b916522adc09182430b9e09b400280b70c8502e65268c890c4219142f6861d199a144c10c803304862fac0f4826b000a0b7436280b8811705dc5a38a99157e13d464485190db9016e0eb80230cba29e42b78177149229ac5318c791371008e00081fb14f2075c000802302a20984114805b023e022c27a88f1043628146978aba80b705440ce81d70002010c1308229091a120c1e3805b057a23c20cec3110001054653c80010b6e108c011826103f60544013808b96522d1427d821b156e280c120805f023a09b432186411a1217bc04587f082a307ec0a88aaf06d216dc5594151804613d408f815113f60da42db89fe82a31464291411f84c2009a02dc12f0135008e0bb8c091522008c028c3690e59008e244848d02ee120c23d8a9100462a1c54a84ef04c207ec53e8d2f13d6009e1e18578804705dc6048353152a13bc40086bb03f6301453e400183ae29e40bb80510046047c0008c0915222a544c88a89024a016c0a880270a7100060ce852f099a1af435d8d091a661024000802d1ba626720cecb29168a2694589812509f60d54212411f8ade2fb2011c177004619742b7811f1812264454489bd0bea2a6208fc21913aa27344c2867b1391008e130817700460674092811f152a2d145d88b16823f067409282bd009205dc10d8a911512016c29c405183ae29e40bb823100a2067408f8a9104362d120cec1771322086c4d4411f94f2075c118805114ce0984011812506da008c26686bf0d1e15341eb402380462cb2028c17700a2047c60489a109ea00b42048d090d7a14c428a83ae823f0144118826104522634130836d024a203c6aa857880a30144118817715222ca45a289a509f6049401687f10c3a188466686c90c8a09b411d823d072636f45a383c30a4a280c0ce811e847b0044024826104520abc194832709ba135c11e8a0300ea028435180de847b08ec120811f956e01ec683405184620984114848d08f60ed415e811f16522d144d289d50736049440880510af1047e11882bd04c208a408f823d061a261211ec26106da049411e430d857a0984091823d06da0da41e542bd82ee0af43148a94857b086c10c89d8847b15e4028880e823f0cbc1308177181226844e6811f191207bc30e823b199a08f467d8aae847b016411e423184c208a40bb85bd0b7614142af8bb3040508a60bb82bd055e08bc32e801e83af298c1148a7902ee16f40eb8c0915e200ec2b78b310a2613e418687610726) (ReplayFast.packedGroup 6 0x1974136821b18cd010662b84b3174e14d4625859309662e9c1dc8b6b0a3a165c02081d9171d165e1af8c608b270f0c6354501823a315a259cc57096631821dccc6107723104280802d06ce14a462b43b980b214d46258c610a320ee45f58dcd18d60f0c5d343b9805a18ac6668d090772322450483470b072e3c32e8c668a8f04946da453598c21bdc630835318ad0ee627a86bb0a6507663698c60831f01bc1bb809a8113144c0e8812506da076460885331896015c3618be10bca0bbc0448bd3031e0ee42178c5c8a5f063c0c68bd305de2f821efc3df1a0514861398ce6801b0034004818487830f043ef451b81c605b43724511858e2e820c5c2c70cc2198c66186091982062c66c429985860a62274c2c30f59139e02c8cfc839709fc0e543d7895a0f5a030c35300c1007e157801e841f08f410744e385862a6a26ec2c315850f361698838862707ac1e681a503460d0c0648025064234c212cc3dd08ae0ed212ac4ab14f5006617080188457082c35341d587e212e20e5c0cf13bd0366153848a803b07540e5800f039e0074130822b17ca08cc16b80a90f0e096439b8381157a18443cc86ed1bc2163412a80d9093217d212ac261039e08cc0548be505ae1cdc1c086110dda033c3c38de10b1a2af43cc855f0f3a1cdc27384e309ba0744007802109d2073c189845902c2080c20a809904a9096605482610e7a096416f8c9084b31cf40e78258845707543d085430455096628d876c845713541648e2283ab1e840e581d504c2148415382db17ca150c36241d589c613740e881d309d20754130873d033e0b5c5f2851104b208ac2b78a788a23098439e82d717ca150c174852f05921442297c74509fe1f3228dc2c70afd144657d84ff924e198a0b1c2d702c5072e13081690ead00ce01981cb0fe106060c08a27174a090c5ce4117858e0b842518b0b05e6045c4a344f9858e26ea199c2cd0665135616f877286271e6c3bd878b0e3605d418944858b921e82211c5930b2213521e0c6090d560f2a189c155088a13e2186c4430bad0a3616489870b8108e62a18aea8443150c5f2416983a2003c00b8021039e007406a823901ae058414685b30b5e0884101809b068e0c345e88bcd17862f4c5c384ff02d20f02186c51b04d21bc437e81550de50a36010800f02c2073c60a8c3517aa14bc5c8423981aa07440078021039e00740888161047230546108c3517aa146c29a80370432086c1f58b9118d2037c1d6839318b2310c280830d06262db4337812f199a318c6e68ba884730354010800f02c213740e881cf0b6616dc1018099047214d41958583179a2f1c1b18bca8473139c27184dd002e13a420a82550932292c1a28422844330c406a8021001e05845e2853507d6146c52881cf1806293c529863909fe0a3409987350c461b3c2cb85470b020b64616822119d2085c1c082db0c1d03560e8800f002e00840e786390abe08e406a849b0a2217ac61a8c171862300c2d784ff1866080c615809b068e1f9c35e86bb090a33346118d931c5a2f740338c248bd71bec2f586f50e121bfc16e88050a8615342fa87028bd7074c13487150eaa1d944f686611986179c4f287428a2314442e7c55f0fb1144631c85eb0e2a173c57586ed0cd60bc417082df0a221c4a2e7c1cf0a9a173c06687208bd707440e78203013217ac40287670a8613740e8800f039e15342e780cd025e0ca43d3857d089e16dc5c245cf843a173a2f5c2dd05be15e430e876c8b9f2e2c10d8b8c8a8f150c57586ed0cd61f343bc40d58472157c2a385b701a9144630e871681ab008400781670cda194450d85eb01aa003c0108167039e14442e785ef0a9a1c5414f87628cdb18e433687190ea61e0c3c08269089630a2336c66d0b2a0a7c61882690e2919b60e787910ec61f0416e866d050609a44028661149e300c10b8654853f14f414f8ac08ca31bf438386ff0c630b7429e45478042003c0b381cf186a36243a9826901aa1bf2128c283158108e626e84e90b3a0fac00781cf003a16cc2d685b50ce2151c11c80db0ca108e61a3800f0042073c18a86a30472329464b8c811946140412886308d47379437d467183a2073c10184dd001e026433880cd025e0ca46108c63186a310c62c84b3175119c626e84e90b3a0fac0e786519a96103460a8b9118c630d462f8c430432200a321c4a31a4919061638a3d146118760e881d305d2187231cc2c3058a1d4a11ccbdb1942328c6528239192d17d60e8800f002e073c101809b131e118c18a8cf28bdb112c25c45358a6a17d439245358a6a17b43c04629894626d230ec0fd04ad151e0e8800f002e073c2a345f58e32056c38845ef8e4205643da45cf981e0a346324511979e2f442ca85110a9a1d8a2afcdf50b9d03563a984e709ba003c01084e90b3a059c3c08a1b0efe0cb42af854d01aa2f3a2e7c4dd001e008427481611a56167439487870b9e05642f6c1550e75173e5e885950f8d13162e584c48b07003c010816709ba13a42ce871d0efa1eac0ac8a5a8aff2b34547457985c21d222a3c09b040514fe1418a9e8a7b37cc29cccd5060d14d60ab81590e690e5e2528173072d065e04081968a5f086428d4523859a2ae2290c1d103a609846e1442388461eba28dc7530e2a05543974221843a303c10c8c2c843b088410e8c028a23))))) (q (q (q (ReplayFast.packedGroup 6 0x11646cd83dd086a0d0c0108341049600a40a48d64804300840bf402987ba12ac22c843506820d0c6cd8277038e092c08f8d05082a14142b2400598c20014620802906be315a014cc61099a00cc6258005188200a45b5802f18c213cc35e86c319f217941878393006e2e3c62b80ef09a6319c5d383c318d6144c0158c330a52022460f402b800a310463084f30056011c05c8c7d1826011401c8bd2806f31840028c410d7a33e436f8c5680670014620802916d61fec630402b80b202b2014c02903f6307a014c03318c200ac35e8028805731840028c41007634242048cf9061e00ac2a68c66805701046198c610a32001462084f30ae231ac62b80e9006a2e3c3698ba6805300143468c40800b31840288c13000a2dac0158c5706f631741a380371896145c01480550d7634cc205806117c22e9c0438c1f03a207e41778c33055a2e3a02ac051182613d40158347006e35ec625405180520144636840d045a05bc17b816480a300ac1a380371896145c0028b6b06f631740288be108be102a028c00516d601440fa8c1e80a300145b5802b0052050c0288c6d09e201ac1a3803700ce312a028c40d0c4d00de0028b6b06ee00ac630400598c2001460f8c570106001460f8037189607dc33d8c32800b00ac0288393000a178c347834718ae015460981fd0a1630ca02ac0050bca1b0c28c802b068e1aca028c0050bca1b0c0158347005208b44158c6c800b00ac1a3807d00a2304c0028c57010e046a028c02b068e00a428681fd1866139c5c78051062a206a028c1cf00520aec63384ef00560d1c0fe8c331a5e2e9c643840718ba14bc076403780f604640158c57006e0dd462e852d068e098402881d1005201340c68be10286191c01281f11a0e040c12e40378056315c1ba8c5d0a5a0d1c01481f7186601440c68be10c8e0efc0f88d4d199100ae0148c0118da13c40158c13039e31cc1f5840703fa07fc0f98c5d18662dac60f836f00b2323c35c86bb0d821b0c6358ccd0d3a17946e684e7174e2e3c1e182ef0a5e1084229402b8052300463684f1009a00dc0158c1f03ee07ec6198b6b005a015420385d31bda0e4c6338a090436188468486c90d7a153c268853280ab07ec5b5802d03ee30cc01b802914e229cc62e805517c2015c0c6863d0c3e160a02ac1d1009a050c3238077030a009425680550722100202ac04d0ba615b4070402b808230cc100802b006f015460f80411866080401b405583f600de0458b6a80572dac02c8519005a00a46008c6d09e2315c043811b182100a60158c3318c202dc0158c33015a2f4c0908c13014201545b58059006e01245c7805b005231b202dc5b5010900a609986250bca00a462b40378242304c63080a100aa2dac27a8bd3006e31b46878132806f31845e98037010a1424202832b06ea315c625808700b62e9a050c02b186602840458c60824300ac0fe8c32810b00ac619808518c200ac61980b718ba01545b5836f17a613d40908dd1183d0486015811983ee30ca05bc519015b07dc60f408583fa304a02ac12f005700ac02a803383fe304a015c055182600cc5d38c6117a629c45398b6b005602b405b8c4b010a0d1c1b78c7318ba100c1fe83bc810b2dac60f805918c2315c09280850bbe33342c78592816f2dac0568c1f18c22f4c015835b0a8e315a056c055010707cc609405580662e9c6308bd3006e010427a8c1f00aa2dac0568c670a0a020c35e8d09191210245c78215075a0ad462b808918d5020e5b58c61016e020c62540b796d6318404583c3031d02b65b58041183e318401b8a091a121af404586b30a263534635408b86da315a041c35b0159015663080551a121af4041808b0262312a045cc6718c20f0c09040838082307c27a8a7114e6141462b8801189614b40454055991210245048b8f042a319c1d68d8e8067318405b8c1309ea00cc02a8b6b06ee312c62b80611b46200202ac033068e02dc6098c6117a600dc02a8119053618f404185e10bca2e3c6338d090d8614141d68409042a0ad40c7cc7b18d500ce05b8c130082307c0198c6703f62dac08c8082826313d43db408398c202dc6098bd3006e282431285e50082307c14d808317620dbc5f08c4b0e623172019c0b71826010460f8c6117a600dc098824518d6149c11d84f50a0a19745c78115013a0864019839306520024683413187e62e3c32e8c671412086c31086450a0209b2090c6d918d502de6308bd3024200ac5b581f5016d04860908b6b03ea04845b58c61016f307c1208dcd0c5a18bc66686cd0cfe1aec05b8c610a1a29c4539808b0a4a133c635412198c207cc60f8dcd0c5e17942698c5681db014462b40b79896018462b405b86aa016a043c0411866021c050c20116d5021e05b8b8f008230cc09880a10f52319c024851909ea038c5378a7114e60164016836d1016197c35e86bb0d86342466685e50812076c6eb8087042a087c10b828305c635a415285cd0bd20e9c1d586530cc603b466882ed189606340ba8c5d06ea10b44a740b781c60104537818f16d601641b681210e0a02da0c7c041025f080461940418a6a312c1dc8b6b18c207645d383c318d6090c0208111025e07bc5c74041808231041dc8b6b0a6a312c021818e83b30ee45b58535189601046208c6118ae0ddc1208dcd07e604743168b8f0c8a) (ReplayFast.packedGroup 6 0x45c08ac11502462c520e9c91b090625720d6c5c912b905ae30a86170b9a194c15c414393ea3492077c2631a3101760ae8a60805f1e8c02e81c70eea0b7c077802f0e56148c3c441338c0e1aa4370838113e212ea02ec05d0e95037622b80d480bb04cc25180ef005e066417f82fd05aa0174239865901ba050c0a786110dd61aac21e81ab1bc2170c25d80a913e216340b585430f7a27a43e440ef8f46172409940ed8b4e169400e405d805e066417f82fd00b903a616f80ee81130ce41c58a12805f00bc07687da80ab06b40af818f0112015403a80e883a314e457541cf87ba13ec1c58a610112349a076c0ed0e7d06a61a1819d8186034c00b40ed81da0674395844b0f91067621e872b089e11140ce874b0336128c06e86151a4a1e520cec7b101461f4a08ec5c90592260c4f340a589460b242e482e109760bcc08e81be814712b41ee849b033e029452581b3082206c42cd82a7055e0c6c14981c5014600e2052c4ad07ba05740af818f014a00e400b833f01d1063e25683dd0936067c0e18cc9057a00e415b8dca82ff2b8c1be8169862e019a008c105002105260f5838b0b7600044d5803508ae0c5419e414385fe0bf40cd84a308a903b60a1873f0fa605a43de802f0fb603b438683d305f20bf40a480a907421a1435587a302ef172425e414981da1c3401787db0292053c0d782d70f461da42e482a0829300bc3ed80ed0e1a0f4c17c82fd02920e7c34386e90f4617245754149805e1f6c17c82ff0a8615343b482d70142148424d87750f920fdc34c866b0f4617244c440ed8f4600bc3ed85c902921d2c0bb80ed0f9105de12d8775059200bc3ed85c9161a1da40b7cd2304c62bda0b4c1430fa61cfc0b4845907ba127401787db033e1e8c2e481490e9612b43ca82dd051a20142c685431432103c5d580011b7105a63e481690b2a1e220b4c7c9005e1f6c17c82ff07ea1a4c37389e70f45052625185c90291050e0a1872a82930bfc17e819b08a9050e09984a1028605d43c685c9059205220a3c1471a05052617f82fd03aa0a8c22a414382660bec17f84a10852176435681430f45051e1f0805a8287172425c4133805e1f6a098c02d1a9503c607b80f081db03b43c4402f805e1e8a097c45b1afd017602e8676806f00dc5f440f181e200b450d41278b8e3472092c461098504862e58d1c8233174c6458ce481db0be417f8df30b2a350a017cd7f087a116c3e9802f0e9603b4395402f823200bc39f411988c2046208fc327064a002463a40ed894a03b40d48c7682331f2421e81190e55046e1638dcf0fbd046617c82ff02ae1c8c51840d5862a03542c685db19e6150c4e18d2682270ce421b847d0dca0f8c1f2858900ce0c7402d41098b1a170c2a185da820f12a424b84c68207026403640ef84ce26c2076c2ff05f605cc21440e9895a3682070c69b0665003e01484ab0936067c22c83dd086a237c1a18001175a0e3c1c8800e81bb0bf417f865681ab12640838de1029e1bac50686728193112c6f986890dd611a434b85ec81770b5c06585208173128c46740338b9200ca008c4af0716127402d80b9056e0abc0e28011036502e60cf8147092102de33e844b076d02d61338d20815b005c0b08167018227e2050c2d70369026e04d80a11096056c43740a182aa056444d409b911621840ab892880431b540ed400f801e0082045c00f0625022600782ee810f003c14a4085801e02ea041c00f01910046007801080f7003c1074077801e161a039c00f049501ae007824880cf003c11e4061801e08c202dc00f0211015e007810280ab003c114403b801e07b201cc00f03d100d600781d6805b003c0ce4025801e05da00ec00f023d005e012800f805a074c02a81cf001e058c2e784b1005a00e40b487a0801f1e8402a80570b9e00742588039005a074400781d3002e073c0b482d7045e080c5f280a91806305c61a8c2b14a60a7403e809b0a8615bc27a803b0cce0d1c61782db0bf600d40938060803b12c401c802d03a2007402d870104ca28a43b7405b896200e402d4061900a1c2202bc0550abe00e43d0802d0af203543ec880505ae088202ac73d00ae1e8402a82c7005a073c02d82f30cc62b34016816880b700b400e821502d1015e2af803880ab1e8416e8792805b0a040164051816a26cc3c74047819a127425780ff0579011606689ee80831724582403b833e0b5c6744039890a1f62019c4a3090500b63d0827d0072073c2e785c9182a0744610803304022db4631802d0a3201ca019c2770072073c2e785c9182a0744610803304021d3c3aa8b6d18c6079401688d0806700e40e785cf0b92305413b82c904c20a7433186e313ce2bac144854309aa00ca01cc55f0fb21e842ba857303a2073c01c8c5118a6315460c8c090a3213d429d853080731c2c16485750ae6171c13083d307aa1ebc3dd879307160b744d58a170f8e1f44250843f174100de3018665053900be24b802e806729d460a8d7d18d100be25487ca805717241e2402184960082014c3dd08b212ac1a08d56800f15ac13b80070b5e15ea010c49b033a292a003c277038e0f7422c84ab1b3610d446f8343004216f426c83350aa615441c782130a8637ec0038491093603742498543000e0b646c681490582026c0f182db0406094c0898837100a2122010c1c70956)) (q (ReplayFast.packedGroup 6 0x1c01988371192255c485801587a600520e9c6b50cd62e52074c1d3022e233407488b6806700cc40482e1045100ce003829b03a600cc6638522806700cc42b41d39112074c440429b8536223a152c09b03420a4400081eb01360a44003800f02fd0a6e49880e9120105fe0bf829b104a20bc3f588310ff2113c1e786ee8537331c114c7f30ffe148c414417f82fe08a4149c95310da249444b844f0ddd0a4622c8339020a0c6c1be417f998e0a4c5da8b230cc619a43048697097a113c43988670666214a044c4ab067205fc044412792de233c09388a88513256c4928abd112d05a614d8844813716dc04d4113919e22fc1188856813712ac007809b06722b8c1c1837d0086041413e811302d20222089cc87065a15642b28233146a0a22082c3390956044c01c8105180d026e00782910136003c0118449089e21da04dc1651796313c1ea809a85470f7422c88df076a0ce41a3802902fa317c0e38c4d1a0e30846b0867f0d8616b463186a518dd0a6e3ff8abd10510a664fb8299069a0d3a14ccc4906ce2d9214ac1a314b10a4e4a9891112c603a444f429182ca15040298bca851330341e3405380a61ff43f78155104d09be19b867f0d8614c2136c2350466012c0a8425d81a206ba125c2d70365078e0f18060801f0bdc007824b106e210c42082c9079e1fcc22784bd0d6a19ac4f6882c8497003c12588370fe60b2412e8c7f10120b840de81711059097622e80a284a71fcc22588448497003c064424988ee2eba064c7f3108a20a40ac87f3108a032441442478aba155400e4245871a00b2068c0c101a1090e6f98876847b113c225896684770f8c21c423182b20322117c4bd0bfe04b2116c3dd00e603b418f8cee81a3034401c422987aa25320eec479014d02d616b81dc814b1b8437586ed19861a5c33580a480d30b0c05a405787aa3162007c05705ee08a403480330946003c116859f09760f4c4988143128500ce1648033000e217a034c05704520bdc2518069045a17b425d83d312dd08b617084a304571aa435a8cc30cd63494183891e80d321cc433806910ed08a625182f710da255c1e984bb04431aa410cccc303e3349449e40a186160dc2034c3d30441015e0f8805705ee0b5c42b88cd07a6086446783dd0936116405081b3117e02a40a7811d0b1a103c1848069000e22da034c2c907a6099c16f89891a42198c23580688433112c25e86ab0dc637cc45f41f180ae23220c6c45d189d015e114821905ee015c49b893110ce247c225830480af086417b82d702ee082c02b80d1035e012c11541778586106c663822d060e198433486970a7a24644b787c5128a0744146826707a60a0c2a485450b2212ec0bb846d089e19544b3818d067207c46288517188908b642f887704ce2bfa115c26f045d08a610c886d0447256c49e82511249015e25682e9199207140bd805684431f0c25d421f867e0dfa10cc2d70936116405080550365078e02d817d007205440f142178b9220da00ac4a30bba18a2004c0150012059a10ac87b089625da109c3fb140e065a107c0150689075e224830b096e2bd41d2412781620c0a090c1c711a501761f0805c82330fe425d40698d0a0e82015c87b00420464093802112ba00ac0eb806911f6211c134812114aa198c37182390ad6172c2bb411983ae2574423802112e223ec134854d0166211c6958d8112ee04644b441ff85ba25220fec1df0a1d075e010802b04e60762090c2e111a501a60e3802b80560484010402b92ba211c01080690056075c306863712e2246c0ab88fa805f00bc21141f9805e17520fbc02f0d6d07ce01785d083e300bc2d1402b8042257403488470b9607c46c089711a5600ac46c890d122a09a42a680b302330f44185868b025100ae13388fb11a625a42a680b307a200aa034c069108e25c448d89d70c12198c16482df04ce0bb2034c97103e6211c6958d8112ee246c46988ab12d20c2c07382d7023202041e8806883e7172c0f8c107115507be1fe8d0283db165400d41d98ad60a420abc265040e0f32094c08115bd048e18483fa80d32ef40348b708057039c09485f70bf2330c3428d8b136900864bd887b02ae048c423895d00420f4c01581d883d309cc11541d9908e0f542e481d903d2198c37185c915d6150c1c58969135625dc6f9893883d3262448d41d9908e0f4c4b840218b92211c0ec82a1004200ae4e38970804309a42e482a10592246c4b882df1312081c24e8b1d1a4200ac33086630cce19a423685430a9618d42fd86970caa378c25e85810152112c096822300fe0a2401041d983b227f447d41d991f6211c0ec82f70b920b24423891b12e20b7c4c48b1d1a4200ac330866908da13dc2a28697097a24e42c8802f12720b7c3e78949050619540c685a30a2a09f464e418d89c60a640c68247091d078e1c88a2a82af21ec42381570245076e16f852282af22ac0e382d5035a25740ec891b05be03a44c489bb005625c433181570a8618244bb898b17cd0766133891a83af38341bc88f2824725ec43d88470246234c0d6895d191a075c139856b03b20f4c2f9897083b312ec3548cc30bce25220ebc2c905c223ec13482a1078a01045d089710a860f54225838b12d226ac4bb410982121702091c847191a06b409188d283a70b24019412392ba0b240e941178606) (q (ReplayFast.packedGroup 6 0x1e40d38a6d173d07c6588851b166d077622e833907060264404411d88ba0ce41c183d3013204720c5c2df05c222da08ec00f0fc601943f240798592062c57d404b85be244a021c9570066329c19c8347083621b422e838302260df402184ed0096112c4ad404b988e2d541988c5a806700cc2e4890b00661724025886d119201e421e844f0896256c4a9811387ba12ac19c88df15c60df418c80ed00ce32f203cc2e704d605c449e4033809600cc42f88b7094612ec3548cc31a4a241a019c1f105be07740258033094608ac25d403385be233403288b5001e09fc123819f01960b5c08988bf07ba116424d830703a206dc3348543029e057434b82350466047413684bb0566163424f840f00f21434019424785be08de4408523117d08161638afa83e3012c70584bb0d52330c0ee81f111910776025886d10ae04a625181d30975028e18387cd1171019616f82d88097012c03280a3042d019602585c91216255c07f806511da21b449e820705c604a444b8925018a0a0c152895a825323b43c782f30c0d02de0bd817d0109019602580ff0b8e09fc0a1892510da24f44a9844f016e256c03280cb025102de1ee8459048e326c5df82411925012e149804b001e02dc41189130542237205bc04b001e0a4c05180b70cc61b8c5758c85102d02de07782b880970a4c05b8cc71226012c46e81058a9a2012025c293016e331c0258889052609fc07f8cc7163e3242025c0ff095a0b5c06581dd035e0aec24584170072012c33182b3046e1b8c11c40b781fe0a4c082828f040a02dc441816f114502de05b82a301de13ac334896f0d2e0a4425e844f12c50a8e47488f90f9a0a4433482a311e10a3e0828293051e0ab2082c29305be0bec1648105161a0a4417886690d2e12f4227892d0a46227a082c2f10cd21a5c25e843d020a08f217dc29305be03fc164827f10e621ac17d8b0d10a606641488867100a0bc42bf8c9105061984685839d0caa2ef411f8c9485f721ac43b863110cd0be622e81048547113c4ca42938526003c151429381fe21b414982f9018a088a17cc8ed112e2ee44ab429381fe09fc57682f905220a4a17cc86d112e02dc4ad42a3854620da156c2ad10e50bce0cc893d11da2494171820705a235ca177c2c513d90b6613183fe85770c1c3e688fe822b1f7c08a42ad90b613ac42942a5859e112c0ac859508dd0a3e07f82058916105c15382b302f605f4042864d035e00e401f8136831f00e40e2416f859205ba062c49b095a063c06282bc82530b3c14182e30b2a0564094828f040a081c32588ed0dce0b5c13f8d950b8904a62ca828302b211ba082c3390209028e051800f056a028c152890b12ae21b405981290bf218d40ab4129825a04a403e82ad12a50a9600788ec814717240078c1b0576331c4d882a1001e220c152885b008219a445a8697097a10f422781a7014623c215dc00f198e23d44a1891305921f341038d210cc211b432a828312610ae63e6880c856b307448542a5997e23a20eeccc90566077415e42a3921623b47028956850f33ec683856907910a161678186820b04141c1426f85920752123c4ab19f6091c21b4249889e2102021c0430659091e67d84ca83c716f450f4091812200b20efc96f126208c4439419183be080a0c6c2471355050e255845d067215ec2be8ae30ad200ea056c4770492365c21a40a1891a285c000403381da0a1c4e0400f8066085c0074033801e00cc04dc55b0b8e2072032c925112e026c4ad8c0b0c12165418886ab08d212da019c2a50142003c2e38065006623243038cc30c52242c1398de480cb0a9405088c905ae24942558e0b12ae0f4c43680650a56116424d86a1036602b403c859f028624f2050c2a512ae0f4c0504177831a254a050c00f054a05dc0c8892512ae00cc5d18897127a183430586090d0e192c355886d05060b3c22c8155051e16fc1d183a508d60c2425b844f12a60ce41be406592b616544ab80a100c905de152817703230a8c0c841778d4209bc0bb85a5154e0a1415881e284df126c22c83dd0ab2166c209840f00aa0c6468589e2832312b40c880658836256c4ab892510da1654225806512a60ce422e8ae30b3a32e2032c44b02b21654185806507f6152434986e7003506464ad8957124a1654050c86d09da106c225806512a60ce422e8cb90a120df2032c44b02b20c2c04083fb0d2a1a64341860501420dcc0c8851700ca09ba157c36f06c62dc2156c33908ba0e0a152c5c9001d0a8e1e989568537225c5d18380851317b434d867c845b0df40218382845311dc41e417f80ce0d046ec41059a2e041203cc3dd086a01e46cd4177805201ea0b0c2dd1185049e1338d36822b24dc516886681d3116457984590b4e08b204dc95b124a2a5c44b405798e608ca019c957124a0ccc44b400f8956026c02b83dd001e12642ad80891bc637fc0008a771b71003e02b80070136003c01982a302fd015e04d800f00ae022462c816907aa008a02bc00f02d2003c144800f00ae026c0748273186a049c08982e1022a2c9c5f3853d111d015e007816901360584044800f00ae008a044c45d01110586007817702c20a220bbc00f02d105864fe800f02ee0a6a04dc4ab001e026c1ee845900520a94019838b0932156c0448a4700020c8418f829502c201ec2cc86d08067) (ReplayFast.packedGroup 6 0x7c007807d12e20f2c16486b50cd627b44a1407d92ae007e00f85c900f9025e16182ec810b098c08d407f80e6118c2dc407d801e01f470b801f00fe00ac22285c70232249410b82cb07a602cc25b86ab0c6a15344e7811c80ff01f403f8121003e003c08c81ad124a1534042809712b5021608c81ad127a0a0c0ba8445093602141e7895308c6071c2458a5f12160a9c16d8adb0366180466b4085823224f414182cb01b2126c49e852b036a021405480f70252071c48541298a9a0b8c103847104c2012a090c00f003e04840158217088a0a941e9817304d60b9449e412180fa003c00f81ad0b8e04641528925033624f417288990506185456d82051215047648582b51c11028e033857a80fb007c0078e17035a01fc49284450b8e028c10b83d3096e1aac35686910c0602ec4ad893d02ea2fa40ca895300fa09f4231857b07060f0c3f640bb8b2a0aaa051c5c7161a09fc4ad80970a8615f203fc00f003e06b444b8925088a1f7c0aa860b0c0621e449e405985be0c1a00fc00f003e016408883d30056138435a866b00fe027e05d829d13da09a4474407f803e01640078111005601fc1e984e10d6a19ac08e89fd02c2028a03fc111013e00aa032c18b060d016602c801f001e01fc03284a1088a12e435486b5198619ac63b809f038e22d417788c2813f331c04f406591f60b1403281ff12920bc43308cc30bce0482072c44503a902ee16282c311c501fe03f82db05ba331c0b0882d041609c407e80cb04ae04a40b1407f80fe027e250844504dd01fe4238939161a0a7c4bb406580ca246a02cc01f001e0164250844509721aac304807f05ba09dc449407f89721ad4335830703aa0b1c447405983fe24e429188aa805f126c06582d704fe054200fc00f017600ac2228e17106e0f4c25b86ab0c120a6c70b844507a6366447682d7033e12dc35686030d561b8c49281f1059e256c2e185c10936150c2c6802f041609cc00f893d19da05d44648be903260ba44a9814f0582118c555402f888a385c1e984b70d561b8c16785c30a8a07c44ad849b0b82366447682d70d5a180c354864f0d6a1e7c485893d02ea0a0c1718297032a064c0f2805900fe053c0a9802f036e07e405483890412039404f41c982e606520bbc445156105b60f985f0817702ec0078e1712ba111425c86ab0dc60864586822282a31a840db815d02da00b40a88dee82db03ec04781388177225c007895d07961aac304829281730ddc1e4403792162324019c2e70849003e05c887302ee02e4110800f017600cc0ef823703921fa40b68247006d077e05c81df017508de0038032844300cc05c80bb04b6077e164822103be2332110c2e1119900de42188f512c609a401b41d785c2158a0bbc5c9017702e44ab4079858e128c170807903a902e601981c7017602e442b4135805201ca094c1f5026902ee05c80bb020b172443640bb817202ec007886d0fe60a8442d40bb817200cc4368129079e0a3c43840b981760a9405c40bb8176041405c80330442172405983d309460ab42a6844b03ae05da11ac5c9112d088600781198b9223b2082c0b90176085a05cc0bb0066041408c80b907a631fc00385ed100d046608280bb001e0882082c0bb001e00cc2518119097217b425d83d3046a08dc1708104846b001c4094119894602ec00786a90d56330c3718d25046a0f4c08c88e8817312f425d844b000e02e211bc033000e20ca05dc0bb006608ce2e3820584f2379205dc0330176081411b83cf0521088635586e30465058e1058162840b1aac3718205006609e411c8564840b081405d80331c1609b411084b4840b02ec102803304f21aac3718d23115e0b5c0658ce70a86170c16788ba84db00cc1e7828f118908de25e844f05210886225826c81770814019822105c2128c05d85ed000e0a8c4a240bb89461aa43558cc30dc634946918aeb017623a2110c4a3044208dc25c42ad800e256a110c4a30441086669188ec8177150c05d4205840a0864152c5c9119108662e484a3112e24943ef82190c0d08de080856b000e274c6054205806608141528161046d0a96705887f051209b600388c6840b128c10284b90bda113c1368079020215ac00389d311350a8e164856284db09b4003889484db128c10c8132840b128c35486b5198619ac692893d040a09b2149c7df12490a46465828f820215ac4e9413385aa04ca13bc7df123d09b66618d251125037e09d813d007a037a129c099027d08f646788bf04a2230a11acd23102d08ce69188b4845b113c4884113912633b4429404b811a04f2021c23d10e2112443b40338086172401980430226012c11988cd0592077e2518563128500ce0198113046a0be411680ff018a077a123c44f12c108d602185c90226228c0218113009608cc2918113126108ce0898872845b2ed45dd418d871606320a6c1a30299073e22b81ce82270e4c08941d984ee0762115c5bb07bd07c6220874082c30b840b041dd801e00aa0dec2d5075d069e17081bc823b129430941138086172401980430226069c08e818b079e232c25182c90ac625020d3c1130066010c1e983cf1776244403280ff11e209fc4a087cd0cc6288c576889e823b0f3c438411380660f4c021833908ba0be40c5811306fa08b4196850d0a0a04740ee81f108960f4c129891900ca)))) (q (q (ReplayFast.packedGroup 6 0x171c036823707aa0204257813f045636fc2bb803501c600a4095802b0bf61abc0a0406d80da0c54231805d06fa01bc0ce8d27048a2a8a073c20704ca171c0cd81630c52039c30a856103ca150c2bb4085827a095c04288ed1106216c16f811a810b08d409e8e0d0c0e066410382cb010a2b2449e41619c1a2a5c47c414189420f5422184b6827b006c10b40e9834212640f1802907ba116407480730735039e31480e705ce058200dc233003504de08082548037172400d408585be041408c80850469006e4858133026e09d42e3801b001e07fc082893d023208d41678283040e066430787de826f09d42e3801b001e07fc0828133127a046409e82a50336190c09b8614827b006c023800e803706b400d81338b92249200dc133020a007c081801b046a0414099801f083606e407e82a502c63382099c5c9003608d408280f30b8e007c0ff8285145a182c34980bb124903f62b580ab02022f5a07bc43f00cb0f6c07b401b8b9208cc03289250b8e07fc08c8105088a128420d80fd02660a940b1817309fa185402285430dc6058c0cd890b00362b6c1458386826f242c460893c81fb08cc0328925020a03cc0ac8047054a058c0bb4065803e0412001c00300ca03f44928445094212e43548cc318ee22fa07ec05f04a601961678003088a017c25084b90d561b8c2e18543008a03f201bc445094212e435a866b00ca00da07ec003026e0f0407e41378006111425084b90d6a19ac1e0805f138e225c0d38306826711fc1538a1b019a04da07ec89709d22202001c00310cd033e06781290281000e436800309420b0c42b817910d5036617b885b04c607041e240038266000a01ec27901fa07ca001c05f0836036413c80fd097e04f409d8475090200f405480cf10b6214c2838003043a0fbc331821b053a21b206cc28100be128420d80d910b621b442f8853049a00c410a40d981b2017a099c04700bd036606780d880bf064c0f0800f003e017c439887b10be21b4433816f048e09b442d8877079e00bc438405f83c2058c251800f003e21cc43d885f10da214c02f81d3026609fc1868cc310e208440df41e1851e09dc14081e084ef09dc147c01f10ad09de140801f01fe122c09d82db015221b464888528327003c08080ab0ad60f240c986c683c3003c07f84170916334c15381e103662dbc038427592160b8c49e4271859a0fc20a0c55b16120502136c4a3058612ec35a866b15f5095e60d82b4828f12bc0a3419384ea064a0b6c43d02d9058e170825682a309c40b140bd817a0542056c4750159051e0d0814684d70f4c7098378843b0b4430486e3195e08742e1415b859a056c117c4a3045e12e212cc2950339095e173890a81c30f4c07084ba84a7271c010424d85be0932127c25b127109361318510848f1f0c67a41a785be22220bcc179034d08560e582148423038c5b740f38b92256a05fc2411095029e10880f3071a02fc0534241820213ea11fc38b135508e60a4802a846f17244a9422f95161aaa112c3551969063e2578d8481f7136c26b85a881eb21cc0188852810712641c580fb01ea020c0c7801682ef13f430b860302ed088e01a8de284432294225884e8087022402142198a8606d2106c2691b0d082e2e4890a8383150c022413781e205740e08a0b026d00860108924831b08ac0c6420980b62902043c4ad010d07ae21f884c825b02041ea812c839f073c12c41cb888a10fc43b4031887a111422180d510e1008648081cb00620084023888e806300c40e5c01f10cd00c62e48021006206e443389371a1a24e20dcc4af01fe36fc0d0813e806312b41638021022206e40d080ff09f636fc000856103d600c44718141819e156c5ec81ca827f15a41c5822b00ce00d418f8a46813b024c09f405f90e613ac42d403185be098c10380ef09f21984331863b028218246bc8be7013a00c402f41cd883a196a02fc24d049e073402f41418332050432a4115887e25ba043c05b022a36fc6c28557010d039625082dd0592172407241bb87aa21c20d4c44f08a1045624e84ad0716016c6f181a9078d008648f82dd0592172440289ed0cc619a4304869704160774104802111ae206470688848043172416489ed0cd21a5c10581dd11c6172416489ed0cd21a5c10588670962008400786630c120b7440281bb0932045444742098b92082c0ee82091201082e1e58866841317242588867003e0f2c24e802111c606ee2a185c904c620a40448de3125a02a4227808107aa08ba0b5c19b02e205ac0dd8241047e18fa0ffc55b036907e617084c083e7033409d41e5859e1b8c11241df8a8626da04ac09502db05b4157807c82db0d741b4836b16e903ae5bf8b5906ae2dda04acb7316f9023e04a808f002d017e02f816d01d507661418152815709e42b580aa836b0a042be419382022dba0c7c3210761058630c8d7882a7192404b4151841a37ba038c41701fe01c456286810cf104a61408252824312b40c7404b81f6012a028c05110e504762ac857c81ef165418840b185aa0cba028c87d00a203dc3f98df50b9634ac40e885310ee150c0588a3f0b2a219a07bc87d00a203dc435886705062a7c695887681ef36ac429405190fa076443e887310be21b46fa885b0a9a014442940d981fe04ea03ecca9196e0d945bf401f803e01f42e4895680fb) (ReplayFast.packedGroup 6 0x86016801f00320054023803d0082061c04f801b117e128c17081d4803300dc02088bf00ea00540168041013e007c0f4801b11c600643308cc318ee008204fc041124901d64148041802a00b400f89c7013e00b400f80150136027c00a802d003e07a403a8041003622d44048269053a19a434b81a900da232a04fc015005a007c4e38075005a021600d808481370334053847f01f204c2042c231119d020e00d89ed0036027c416407580ea00b4041801b00820b8427480f28107010400d802d002a007c2748021804200aa03ac01b005a128c02082c315f619a434b85ed03ae2512010c19f0ad60082023c11900590106016801b0462256c00f819f008205244ae4041802a00b400d823112b6010441b801f07961ab4036860312a6020404289c71191010600f801b000604dc4ae402d805a215c01bc1c7002900b6433802d003600dc43682f7014a216c6f9826910ee010403681ba806f128c01681110036003c439802b07a612ec3548cc3113221aa016c01b0fe6017c00a849d019a040430d813704f215ac07e80b90271008625587e10216011a00ac02d0106007c00a81a1003600840dc8238805b00dc0168074806f005425781a10036020c00f849d004204fc11580368043020c01680150042006c1188918810700b442f4059895e06846ed8343008d00de6df8dd9006e00d419d8001028e034c190861a806f37fc11f8321006d011e6ec849d0716028414a8341092206741f18222806f00040a3402d808e00dc088801b002a00840168231003e068402c81dd0056052445488f90fbe02bc132860d0bf60be4096802280b300b400f838b002a12bc0238021059e006c11881a107820f2c45486ab0dc6170c2a1823f0002340c1f0813f1756291c0248208808f011c01b8111002a0084167802d003e068400d84af027e0524520802b07961aac371806d0b8600042a1814701a62eaa023c037002a008400d802d0462256c02c86690d2e06a41e5896705f225da01bc047002a008400d802d0462007c01b81b90036256c0ed88a8808f020c00a8021059e00b400f81a10036011c0a482f7106e00ac5cd871e8107006c00a8021005a08c400f8047108900de00d87ff03b620da016c86d005a0054010801b006e214c55e887709320b7c138808310f600c42eb4083802a0084167801b037a198c17840698036017c007802b094225bc0b4826b115100a600d805f001e214c43987f30052038201bc0150042068400d82cf006e00b44368069000603c4062887a80d30b7c00d87f3024e099c33483c50d2e150c0a4823f00560504438402d802a008400d805f001e21cc3f9802907a600b44364037802a008400d803710ee37cc376866b10da03bc17b885a806f0054010801b00be003c015824710ed00b600d82df00d10056016801b002a22fc42b805f0462233c019803711a500b604189010036005402f885f059e08c448c802d111201d40aa891b045e0374116402d8106006c480801510be08c448c84a300be058c485803704de246c227802d1221022e019884e81070b9c00d801500060324041801b09460a2403c82d50006017c04580e71249022e00d809b126e0554021822e8107006c02f886710f62af443b849901ba00041c584ab01160a5404140c9802a0b9c06c801b0006017c06480f301eb00cc45540f38036017c0cf80450292150c49c81d112b9032600d80c9111e08c445440c98036017c17b80450a86032449280f311c503661738853003621b406c805e81e7098c1e240e78036017c16a84a30fbe05543038611045e330c376843d089e06fc08480e30002022c4b440c9803608c40e8895a8137006c49c8977042a056a019c14903460afc041808a805b03340164015802a22dc00a80330036215c45f88c90316148a019c033002a2202019c033033e005400d8857117e007c11888cf023222d41328239003608c446782cf003e0f2c35586af0dc617ec03685c31196150c4c5812c8067202400ac0c901e6005403a802b001e077400d8149006629dc2b781e680eb240400d88890782217a00ac10501e60054064403382920e2c3f08a13034a01d408740158c52330c35486150036039c24c801500560f74641809b087a02c200ac01b002a320c01980f4820b208c07980c90036039c3f987ff020a20a41678155005608bc06e824881e7032400d819f022a03cc480801b10be13a4485411985ee007a08ac19f0192006c07980c9003604143148cc30d5211ec00d80e700da00cc4384105803600cc3f940f38056052400740c98192006c0798901123208c442f40f381e6006c3148cc30d52041443b81a912ce320c0448214820b128c00d8cf50972010c01540f3801e00ac00d80f31202091c48c40f38036005408a8c828193006c06440e78036007c439885f002a1fca04dc01b10a622ac0d4808f839e227a02ec2dd04e100b6693838d14ca115c18a805d011e087c016401b803604ca042c445039100a6250887a80372744082801b0136007a00dc20b02320214082801f093a081c09e826501ce0a9400d80f3089605642ca80290a8607b411386e701521a4c091861a805312bc00f838b02b2112c24e819f027a171c2bb8de31732159c2b480a901a60c241fd86950bf604b411b831700ce16ec2c280770b720f9c1ba805b031d006e00f819f0036)) (q (ReplayFast.packedGroup 6 0x10c24e838b001212b424485bb1a02030c0698039029a021a005c5690ace010c24e838b095a068414a800b09210046021849d07160be425681a10002016414a84910ace15a4005c3e3006a007409f808680130be400582e905b60adc02a8009029e010c0128111009a000c0108011004600a2008c00b00860ba40088cfb06820094088805500120be420c82b3056209f403d80b507c616940b3808b07ad013625681a10716127412c83008053020c01482ed0cc6199431a8603032e00fe07080f102ae0272008c02500aa0be400582e9054e010c256803f0386013434f8010809b04440048419029e174c034403f85d2053c088817b07da346c034400b85f201d4050800b009a00fc01640a1895a028466440838106039406c80b3013d028622e800b009a00fc02a814f004a12b408681c5085e01a614c8021822201a406a80f3004203dc48182c30b2a076204ac29900e9002e02a800b024101560218459095a057c0ae805b0936015415e408f82120404070408b8b6a162a023c55702fe00d2021c025038e022c04780bf120202bc02182d505be0bb40238663017218244eb80e90189022e04580030142029c29f80e901cd022e04d8025059e071c3ef86090cc6003c09e808584ce01e2021c90104ce02ba012c015050202dc0128065002a003c02180850b8e01f407a809b014a04540a04085810a000c05080a703720a0c54980e6810b148c07c809504a206e40454065821e003a021c0c50372010a012c019002a0a0400780b7004a171c10280790086051c22c8139014500961c98003002a003c07f810f0a460a0405b81c7082e04ec042817b02fa00940b78064816f03fc20b80b70275051e087809b014a006c13186f9008e01f40a0c1b901b904fe191822880f701ec13e8190827b042c17640b3816615344df81568147047405141398b3216942dc411582aa0b5410c811481df13fc07741358a0616e2099c13106a62e02098c0eb02560da41a88b7a82570db41b5822481d703ac5ac836f06b232c2092c16b024d015e5a98056824711040914065824a006c441812b1afe10f422d846111660194458412b8b9604ac096c461099104ae441816511f205546c0853f11ca11345e5845b03061c9c47341258036049421e8d7e824b220c092812b003611840aa85b517a2165447c412b824a0594230801a824b220c0aa8bcb02ca006c2548124824f05c4507412382b20e5a08cc4951bfd045e50e818914710456141859515cd04060808251120101ae282857c80a301ac11d803a8007000c028411380062152087c0031569042e001899a8213000c42e410580061f5a081c00312e90406001890481f3000c44840f7800624fa07ac003129503ce001896481e3000c4b640e7800621d2072c00312b10386001891681bb000c4bc40d98006255206ac00312a1032600188e0818b000c49740bf8006219205cc003126902be0018922814f000c43440a5800621f2050c00310a1027e00188ea813b000c47b409b800622b204ac0031141023e001888c8117000c45340858006221a041c003121101f6001897280f3000c48e4075800625aa034c003125500f601e8a4a80bf1564568405d84f60272029c5bb0b7a0072023c2c71b9e28c2021c003115a252c49d853f12f101060378344807b078c09a4037800624ec4b989790b2a1d42018c00311c217f447b402d812a05b4016807d06c232b2016c36d1075008e01180030c6500a60018aee8047000c41a881504c62082010c00312a220fc133890e803f000c46a401b800623f200cc003127500560018848801f257c001c01f002a006400d8003001e093a00cc0150036007c02f800f0032000c09b801b117a218c03c892080330064007888e803f00640078015003620a44478925022e071c45f400f801e007c01080230036017c00a81370036017c21e80d501fa0052011c01f002a006c02f800f026e0852010c00f003e0084227844b088a006c02f8019004600b4019889c8047006c02f8019002a008c0144021801e007c00c801b00be0084016884b0886022a016c01b0206017a010c01b00be006400a884d004200a200fc00f002a007c01680310056001c0214031803600c40e5402d803e00645cf8853088a113c047802a8053088422281ea803f006400f80288047090444d4021889202fa007c0210036003c02f8015004600b43ef86090d5612e424f84bf191a00cc042402d801e008400d801510ae000c12d887a8043128c00d800f00be006401682cd02b608bc25c81550d5621dc0108499037a21ea016c01b0225008e00d800f00be006402980f50043006c001400f8042006c1678023005a0774015803d001e0f7422c84990162198c041402d80360f042eb886b00ba21b2011c019059e214c449889701ca077402040218042006400a801b02d2014c016802b008e00dc25186090c221aac37684bd00d20f5411e8a69004501a600d824280a7006400d88a90462214a023c1dd0032006c25c86ab0c121f7c3fb8a9700a6385442c4041803200540e3801b0ffe220c1068880805b006c1e0802c807b006400d8897106e23b470a8015038e382a01bc1dd0fbe05843f9402d81ee21da010c00f0056006400d824700d10066010802d003e006404d801480430064020802d003e005401084450896113c49982411251) (q (ReplayFast.packedGroup 6 0xbdc026802f190e0072009c2d7000e00540658001005a026400b852b0e8e06bc05680118002001c08981830076119c5fd8bff171201445fa400f801e00642e3801301e9003e0048007003200542e38045093a033430d804f003a006c2db8011001d006e09b80fc8023013c0008007002a0a0400880931bda00cc08981830036022c0294011840633ec008401d850202645a1825f0b6e33ec03b4009801e00642e3809b003a020400f82d500ca148c2db864105e2002405c401f8136171c030401d813600642e38065003a02a4648800e803b001c00a8019019e011c04d85c700ca0a04021813b02520ca402b80270a861b140074019801e007407a8001003e0064052401d800e081400a4013804202340094019803200c403c40138036348c03e40098052198a000c009000e0054140801d0002001c00a81c7050203fc2b4804b050e060403c40018002001c00a80ff082e12bc5ab800d00ae36141944001800e0054140801d09ae001c00a8281000216dc035841716ae015a000c007002a03ec26b81a10502008c2e380010072143428280ff0916105c25780710096061409d82a70a6e3454009814b1b7206cc06f403980b201040164023826a06d2003c00f021e006400780230b8e001c04d85230101001e0078081000e007c00780230b8e00640888081060e199430186630dc61984327803f001200ac07a8175010e041426e8cd108c601b428f85a100fa348c0e8828d003613dc2a2827d13fa07dc03c86bd04ce280456a8c9d193e0e5420f81cc8047023c040800f0072071c0878111001200ac01f802300f6019c33186650c6a180c07a808700da022201cc08f001e02040888009005612bc0d0803f13fa00e40ba80f48073043c03d86650c0609f401c811d014600f426f818d00f900f603d86650c0600e4231866905ea15ec2b3856900e601fc01e89d7013500f624d803d07220eec6388091002101ee042807a811f020400f8007001d0236376866b13da003a026c281009a032c35080430651022e13180788113006c03c815700f9019e04d811b003100fe00c8067001e071c07a810f002a0a0c04280dd010216540ac803e80cf003c00f8015000e020201dc03b00ce040a013c281004d021e0ba803880d32d8c0348b6880eb2f245e6805516b5016e03a8c3c804b00945b3405397e62fbc0298bf080af016c0438c3d00ae3122043c06900ba30da01cc06700720652041c4e5028a270202dcc451872016c62840818102172c052408180063474052407b85920bb2012cc51004a30e203bc1fb0021018600d8bb900f901660308c4918b6016461e406180f6018403b8c3680f7311c02d8c3a804b0d9c012407786c6009203ac361004901a61af802480cf111c012406386b60092030c3570049017e1aa802480bb0d4c012405b869a009202cc34b0049015e1a4802480ab0db4012405386d20092028c35f00c501366458056808f031c02e404384fa017a01fc2c302a500f602980768077113401240398102009200bc093011a005a016c02d070a009201bc5051a7d00d6009800d01ad00461c18011004900c614182e105860492014c49905aa182437180b103561ce424381de804b01d4097892d00ea009444f802908c200c426288ca806321c44b4895309d2171c03a812d0053009444f887112d201d44b38953125a07c409185c7020e232a012c87112d201d449687df0c161a4c05d8d2b12cd001e00c802502220b84161803503f200ac003811b013600dc17b82730062171c014814300e900de0128111058600d40fc802b000e0b8404b86650c06198c371801b006e03740448159032e01d201ac261004a15ac08880310b8e15ea018c4e9053e00ac00380dc804b021400c8079024e03d2010c2c905a6027a00ec09919a500460758131025604cc5bc400b892a0e2c1d94009838e0be40218025095a002c00180110042126c03a801d00620f0c0e182f900420094021800b0006126c03a801d05ae002412e402981ba00a403e403180860b5c23b8009095a097401c4021802215a4005800305f200240218025095a068401e8075003a0b5c01081b7064e03440188035007e12441f18067007607f201fc487077600e621b85b1087500d6021800905ae06dc06884ad006a121c1dd84370b5610ea01ac0310086002416b81b701820084256829500b6005c1a183c68063010c00482d7036e0adc24680348023002c00182f90012010c01284ad034200c40088489056e123403a8d01006a00f400e40358012010c256802101a2053403040318032002c03e800b0006010c24d802505f201d406e802982b20c2c226859504250076041810b0051004600480430022007401881b0805300a448080b9018a02cc06440298106044401180970cc600a431a8159007d00c600581a1095a12441c8803100920be401281111422010c004839919920ef404a40318012010c012811101b600e40db82a9054e37e4030401d8012092c0214011804a010c00582f907ba01d41f283e3090e002425681a107b2284c02d8341086210ac2198011004200742bb402185ae2b5a00ec5c701c6000c04081110046020c247810b07a200a4062815901e10046088854300a22c0c01180830b72171c085808f01de00c2005c043095a06841c5849d0022171c00e849100160f8c0238576803b) (ReplayFast.packedGroup 4 0x4400b8007000216dc0018023040201bc0094003805200062db80070032000c0008005003e017c02a8c48800b00640038017001e047a000c0810032001c2db80030002006c2e94003840200dc2be4001800e01d42db85b1000e005c00c80030afa0a040158001004e003440e801d064e00d40044001802a001408f800b005a000200ac9a1031228ea006c01700190016002802103120052001c019000e0ea40014023804a008c0344027802e060a010c021004d00b633a875d022d002e08f89a1133e002a007c00f000716dc0014029800e015a013c02716b900860108bf900aa2fda013cb6100ba2d7a011c02500aa016a010c05f00c62ff200fcb6900ba2d9200ac42716ed004e340857a800300041c58015001e07bc216800b8012002c024832b09b6135c10783e88023004c008400182320002005c00b00010076083800080373474000401988c2000200bc45b0001005625380008027172c000401189920002007c495000100263b88000800f119400040038dae000600380150502002400780cb0002054405581f504bd0006003801500320024007801b05ee000c065804305ae02f40cf800105d600742db802d0026005c29581af0022020c076401d813216dc016401b8196))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21321 : (runProg 6 (evenMask 217) (s21321,get4 s21321 0) p21321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 51] [12] 0 0 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h46 h56 h62 h63 h80 h84 h92 h103 h104 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s21321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4769,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u92 (R u84 Z1032 84) 92),(R Z6146 u116 116),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z2171,(R (R Z7398 u16 16) u80 80),Z2171,Z2171⟩,Z3433⟩,⟨⟨Z159,(R (R Z5072 u63 63) u127 127),Z159,Z159⟩,⟨(R u120 (R u84 Z1246 84) 120),Z6356,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨(R u109 Z2319 109),Z7511,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3651⟩,⟨⟨(R u103 Z336 103),(R (R (R Z5520 u63 63) u90 90) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6556,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2532 49),(R Z4006 u96 96)⟩,⟨⟨(R Z560 u76 76),Z5946,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6863 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u49 Z2902 49),(R Z4442 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z6210 u116 116),Z1114,Z1114⟩,⟨Z2197,(R (R Z7422 u16 16) u80 80),Z2197,Z2197⟩,Z3491⟩,⟨⟨(R u65 Z221 65),Z5160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1474 29),Z6396,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),Z7672,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3735⟩,⟨⟨Z366,(R (R Z5602 u90 90) u96 96),Z366,Z366⟩,⟨Z1756,Z6596,Z1756,Z1756⟩,(R u49 Z2591 49),(R Z4086 u76 76)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6000 u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1946 u46 46),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3015,(R (R (R Z4550 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4867 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1154,Z6278,Z1154,Z1154⟩,⟨Z2246,(R (R Z7451 u16 16) u80 80),Z2246,Z2246⟩,Z3545⟩,⟨⟨Z281,(R Z5253 u91 91),Z281,Z281⟩,⟨(R u93 Z1499 93),Z6438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2473,Z3797⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5671 u63 63) u91 91) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u103 Z1808 103),Z6648,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2731,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R Z771 u80 80),Z6054,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z2021 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62),Z4654⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4981 u76 76) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1201,Z1201⟩,⟨(R u124 Z2280 124),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3614⟩,⟨⟨Z299,(R Z5438 u90 90),Z299,Z299⟩,⟨(R u29 Z1556 29),Z6480,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2513 113),Z3873⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5754,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1831,(R Z6773 u116 116),Z1831,Z1831⟩,Z2787,Z4336⟩,⟨⟨(R u84 Z925 84),Z6092,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u109 Z2116 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3352,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4783 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),Z6156,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2179,(R (R (R Z7403 u16 16) u80 80) u104 104),Z2179,Z2179⟩,Z3452⟩,⟨⟨(R Z166 u20 20),(R (R Z5114 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1316,Z6368,Z1316,Z1316⟩,⟨(R u109 Z2323 109),(R Z7546 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3677⟩,⟨⟨(R u103 Z344 103),(R Z5537 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1712,(R Z6570 u104 104),Z1712,Z1712⟩,(R u113 Z2556 113),Z4030⟩,⟨⟨Z567,Z5962,Z567,Z567⟩,⟨(R u45 Z1880 45),Z6925,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2934 113),(R (R (R Z4467 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4837 u63 63) u90 90) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1133,Z6238,Z1133,Z1133⟩,⟨Z2211,(R (R Z7427 u16 16) u80 80),Z2211,Z2211⟩,Z3498⟩,⟨⟨Z247,(R (R Z5177 u63 63) u127 127),Z247,Z247⟩,⟨(R u93 Z1485 93),Z6412,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R Z7742 u104 104) u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3758⟩,⟨⟨(R Z377 u16 16),(R Z5610 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1761,(R (R Z6608 u104 104) u116 116),Z1761,Z1761⟩,(R u113 Z2615 113),(R (R (R Z4118 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6012,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1967,(R (R Z7081 u16 16) u80 80),Z1967,Z1967⟩,(R (R Z3051 u91 91) u127 127),Z4556⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4897 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1161,(R (R Z6296 u16 16) u80 80),Z1161,Z1161⟩,⟨Z2253,(R (R (R Z7455 u16 16) u80 80) u116 116),Z2253,Z2253⟩,Z3564⟩,⟨⟨Z286,(R (R (R Z5267 u63 63) u96 96) u127 127),Z286,Z286⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6458,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R Z2486 u80 80) u104 104),Z3813⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5697 u63 63) u91 91) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1819,(R Z6662 u116 116),Z1819,Z1819⟩,(R u62 Z2751 62),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z776,Z6068,Z776,Z776⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u62 Z3280 62),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4997 u76 76) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1215,(R (R Z6334 u16 16) u80 80),Z1215,Z1215⟩,⟨(R u45 Z2302 45),(R (R Z7482 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3618⟩,⟨⟨Z321,(R (R (R Z5453 u63 63) u91 91) u127 127),Z321,Z321⟩,⟨(R u93 Z1593 93),Z6488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2519 113),Z3877⟩,⟨⟨(R Z510 u90 90),(R (R Z5778 u63 63) u127 127),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1835,(R (R (R Z6787 u16 16) u80 80) u116 116),Z1835,Z1835⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R Z958 u20 20),Z6114,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2133,(R Z7314 u116 116),Z2133,Z2133⟩,Z3370,(R (R Z4739 u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4804,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z6178,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2184,(R (R Z7407 u16 16) u80 80),Z2184,Z2184⟩,Z3458⟩,⟨⟨(R u84 Z177 84),(R Z5133 u91 91),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1375,(R Z6380 u116 116),Z1375,Z1375⟩,⟨(R u109 Z2328 109),(R Z7556 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3708⟩,⟨⟨Z353,(R (R Z5550 u63 63) u127 127),Z353,Z353⟩,⟨Z1736,(R Z6578 u116 116),Z1736,Z1736⟩,Z2575,(R Z4050 u76 76)⟩,⟨⟨(R Z587 u16 16),Z5976,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6945 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u62 Z2953 62),(R Z4486 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4850 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1143,Z6254,Z1143,Z1143⟩,⟨Z2229,(R (R Z7431 u16 16) u80 80),Z2229,Z2229⟩,Z3506⟩,⟨⟨Z262,Z5215,Z262,Z262⟩,⟨(R u93 Z1489 93),Z6422,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z7770 u104 104) u116 116),Z2435,Z2435⟩,Z3762⟩,⟨⟨Z382,(R (R (R Z5624 u63 63) u90 90) u127 127),Z382,Z382⟩,⟨(R Z1786 u39 39),(R Z6616 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z4132⟩,⟨⟨(R Z719 u80 80),Z6030,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1972 u104 104),Z7088,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u124 (R u92 Z3088 92) 124),(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z4916 u76 76),Z87,Z87⟩,⟨Z1180,(R (R Z6302 u16 16) u80 80),Z1180,Z1180⟩,⟨(R Z2263 u60 60),(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3574⟩,⟨⟨Z290,Z5298,Z290,Z290⟩,⟨(R u29 Z1508 29),Z6466,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2495 49),Z3825⟩,⟨⟨Z460,(R Z5712 u96 96),Z460,Z460⟩,⟨Z1823,Z6696,Z1823,Z1823⟩,(R u120 Z2763 120),Z4316⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6076,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2043,(R (R Z7199 u16 16) u80 80),Z2043,Z2043⟩,Z3319,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5020 u63 63) u76 76) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1230,(R (R Z6342 u16 16) u80 80),Z1230,Z1230⟩,⟨(R u45 Z2310 45),Z7492,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3633⟩,⟨⟨Z328,(R (R Z5472 u63 63) u127 127),Z328,Z328⟩,⟨(R (R Z1629 u16 16) u28 28),(R Z6540 u104 104),(R (R Z1629 u16 16) u28 28),(R (R Z1629 u16 16) u28 28)⟩,(R u49 Z2524 49),(R Z3974 u76 76)⟩,⟨⟨Z518,(R (R Z5806 u63 63) u127 127),Z518,Z518⟩,⟨Z1840,(R Z6840 u104 104),Z1840,Z1840⟩,(R u120 Z2870 120),Z4382⟩,⟨⟨(R Z988 u91 91),Z6130,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2152,Z7336,Z2152,Z2152⟩,Z3384,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4813 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z6198,Z1107,Z1107⟩,⟨Z2188,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2188,Z2188⟩,Z3465⟩,⟨⟨(R u84 Z186 84),Z5148,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1382 u28 28),Z6388,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2360 109),(R Z7652 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3715⟩,⟨⟨Z359,(R (R Z5571 u63 63) u127 127),Z359,Z359⟩,⟨Z1752,Z6586,Z1752,Z1752⟩,(R u49 Z2579 49),(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5990,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1937,Z7054,Z1937,Z1937⟩,(R u124 Z2975 124),(R Z4526 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R Z6262 u104 104),Z1147,Z1147⟩,⟨Z2238,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2238,Z2238⟩,Z3533⟩,⟨⟨Z272,(R (R Z5235 u90 90) u91 91),Z272,Z272⟩,⟨(R u93 Z1495 93),Z6430,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u46 46),(R Z7800 u104 104),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3774⟩,⟨⟨(R Z402 u104 104),(R (R (R Z5642 u63 63) u90 90) u127 127),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u103 Z1796 103),(R Z6632 u116 116),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z4156⟩,⟨⟨Z724,(R (R Z6044 u16 16) u80 80),Z724,Z724⟩,⟨(R Z1976 u104 104),Z7094,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u124 (R Z3099 u116 116) 124),Z4604⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4959 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1196,(R (R Z6314 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u124 Z2271 124),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3593⟩,⟨⟨Z295,Z5425,Z295,Z295⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R Z6472 u116 116),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R u113 Z2507 113),Z3854⟩,⟨⟨Z475,(R Z5733 u96 96),Z475,Z475⟩,⟨Z1827,Z6736,Z1827,Z1827⟩,(R u120 Z2773 120),(R Z4328 u96 96)⟩,⟨⟨(R Z906 u20 20),Z6084,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7209 u116 116),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3333,(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5042 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u120 Z1237 120),(R (R Z6348 u16 16) u80 80),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R u109 Z2315 109),Z7505,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3642⟩,⟨⟨Z332,(R (R Z5493 u63 63) u127 127),Z332,Z332⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6548 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2528 49),Z3992⟩,⟨⟨Z531,(R (R Z5846 u63 63) u127 127),Z531,Z531⟩,⟨Z1853,Z6849,Z1853,Z1853⟩,(R u120 (R (R Z2889 u104 104) u116 116) 120),(R (R Z4422 u90 90) u91 91)⟩,⟨⟨(R u84 Z1021 84),(R Z6138 u104 104),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2159 u46 46),(R Z7364 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3393,(R Z4757 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4770,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1038 84) u116 116),(R Z6148 u116 116),(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨Z2173,(R (R Z7399 u16 16) u80 80),Z2173,Z2173⟩,Z3434⟩,⟨⟨(R Z162 u20 20),(R (R Z5101 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1255 29),Z6362,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2320 109),(R Z7525 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3656⟩,⟨⟨Z340,(R Z5522 u91 91),Z340,Z340⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6558,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2553 113),Z4014⟩,⟨⟨(R (R Z561 u76 76) u91 91),Z5954,(R (R Z561 u76 76) u91 91),(R (R Z561 u76 76) u91 91)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6886 u16 16) u80 80),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u113 Z2921 113),(R Z4450 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4825 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,Z6220,Z1116,Z1116⟩,⟨Z2198,(R (R Z7424 u16 16) u80 80),Z2198,Z2198⟩,Z3493⟩,⟨⟨(R u65 Z227 65),(R (R Z5164 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1475 29),Z6402,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2386 45),(R Z7677 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3739⟩,⟨⟨Z369,(R (R Z5603 u90 90) u96 96),Z369,Z369⟩,⟨Z1757,(R Z6602 u104 104),Z1757,Z1757⟩,(R u113 Z2612 113),(R Z4088 u76 76)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6004,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1948 u46 46),(R (R Z7075 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R Z3020 u60 60) u63 63),(R (R (R Z4551 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4875 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z6280,Z1155,Z1155⟩,⟨Z2247,(R (R Z7452 u16 16) u80 80),Z2247,Z2247⟩,Z3546⟩,⟨⟨Z282,(R (R (R Z5257 u63 63) u91 91) u127 127),Z282,Z282⟩,⟨(R u29 Z1501 29),Z6442,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2483 u80 80) u104 104),Z3799⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5679 u63 63) u91 91) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u103 Z1809 103),(R Z6654 u116 116),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2734,Z4194⟩,⟨⟨(R Z772 u80 80),Z6062,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2022 103),(R (R Z7188 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62),Z4656⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4985 u76 76) u90 90),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1203,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1203,Z1203⟩,⟨(R u124 Z2282 124),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3615⟩,⟨⟨Z300,(R (R (R Z5442 u63 63) u90 90) u127 127),Z300,Z300⟩,⟨(R u29 Z1564 29),Z6482,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2514 113),Z3874⟩,⟨⟨(R Z507 u76 76),(R (R Z5760 u63 63) u127 127),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1832,(R (R Z6783 u16 16) u80 80),Z1832,Z1832⟩,(R (R (R Z2808 u39 39) u56 56) u63 63),Z4342⟩,⟨⟨(R Z934 u90 90),Z6094,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z2121 109),Z7307,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3353,(R Z4736 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z6158,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2180,(R (R Z7404 u16 16) u80 80),Z2180,Z2180⟩,Z3454⟩,⟨⟨(R Z167 u20 20),(R Z5117 u90 90),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1317,Z6374,Z1317,Z1317⟩,⟨(R u109 Z2324 109),(R Z7553 u116 116),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3679⟩,⟨⟨(R u103 Z345 103),(R (R (R Z5541 u63 63) u96 96) u127 127),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1723,(R Z6572 u104 104),Z1723,Z1723⟩,(R u113 Z2557 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨Z569,(R (R Z5970 u16 16) u80 80),Z569,Z569⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2942,(R (R Z4470 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4843 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1137,Z6242,Z1137,Z1137⟩,⟨Z2217,(R (R (R Z7428 u16 16) u80 80) u116 116),Z2217,Z2217⟩,Z3500⟩,⟨⟨Z255,(R (R Z5182 u63 63) u127 127),Z255,Z255⟩,⟨(R u93 Z1486 93),Z6414,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7747 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3759⟩,⟨⟨(R Z378 u16 16),(R Z5612 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1762,(R Z6610 u104 104),Z1762,Z1762⟩,(R u113 Z2616 113),(R (R (R Z4119 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z6014,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1968,Z7082,Z1968,Z1968⟩,(R u124 Z3081 124),Z4562⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4911 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R (R Z6298 u16 16) u80 80),Z1167,Z1167⟩,⟨Z2255,(R (R Z7459 u16 16) u80 80),Z2255,Z2255⟩,Z3566⟩,⟨⟨Z287,(R (R Z5276 u63 63) u127 127),Z287,Z287⟩,⟨(R u29 Z1505 29),Z6460,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2487 u80 80) u104 104),Z3818⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5701 u63 63) u91 91) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1820,Z6676,Z1820,Z1820⟩,(R u62 Z2752 62),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6070 u104 104),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7195 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u124 (R u120 Z3307 120) 124),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5001 u63 63) u76 76) u91 91) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z6336 u16 16) u80 80),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u45 Z2303 45),(R (R Z7484 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3619⟩,⟨⟨(R Z322 u39 39),(R Z5459 u96 96),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6534,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,(R u113 Z2521 113),Z3878⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5782 u63 63) u127 127),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1836,(R (R Z6791 u16 16) u80 80),Z1836,Z1836⟩,(R u120 (R u103 Z2823 103) 120),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R Z959 u20 20),Z6116,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2136,Z7316,Z2136,Z2136⟩,Z3373,(R (R Z4740 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z6182,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2185,(R (R Z7409 u16 16) u80 80),Z2185,Z2185⟩,Z3460⟩,⟨⟨(R u84 Z179 84),(R (R (R Z5137 u63 63) u91 91) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1378,Z6382,Z1378,Z1378⟩,⟨(R u109 Z2356 109),(R Z7605 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3710⟩,⟨⟨Z354,(R (R Z5558 u63 63) u127 127),Z354,Z354⟩,⟨Z1737,(R Z6580 u116 116),Z1737,Z1737⟩,(R u49 Z2576 49),(R Z4054 u76 76)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5978,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1924,(R Z6951 u104 104),Z1924,Z1924⟩,(R u62 Z2964 62),(R (R (R Z4510 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4852 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1144,Z6256,Z1144,Z1144⟩,⟨Z2230,(R (R Z7432 u16 16) u80 80),Z2230,Z2230⟩,Z3527⟩,⟨⟨Z263,Z5216,Z263,Z263⟩,⟨(R u93 Z1490 93),Z6424,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2452,(R Z7775 u104 104),Z2452,Z2452⟩,Z3763⟩,⟨⟨Z385,(R Z5632 u90 90),Z385,Z385⟩,⟨(R Z1788 u39 39),(R Z6620 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2651 u20 20) u56 56),Z4134⟩,⟨⟨(R Z720 u80 80),Z6034,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1973 u104 104),(R Z7089 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u124 (R u92 Z3091 92) 124),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4920 u63 63) u76 76) u127 127),Z88,Z88⟩,⟨Z1191,(R (R Z6304 u16 16) u80 80),Z1191,Z1191⟩,⟨(R Z2266 u60 60),(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3575⟩,⟨⟨Z291,(R (R Z5302 u63 63) u127 127),Z291,Z291⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6468,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2497 49),Z3830⟩,⟨⟨Z462,(R (R (R Z5716 u63 63) u96 96) u127 127),Z462,Z462⟩,⟨Z1824,(R (R Z6716 u16 16) u80 80),Z1824,Z1824⟩,(R u120 Z2764 120),(R Z4318 u90 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6078 u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2045,(R (R Z7200 u16 16) u80 80),Z2045,Z2045⟩,Z3320,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5028 u63 63) u76 76) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 Z1231 120),(R (R Z6344 u16 16) u80 80),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z7495 u116 116),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3635⟩,⟨⟨Z329,Z5475,Z329,Z329⟩,⟨(R Z1630 u16 16),Z6542,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u49 Z2525 49),Z3978⟩,⟨⟨Z519,(R (R Z5810 u63 63) u127 127),Z519,Z519⟩,⟨Z1844,Z6841,Z1844,Z1844⟩,(R u120 Z2875 120),(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u92 (R u84 Z1017 84) 92),Z6132,(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z2156,(R Z7337 u116 116),Z2156,Z2156⟩,Z3385,(R (R (R Z4750 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z6200,Z1108,Z1108⟩,⟨Z2189,(R (R Z7416 u16 16) u80 80),Z2189,Z2189⟩,Z3467⟩,⟨⟨(R Z189 u76 76),Z5150,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1383 u28 28),Z6390,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2362 109),(R Z7660 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3719⟩,⟨⟨Z360,(R (R Z5576 u63 63) u127 127),Z360,Z360⟩,⟨Z1753,Z6588,Z1753,Z1753⟩,(R u49 Z2587 49),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5994,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1940,(R (R Z7068 u16 16) u80 80),Z1940,Z1940⟩,(R u124 Z2986 124),(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R Z6264 u104 104),Z1148,Z1148⟩,⟨Z2241,(R (R Z7446 u16 16) u80 80),Z2241,Z2241⟩,Z3536⟩,⟨⟨Z275,(R (R Z5236 u90 90) u96 96),Z275,Z275⟩,⟨(R u93 Z1496 93),Z6432,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7807 u104 104) u116 116),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3793⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R Z5646 u63 63) u90 90) u127 127),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u103 Z1797 103),Z6636,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u49 Z2682 49),Z4162⟩,⟨⟨(R Z745 u16 16),Z6046,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z2015 103),(R Z7110 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u109 (R u93 Z3150 93) 109),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4965 u63 63) u76 76) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1197,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1197,Z1197⟩,⟨(R u124 Z2274 124),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3594⟩,⟨⟨Z296,Z5426,Z296,Z296⟩,⟨Z1553,Z6474,Z1553,Z1553⟩,(R u113 Z2508 113),Z3861⟩,⟨⟨Z478,(R (R (R Z5737 u63 63) u96 96) u127 127),Z478,Z478⟩,⟨Z1828,(R (R Z6749 u16 16) u80 80),Z1828,Z1828⟩,(R u120 Z2776 120),Z4330⟩,⟨⟨(R Z907 u20 20),Z6086,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u45 Z2084 45),Z7237,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3337,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5046 u63 63) u76 76) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1239 84),Z6350,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2316 109),(R Z7506 u116 116),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3644⟩,⟨⟨(R u103 Z333 103),(R (R Z5498 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2529 49),Z3994⟩,⟨⟨Z551,(R (R Z5856 u63 63) u127 127),Z551,Z551⟩,⟨Z1859,(R Z6850 u116 116),Z1859,Z1859⟩,(R u120 (R (R Z2891 u104 104) u116 116) 120),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R u92 (R u84 Z1023 84) 92),(R Z6140 u104 104),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨(R Z2162 u46 46),(R Z7370 u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3395,Z4758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z6152,Z1042,Z1042⟩,⟨Z2176,(R (R Z7401 u16 16) u80 80),Z2176,Z2176⟩,Z3439⟩,⟨⟨(R Z164 u20 20),(R Z5102 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1299 93),Z6364,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2321 109),Z7532,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3672⟩,⟨⟨(R u103 Z341 103),(R Z5527 u91 91),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2554 113),Z4016⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z5956,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6889,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u113 Z2927 113),(R Z4452 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4827 u90 90) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,Z6224,Z1117,Z1117⟩,⟨Z2199,(R (R Z7425 u16 16) u80 80),Z2199,Z2199⟩,Z3495⟩,⟨⟨(R u65 Z233 65),Z5172,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6404,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2395 45),Z7687,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3741⟩,⟨⟨Z372,(R (R (R (R Z5607 u63 63) u90 90) u96 96) u127 127),Z372,Z372⟩,⟨Z1759,(R Z6604 u104 104),Z1759,Z1759⟩,(R u113 Z2613 113),(R Z4094 u76 76)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6008 u116 116),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1950 u46 46),(R (R Z7078 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u124 Z3028 124),(R (R (R Z4552 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4888 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1158,Z6284,Z1158,Z1158⟩,⟨Z2249,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2249,Z2249⟩,Z3547⟩,⟨⟨Z284,(R Z5258 u96 96),Z284,Z284⟩,⟨(R u29 Z1502 29),Z6454,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R Z2484 u80 80),Z3800⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5692 u63 63) u91 91) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1815,(R Z6656 u116 116),Z1815,Z1815⟩,(R u62 Z2742 62),(R Z4206 u91 91)⟩,⟨⟨(R Z773 u80 80),Z6064,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7190 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z4669 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4986 u76 76) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1204,(R (R Z6330 u16 16) u80 80),Z1204,Z1204⟩,⟨(R u124 Z2285 124),(R (R Z7480 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3616⟩,⟨⟨Z303,(R Z5444 u91 91),Z303,Z303⟩,⟨(R u29 Z1565 29),Z6484,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2515 113),Z3875⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5769,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1833,(R (R Z6784 u16 16) u80 80),Z1833,Z1833⟩,(R (R Z2810 u39 39) u56 56),Z4350⟩,⟨⟨Z954,Z6106,Z954,Z954⟩,⟨(R u109 Z2122 109),Z7308,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3357,(R Z4737 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4801 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z6162,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2182,(R (R (R Z7405 u16 16) u80 80) u116 116),Z2182,Z2182⟩,Z3455⟩,⟨⟨(R u84 Z173 84),(R Z5122 u90 90),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1327,Z6376,Z1327,Z1327⟩,⟨(R u109 Z2325 109),(R Z7554 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3689⟩,⟨⟨(R u103 Z346 103),Z5545,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1733,Z6574,Z1733,Z1733⟩,(R u113 Z2558 113),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨Z574,(R (R Z5972 u16 16) u80 80),Z574,Z574⟩,⟨(R u109 Z1906 109),(R (R Z6934 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2946,(R (R Z4471 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4848 u63 63) u91 91) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,Z6246,Z1140,Z1140⟩,⟨Z2220,(R (R Z7429 u16 16) u80 80),Z2220,Z2220⟩,Z3501⟩,⟨⟨Z256,(R (R Z5186 u63 63) u127 127),Z256,Z256⟩,⟨(R u93 Z1487 93),(R Z6418 u104 104),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R Z7748 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3760⟩,⟨⟨(R Z379 u16 16),(R (R (R Z5616 u63 63) u90 90) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1763,(R Z6612 u104 104),Z1763,Z1763⟩,(R u113 Z2617 113),(R (R (R Z4120 u63 63) u76 76) u127 127)⟩,⟨⟨Z714,Z6016,Z714,Z714⟩,⟨Z1969,Z7085,Z1969,Z1969⟩,(R u124 (R u92 Z3082 92) 124),Z4568⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4914 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,(R (R Z6300 u16 16) u80 80),Z1170,Z1170⟩,⟨Z2257,(R (R Z7460 u16 16) u80 80),Z2257,Z2257⟩,Z3569⟩,⟨⟨Z288,(R (R Z5284 u63 63) u127 127),Z288,Z288⟩,⟨(R u29 Z1506 29),(R Z6462 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2490 49),Z3821⟩,⟨⟨Z455,(R Z5708 u96 96),Z455,Z455⟩,⟨Z1821,Z6680,Z1821,Z1821⟩,(R u62 Z2754 62),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6072 u104 104),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R (R Z7196 u16 16) u80 80) u116 116),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3317,Z4676⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5011 u63 63) u76 76) u96 96) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z6340 u16 16) u80 80),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u45 Z2305 45),(R (R Z7486 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3620⟩,⟨⟨(R Z323 u39 39),(R (R (R Z5463 u63 63) u96 96) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6536,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2522,Z3879⟩,⟨⟨Z512,Z5797,Z512,Z512⟩,⟨Z1837,(R (R Z6792 u16 16) u80 80),Z1837,Z1837⟩,(R u103 Z2829 103),(R Z4374 u91 91)⟩,⟨⟨(R Z960 u20 20),Z6118,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2150,Z7317,Z2150,Z2150⟩,Z3375,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z6188,Z1095,Z1095⟩,⟨Z2186,(R (R Z7410 u16 16) u80 80),Z2186,Z2186⟩,Z3462⟩,⟨⟨Z180,(R Z5141 u96 96),Z180,Z180⟩,⟨Z1380,Z6384,Z1380,Z1380⟩,⟨(R u109 Z2357 109),(R Z7644 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3712⟩,⟨⟨Z356,Z5566,Z356,Z356⟩,⟨Z1749,Z6582,Z1749,Z1749⟩,(R u49 Z2577 49),(R Z4062 u76 76)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5982,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1927,(R Z6974 u104 104),Z1927,Z1927⟩,(R u62 Z2965 62),(R (R (R Z4511 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4854 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,Z6258,Z1145,Z1145⟩,⟨Z2236,(R (R Z7433 u16 16) u80 80),Z2236,Z2236⟩,Z3528⟩,⟨⟨Z267,(R (R Z5221 u63 63) u127 127),Z267,Z267⟩,⟨(R u93 Z1491 93),(R Z6426 u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u46 46),(R Z7776 u116 116),(R Z2456 u46 46),(R Z2456 u46 46)⟩,Z3764⟩,⟨⟨(R Z400 u80 80),(R Z5633 u90 90),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1789,(R Z6624 u104 104),Z1789,Z1789⟩,(R (R Z2652 u20 20) u60 60),(R Z4138 u90 90)⟩,⟨⟨(R Z721 u80 80),Z6038,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1974 u104 104),Z7092,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u124 (R u92 Z3094 92) 124),Z4594⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4932 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1193,(R (R Z6310 u16 16) u80 80),Z1193,Z1193⟩,⟨(R Z2268 u60 60),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3589⟩,⟨⟨Z293,(R (R Z5306 u63 63) u127 127),Z293,Z293⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6469 u116 116),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2505 49),Z3847⟩,⟨⟨Z471,(R Z5720 u96 96),Z471,Z471⟩,⟨Z1825,Z6719,Z1825,Z1825⟩,Z2770,(R Z4322 u91 91)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6080 u116 116),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2048,(R (R Z7201 u16 16) u80 80),Z2048,Z2048⟩,Z3327,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5037 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1233 84),(R (R Z6345 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u109 Z2313 109),Z7502,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3639⟩,⟨⟨(R u103 Z330 103),(R (R Z5480 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1631 u16 16) u28 28),Z6544,(R (R Z1631 u16 16) u28 28),(R (R Z1631 u16 16) u28 28)⟩,(R u49 Z2526 49),Z3990⟩,⟨⟨Z522,Z5838,Z522,Z522⟩,⟨Z1846,(R Z6842 u116 116),Z1846,Z1846⟩,(R u120 Z2881 120),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u84 Z1018 84),Z6134,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2157 u46 46),Z7355,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3388,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4819,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,(R Z6202 u104 104),Z1111,Z1111⟩,⟨Z2192,(R (R Z7419 u16 16) u80 80),Z2192,Z2192⟩,Z3488⟩,⟨⟨(R u1 Z195 1),Z5151,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),Z6392,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),(R (R Z7661 u104 104) u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3729⟩,⟨⟨Z363,(R (R Z5580 u63 63) u127 127),Z363,Z363⟩,⟨Z1754,Z6590,Z1754,Z1754⟩,(R u49 Z2588 49),(R Z4082 u76 76)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5996,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1943,(R (R Z7069 u16 16) u80 80),Z1943,Z1943⟩,(R (R Z2997 u90 90) u126 126),(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,Z6266,Z1149,Z1149⟩,⟨Z2242,(R (R (R Z7447 u16 16) u80 80) u116 116),Z2242,Z2242⟩,Z3540⟩,⟨⟨Z276,(R Z5241 u90 90),Z276,Z276⟩,⟨(R u93 Z1497 93),Z6434,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2461 u16 16) u46 46),Z3794⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R (R Z5662 u63 63) u91 91) u96 96) u127 127),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1799,Z6638,Z1799,Z1799⟩,(R Z2705 u61 61),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R Z747 u16 16),Z6048,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z2016 103),(R Z7129 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4974 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1198,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1198,Z1198⟩,⟨(R u124 Z2276 124),(R (R Z7472 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3595⟩,⟨⟨Z297,(R (R Z5430 u63 63) u127 127),Z297,Z297⟩,⟨(R u29 Z1554 29),Z6476,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2510 113),Z3866⟩,⟨⟨Z492,(R (R (R Z5742 u63 63) u96 96) u127 127),Z492,Z492⟩,⟨Z1829,Z6770,Z1829,Z1829⟩,Z2779,Z4332⟩,⟨⟨(R u84 Z921 84),Z6088,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u109 Z2110 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3339,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5050 u63 63) u76 76) u127 127),Z141,Z141⟩,⟨(R u120 (R u84 Z1240 84) 120),Z6352,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u109 Z2317 109),Z7509,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3645⟩,⟨⟨Z334,(R (R Z5502 u63 63) u127 127),Z334,Z334⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6552,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2530 49),(R Z3998 u90 90)⟩,⟨⟨Z556,Z5906,Z556,Z556⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6856 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u120 (R (R Z2892 u104 104) u116 116) 120),(R Z4430 u90 90)⟩,⟨⟨(R u92 (R u84 Z1026 84) 92),Z6142,(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z2164,(R (R Z7371 u104 104) u116 116),Z2164,Z2164⟩,Z3397,Z4761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4777,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z6154,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2177,(R (R Z7402 u16 16) u80 80),Z2177,Z2177⟩,Z3451⟩,⟨⟨(R Z165 u20 20),Z5110,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1304 u90 90) u91 91),Z6366,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u109 Z2322 109),(R Z7533 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3675⟩,⟨⟨Z343,(R (R (R Z5531 u63 63) u91 91) u127 127),Z343,Z343⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6562,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2555 113),Z4022⟩,⟨⟨(R (R Z563 u76 76) u91 91),Z5958,(R (R Z563 u76 76) u91 91),(R (R Z563 u76 76) u91 91)⟩,⟨(R u45 Z1879 45),(R (R Z6902 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2933 113),(R (R (R Z4466 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z4831 u90 90),Z35,Z35⟩,⟨Z1119,(R (R Z6234 u16 16) u80 80),Z1119,Z1119⟩,⟨Z2209,(R (R (R Z7426 u16 16) u80 80) u104 104),Z2209,Z2209⟩,Z3496⟩,⟨⟨Z244,Z5173,Z244,Z244⟩,⟨(R u93 Z1484 93),Z6410,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7741 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3756⟩,⟨⟨(R Z374 u16 16),(R Z5608 u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1760,(R (R Z6606 u104 104) u116 116),Z1760,Z1760⟩,(R u113 Z2614 113),(R Z4104 u76 76)⟩,⟨⟨Z671,Z6010,Z671,Z671⟩,⟨Z1957,(R (R Z7080 u16 16) u80 80),Z1957,Z1957⟩,(R u124 Z3033 124),Z4554⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4893 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1160,(R (R Z6294 u16 16) u80 80),Z1160,Z1160⟩,⟨Z2251,(R (R Z7454 u16 16) u80 80),Z2251,Z2251⟩,Z3563⟩,⟨⟨Z285,(R Z5261 u96 96),Z285,Z285⟩,⟨(R u29 Z1503 29),Z6456,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2485 u80 80) u104 104),Z3808⟩,⟨⟨(R u65 Z441 65),(R Z5693 u91 91),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1818,(R Z6660 u116 116),Z1818,Z1818⟩,(R u62 Z2743 62),Z4214⟩,⟨⟨(R Z774 u80 80),Z6066,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7192 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3264,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z4990 u63 63) u76 76) u90 90) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1209,(R (R Z6332 u16 16) u80 80),Z1209,Z1209⟩,⟨(R Z2290 u76 76),(R (R Z7481 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3617⟩,⟨⟨Z308,(R Z5448 u91 91),Z308,Z308⟩,⟨(R u29 Z1567 29),Z6486,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2517 113),Z3876⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5773 u63 63) u127 127),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1834,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1834,Z1834⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z957 u20 20),(R (R Z6110 u16 16) u80 80),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z2128 109),Z7310,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3359,(R (R Z4738 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4803,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z6170,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2183,(R (R Z7406 u16 16) u80 80),Z2183,Z2183⟩,Z3456⟩,⟨⟨Z174,(R (R (R Z5126 u63 63) u90 90) u127 127),Z174,Z174⟩,⟨(R Z1330 u28 28),(R Z6378 u116 116),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2326 109),(R Z7555 u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3691⟩,⟨⟨Z347,Z5546,Z347,Z347⟩,⟨Z1735,Z6576,Z1735,Z1735⟩,(R Z2574 u116 116),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z580,Z5974,Z580,Z580⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u62 Z2952 62),(R Z4474 u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4849 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,Z6248,Z1142,Z1142⟩,⟨Z2224,(R (R Z7430 u16 16) u80 80),Z2224,Z2224⟩,Z3505⟩,⟨⟨Z261,(R Z5211 u96 96),Z261,Z261⟩,⟨(R u93 Z1488 93),(R Z6420 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7769 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3761⟩,⟨⟨Z380,(R Z5620 u90 90),Z380,Z380⟩,⟨Z1765,(R Z6614 u104 104),Z1765,Z1765⟩,(R Z2626 u116 116),Z4130⟩,⟨⟨(R Z718 u80 80),Z6020,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1971 u104 104),Z7086,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 (R u92 Z3085 92) 124),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4915 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1172,(R (R Z6301 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2260,(R (R (R Z7461 u16 16) u80 80) u104 104),Z2260,Z2260⟩,Z3572⟩,⟨⟨Z289,(R (R Z5297 u63 63) u127 127),Z289,Z289⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6464 u104 104),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2491 49),Z3823⟩,⟨⟨Z459,(R Z5711 u96 96),Z459,Z459⟩,⟨Z1822,Z6692,Z1822,Z1822⟩,(R Z2757 u56 56),Z4314⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6074,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2041,(R (R Z7197 u16 16) u80 80),Z2041,Z2041⟩,Z3318,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5014 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1228 84),(R (R Z6341 u16 16) u80 80),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2308 45),(R (R Z7487 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3632⟩,⟨⟨(R Z325 u39 39),Z5464,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1628 u28 28),(R Z6538 u104 104),(R Z1628 u28 28),(R Z1628 u28 28)⟩,(R u49 Z2523 49),Z3881⟩,⟨⟨Z513,(R (R Z5801 u63 63) u127 127),Z513,Z513⟩,⟨Z1838,(R Z6821 u104 104),Z1838,Z1838⟩,(R u120 Z2868 120),(R Z4378 u96 96)⟩,⟨⟨(R u84 Z968 84),Z6122,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2151,(R Z7335 u104 104),Z2151,Z2151⟩,Z3382,(R Z4744 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4812 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1102,Z6194,Z1102,Z1102⟩,⟨Z2187,(R (R Z7411 u16 16) u80 80),Z2187,Z2187⟩,Z3463⟩,⟨⟨(R u84 Z183 84),(R (R (R Z5147 u63 63) u96 96) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1381 u28 28),Z6386,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2359 109),Z7651,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3713⟩,⟨⟨Z357,Z5567,Z357,Z357⟩,⟨Z1750,Z6584,Z1750,Z1750⟩,(R u49 Z2578 49),(R Z4066 u76 76)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5984,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1936,Z7039,Z1936,Z1936⟩,(R Z2970 u60 60),(R (R (R Z4512 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4858 u63 63) u96 96) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,Z6260,Z1146,Z1146⟩,⟨Z2237,(R (R Z7444 u16 16) u80 80),Z2237,Z2237⟩,Z3531⟩,⟨⟨Z270,(R (R Z5234 u63 63) u127 127),Z270,Z270⟩,⟨(R u93 Z1492 93),(R Z6428 u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7797 u104 104) u116 116),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3767⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z5637 u63 63) u90 90) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1791 u39 39),(R Z6630 u116 116),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4146 u96 96)⟩,⟨⟨Z722,(R (R Z6042 u16 16) u80 80),Z722,Z722⟩,⟨Z1975,Z7093,Z1975,Z1975⟩,(R u124 (R u92 Z3097 92) 124),Z4596⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4936 u63 63) u76 76) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1195,(R (R Z6312 u16 16) u80 80),Z1195,Z1195⟩,⟨Z2270,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2270,Z2270⟩,Z3591⟩,⟨⟨Z294,(R Z5418 u90 90),Z294,Z294⟩,⟨(R u93 Z1534 93),(R Z6470 u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2506 113),Z3852⟩,⟨⟨Z472,(R (R (R Z5724 u63 63) u96 96) u127 127),Z472,Z472⟩,⟨Z1826,(R (R Z6733 u16 16) u80 80),Z1826,Z1826⟩,(R u120 Z2772 120),(R Z4326 u96 96)⟩,⟨⟨Z883,Z6082,Z883,Z883⟩,⟨(R (R Z2053 u39 39) u56 56),Z7203,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3328,(R (R Z4705 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5041 u63 63) u76 76) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z6346 u16 16) u80 80),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u109 Z2314 109),Z7503,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3641⟩,⟨⟨Z331,Z5489,Z331,Z331⟩,⟨(R (R Z1632 u16 16) u28 28),(R Z6546 u116 116),(R (R Z1632 u16 16) u28 28),(R (R Z1632 u16 16) u28 28)⟩,(R u49 Z2527 49),Z3991⟩,⟨⟨Z524,(R (R Z5842 u63 63) u127 127),Z524,Z524⟩,⟨Z1848,(R Z6848 u104 104),Z1848,Z1848⟩,(R u120 (R (R Z2887 u104 104) u116 116) 120),(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u92 (R u84 Z1020 84) 92),Z6136,(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨(R Z2158 u46 46),(R Z7362 u104 104),(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3392,(R Z4755 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4820,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z6206,Z1113,Z1113⟩,⟨Z2195,(R (R Z7421 u16 16) u80 80),Z2195,Z2195⟩,Z3489⟩,⟨⟨Z218,(R (R Z5156 u63 63) u127 127),Z218,Z218⟩,⟨(R u29 Z1473 29),Z6394,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R Z7667 u116 116),Z2382,Z2382⟩,Z3733⟩,⟨⟨Z365,(R (R (R (R Z5597 u63 63) u90 90) u91 91) u127 127),Z365,Z365⟩,⟨Z1755,Z6592,Z1755,Z1755⟩,(R u49 Z2590 49),(R Z4084 u76 76)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5998 u104 104),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1945 u46 46),(R (R Z7070 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2999,(R (R (R Z4549 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1151,(R Z6270 u116 116),Z1151,Z1151⟩,⟨Z2243,(R (R Z7448 u16 16) u80 80),Z2243,Z2243⟩,Z3542⟩,⟨⟨Z277,(R (R (R Z5246 u63 63) u90 90) u127 127),Z277,Z277⟩,⟨(R u93 Z1498 93),Z6436,(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2467,Z3795⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R Z5667 u91 91),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1800,Z6640,Z1800,Z1800⟩,(R u113 Z2708 113),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R Z748 u16 16),Z6050,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z2020 103),(R Z7145 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u62 Z3169 62),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4978 u63 63) u76 76) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,(R (R Z6321 u16 16) u80 80),Z1199,Z1199⟩,⟨Z2279,(R (R Z7473 u16 16) u80 80),Z2279,Z2279⟩,Z3613⟩,⟨⟨Z298,(R (R Z5432 u90 90) u96 96),Z298,Z298⟩,⟨(R u29 Z1555 29),Z6478,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2512 113),Z3868⟩,⟨⟨Z503,(R (R (R Z5746 u63 63) u96 96) u127 127),Z503,Z503⟩,⟨Z1830,(R Z6771 u104 104),Z1830,Z1830⟩,(R Z2785 u126 126),Z4334⟩,⟨⟨(R u84 Z922 84),Z6090,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z2115 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3351,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z5062 u96 96),Z152,Z152⟩,⟨(R u120 Z1243 120),Z6354,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u109 Z2318 109),Z7510,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3649⟩,⟨⟨(R u103 Z335 103),(R (R Z5509 u90 90) u91 91),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2531 49),(R Z4002 u91 91)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5942,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1866 u104 104),(R (R Z6857 u104 104) u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u49 Z2895 49),(R Z4434 u90 90)⟩,⟨⟨(R u92 (R u84 Z1029 84) 92),Z6144,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z2170,(R Z7377 u116 116),Z2170,Z2170⟩,Z3399,(R (R Z4767 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21321 ok21321)
