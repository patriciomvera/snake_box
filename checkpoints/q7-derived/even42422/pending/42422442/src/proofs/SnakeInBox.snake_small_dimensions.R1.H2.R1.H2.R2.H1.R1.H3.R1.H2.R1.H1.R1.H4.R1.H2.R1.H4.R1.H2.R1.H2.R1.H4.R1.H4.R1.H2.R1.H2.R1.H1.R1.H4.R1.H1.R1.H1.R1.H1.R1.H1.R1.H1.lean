import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667712540696) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 139651667968076) (lf 57727112241189) (lf 57727112241189)) (lf 114362699792580) (lf 16577880275)) (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524477583) (lf 91270471270436) (lf 97318524477583) (lf 97318524477583)) (lf 123709085556881) (lf 3449251)) (node (node (lf 46732801155093) (lf 1376296) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 114361021104176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510321749) (lf 3539285)) (node (node (lf 1279055281468375052) (lf 7822239241346715402292) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 4228243487) (lf 16443613413) (lf 6715371526736136437776))) (node (node (node (lf 10000375941) (lf 116558433779736) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915957412) (lf 129751768203276) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 44535388872717) (lf 16577880247)) (node (node (lf 25840603766799) (lf 98966650126366) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622125) (lf 107763951239216) (lf 35737416622125) (lf 35737416622125)) (lf 1744981) (lf 3440925)) (node (node (lf 117110136348821) (lf 7896026213243641315372) (lf 117110136348821) (lf 117110136348821)) (lf 1107989974220062870) (lf 8523620447) (lf 3162467)) (node (node (lf 10551960982613777367054) (lf 1474612) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 141300197728433) (lf 16040927463) (lf 7084360451406527102992))) (node (node (node (lf 11208417415) (lf 6641602571436743295004) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 107761669537806) (lf 59926672416805) (lf 59926672416805)) (lf 8707854109071898132676) (lf 140753999134952)) (node (node (lf 783713206178758790) (lf 112160789856286) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318390276241) (lf 130855172161606) (lf 97318390276241) (lf 97318390276241)) (lf 65426781003847) (lf 3326247)) (node (node (lf 100615582834835) (lf 117659287601196) (lf 100615582834835) (lf 100615582834835)) (lf 516139) (lf 1585320401457348688) (lf 3383707)) (node (node (lf 99517145063557) (lf 116560447045686) (lf 99517145063557) (lf 99517145063557)) (lf 125908377247941) (lf 15638241449) (lf 8265060158517142978576))) (node (node (node (lf 13624254603) (lf 9371765730346996776988) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 82473304375316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12322848423588385046542) (lf 1153061708313116862)) (node (node (lf 114910844559501) (lf 7084360464600666636328) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089971177462849682) (lf 96768029491236) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1108003719927611542) (lf 3408193)) (node (node (lf 7895918115861830975622) (lf 105564793733166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094009373) (lf 1990885) (lf 6198808649475800924176)) (node (node (lf 100617059377319) (lf 116561118134336) (lf 100617059377319) (lf 100617059377319)) (lf 1646665) (lf 130307833036972) (lf 7526983234382605828120)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 139652204838996) (lf 7046766631) (lf 7046766631)) (lf 127557309112516) (lf 2007157)) (node (node (lf 112711552868493) (lf 6715371534432717832222) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 1343524) (lf 131403384971407) (lf 131403384971407)) (lf 123159329734800) (lf 3178761)) (node (node (lf 117108257235091) (lf 95669054717996) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691307031) (lf 9445804919216218685488) (lf 3691307031) (lf 3691307031)) (lf 6241820701) (lf 3359067)) (node (node (lf 10478164998020038557708) (lf 7896071253637961613364) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 12953575599) (lf 16443547813) (lf 9371702673355143708688))) (node (node (node (lf 13221666949) (lf 1245208) (lf 13221666949) (lf 13221666949)) (node (lf 3154485291) (lf 9076536751577721241612) (lf 3154485291) (lf 3154485291)) (lf 100344827939109294114947084) (lf 16577781975)) (node (node (lf 87420906365067) (lf 7527091324072197799966) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622097) (lf 127555160834096) (lf 35737416622097) (lf 35737416622097)) (lf 117112149942421) (lf 3359007)) (node (node (lf 7822230220957885309074) (lf 7822284272944942678060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3691421721) (lf 6376054815) (lf 3260777)) (node (node (lf 122056462221454) (lf 7527136373262611120182) (lf 122056462221454) (lf 122056462221454)) (lf 1153027620231151792) (lf 16577847527) (lf 9371756716550672252944))) (node (node (node (lf 2751602695) (lf 95667980976156) (lf 2751602695) (lf 2751602695)) (node (lf 90673421238059478307651620) (lf 127552879132686) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8707854107422429315212) (lf 17181868264)) (node (node (lf 44531361898509) (lf 117658348077086) (lf 44531361898509) (lf 44531361898509)) (node (lf 797232803100295312) (lf 129756331606096) (lf 797232803100295312) (lf 797232803100295312)) (lf 12618104422856248672326) (lf 3506479)) (node (node (lf 118208171548823) (lf 139649520484396) (lf 118208171548823) (lf 118208171548823)) (lf 1548467) (lf 1585337444088905808) (lf 3506559)) (node (node (lf 125906229502117) (lf 117659958689846) (lf 125906229502117) (lf 125906229502117)) (lf 1026932878649892996) (lf 7449976939) (lf 116557896908816))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 91269531746326) (lf 61026184060967) (lf 61026184060967)) (lf 5436448841) (lf 17249067233)) (node (node (lf 114361021636748) (lf 100066832859176) (lf 114361021636748) (lf 114361021636748)) (node (lf 7852171301) (lf 129753378816036) (lf 7852171301) (lf 7852171301)) (lf 761939) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 112161863598126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685058221) (lf 133056612319460) (lf 7822122127965194256400)) (node (node (lf 127005875314855) (lf 9371909865326282195008) (lf 127005875314855) (lf 127005875314855)) (lf 57729796874311) (lf 13503584176538450182190) (lf 6641584554839210524696)))) (node (node (node (node (lf 80273610948740) (lf 9371765728147973521432) (lf 80273610948740) (lf 80273610948740)) (node (lf 401449) (lf 2080894) (lf 401449) (lf 401449)) (lf 15772262603) (lf 16443547829)) (node (node (lf 112711552966797) (lf 6641602572536254922782) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010555477762724118670) (lf 96768163708966) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5839167571) (lf 3391755)) (node (node (lf 86321931657349) (lf 7527082324569524437036) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 114362497499206) (lf 100617327796375) (lf 100617327796375)) (lf 15101304989) (lf 3539291)) (node (node (lf 120956816359564) (lf 7822338320538517733428) (lf 120956816359564) (lf 120956816359564)) (lf 12819292319) (lf 7449944167) (lf 9371720687753653223440))) (node (node (node (lf 122887) (lf 86871887822876) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 107761535320076) (lf 11745452171) (lf 11745452171)) (lf 130305886871693) (lf 140204310323383)) (node (node (lf 96217938927759) (lf 9371765731446508404766) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737416572945) (lf 108864805060676) (lf 35737416572945) (lf 35737416572945)) (lf 134704470204565) (lf 3490079)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (lf 4362510377) (lf 15101321431) (lf 3482023)) (node (node (lf 1351717) (lf 9371810780636921724982) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 16577781927) (lf 100065222246416))) (node (node (node (lf 4899151889) (lf 7896017197248293535772) (lf 4899151889) (lf 4899151889)) (node (lf 130304007577765) (lf 91268994875406) (lf 130304007577765) (lf 130304007577765)) (lf 7449747527) (lf 14093889002892771967038)) (node (node (lf 3288473613) (lf 139648580960286) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1933420) (lf 1466419) (lf 1466419)) (lf 135804116164807) (lf 3178809)) (node (node (lf 100615985488019) (lf 7822239238048180518958) (lf 100615985488019) (lf 100615985488019)) (lf 1466539) (lf 123709958095056) (lf 6198790635077291409424)) (node (node (lf 1026915284316102788) (lf 109964048269376) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 5839069255) (lf 16040943819) (lf 1179664))) (node (node (node (lf 42334217805837) (lf 112160655638556) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122169894) (lf 127553416003606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 5436416017) (lf 141304291655872)) (node (node (lf 14161191059) (lf 105564391079976) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 8560081975002093977638) (lf 134702322573461) (lf 134702322573461)) (lf 1827037) (lf 3391821)) (node (node (lf 204821) (lf 9371900848231422787630) (lf 204821) (lf 204821)) (lf 1564735) (lf 7852630117) (lf 6346391609265000529936)) (node (node (lf 819750800968704134) (lf 139650862661696) (lf 819750800968704134) (lf 819750800968704134)) (lf 5436416069) (lf 131407344877742) (lf 9371702677753190219800)))) (node (node (node (node (lf 303109) (lf 109961363914776) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 90169349013516) (lf 128104984289447) (lf 128104984289447)) (lf 1679437) (lf 2023543)) (node (node (lf 7527046286980976582794) (lf 7084333437505344225310) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715618958) (lf 1359910) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14295916691) (lf 3522833)) (node (node (lf 117108257235077) (lf 9371756731943835041836) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 140753461313646) (lf 855784546461073558) (lf 855784546461073558)) (lf 1008927826794610844) (lf 3473761)) (node (node (lf 1288063580368977934) (lf 7896161325630509187124) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 17114325151) (lf 7449927751) (lf 95667175669776))) (node (node (node (lf 4765048839) (lf 7822176177757792567324) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 82472901722126) (lf 1417261) (lf 1417261)) (lf 130306155323533) (lf 16577896681)) (node (node (lf 711647915559436422) (lf 105563719991326) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751783081) (lf 114362497499206) (lf 106114751783081) (lf 106114751783081)) (lf 1098995421161226388) (lf 3309861)) (node (node (lf 47830836387863) (lf 7896161321232462676012) (lf 47830836387863) (lf 47830836387863)) (lf 1405152774043533336) (lf 14967038111) (lf 3187075)) (node (node (lf 10773348927599102173188) (lf 112162400469046) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 125907840344261) (lf 13282128667113555558440) (lf 105562780467216))) (node (node (node (lf 1138699) (lf 7084369465202851627036) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 114358739402766) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5033746447) (lf 141304358887615)) (node (node (lf 10035389090457605750796) (lf 94569274638376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308936883) (lf 2097280) (lf 16308936883) (lf 16308936883)) (lf 135804116066455) (lf 3473723)) (node (node (lf 118208171532423) (lf 9371765740242601426990) (lf 118208171532423) (lf 118208171532423)) (lf 4362575917) (lf 140752589652176) (lf 83572547584016)) (node (node (lf 30239724216359) (lf 112163071557696) (lf 30239724216359) (lf 30239724216359)) (lf 117661167575174) (lf 130307497500845) (lf 6641530511643681980440))) (node (node (node (lf 95118293049483) (lf 9371900838335818137628) (lf 95118293049483) (lf 95118293049483)) (node (lf 91277957943849737030778894) (lf 96767089967126) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 53331750395921) (lf 3227907)) (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (node (lf 846776247694688404) (lf 9445777892120896274470) (lf 846776247694688404) (lf 846776247694688404)) (lf 1827019) (lf 3408207)) (node (node (lf 10268885140) (lf 1425454) (lf 10268885140) (lf 10268885140)) (lf 8523358271) (lf 15906709733) (lf 7084261372214724771856)) (node (node (lf 1035927981531652230) (lf 116561923440716) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128106595147973) (lf 13651122103080490516530) (lf 94568200896536))))) (node (node (node (node (node (lf 1161938600137375748) (lf 95667712540696) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 3288670247) (lf 117661971955796) (lf 3288670247) (lf 3288670247)) (lf 1044949476249747652) (lf 16577880243)) (node (node (lf 112709673787525) (lf 139648446742556) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403519221927) (lf 96768029491236) (lf 131403519221927) (lf 131403519221927)) (lf 123709085524113) (lf 3482023)) (node (node (lf 46732801187861) (lf 139649252048936) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 9076734929752535203888) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6510321741) (lf 3359063)) (node (node (lf 1279072873654419468) (lf 100067638165556) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 8523341871) (lf 15906676933) (lf 7527028265980833103888))) (node (node (node (lf 11074117765) (lf 9371900836136794882072) (lf 11074117765) (lf 11074117765)) (node (lf 127554691580068) (lf 140746884644876) (lf 127554691580068) (lf 127554691580068)) (lf 59928820162573) (lf 17114783975)) (node (node (lf 2080514063) (lf 98966650126366) (lf 2080514063) (lf 2080514063)) (node (lf 26941189365777) (lf 108863462883376) (lf 26941189365777) (lf 26941189365777)) (lf 12544200348022960848916) (lf 3473693)) (node (node (lf 117110136283269) (lf 100067101294636) (lf 117110136283269) (lf 117110136283269)) (lf 9076653868811560468630) (lf 6510338079) (lf 3342691)) (node (node (lf 105014031999119) (lf 139650057355316) (lf 105014031999119) (lf 105014031999119)) (lf 106115624304816) (lf 16577798375) (lf 7822230214356251344912))) (node (node (node (lf 13355901063) (lf 94568469331996) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 108861181181966) (lf 59926672416781) (lf 59926672416781)) (lf 8117504253868195217548) (lf 17181884660)) (node (node (lf 1187857) (lf 112160789856286) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 135253218738246) (lf 106114751766673) (lf 106114751766673)) (lf 47834326425623) (lf 3391789)) (node (node (lf 118207768879251) (lf 117659287601196) (lf 118207768879251) (lf 118207768879251)) (lf 417835) (lf 1585337444088922204) (lf 3408255)) (node (node (lf 125906229469349) (lf 116560447045686) (lf 125906229469349) (lf 125906229469349)) (lf 117111747289221) (lf 15638012073) (lf 112159850332176))) (node (node (node (lf 11476787339) (lf 7822284264148849655836) (lf 11476787339) (lf 11476787339)) (node (lf 8707709976289488437388) (lf 114359142055956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12322920488879407054862) (lf 1148553160883421374)) (node (node (lf 96766755192972) (lf 98967321215016) (lf 96766755192972) (lf 96766755192972)) (node (lf 1482805) (lf 107763145932836) (lf 1482805) (lf 1482805)) (lf 1108007568553853078) (lf 3473729)) (node (node (lf 7896026205551489900690) (lf 105564793733166) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 12953559221) (lf 1925351) (lf 6420169578360718196752)) (node (node (lf 96218610196615) (lf 9371900858127027437632) (lf 96218610196615) (lf 96218610196615)) (lf 44535120453701) (lf 130307430383788) (lf 7822131139562495524888)))) (node (node (node (node (lf 1138823) (lf 98966247473176) (lf 1138823) (lf 1138823)) (node (lf 57727649128485) (lf 1753174) (lf 57727649128485) (lf 57727649128485)) (lf 1663051) (lf 16443662549)) (node (node (lf 95118293049477) (lf 7084306415907579953182) (lf 95118293049477) (lf 95118293049477)) (node (lf 131404458746023) (lf 127554355527716) (lf 131404458746023) (lf 131404458746023)) (lf 123159329702032) (lf 3211529)) (node (node (lf 99516339626131) (lf 95669054717996) (lf 99516339626131) (lf 99516339626131)) (node (lf 7986405415) (lf 114362363281476) (lf 7986405415) (lf 7986405415)) (lf 6241755165) (lf 3391835)) (node (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (lf 12953575583) (lf 15369543845) (lf 6420241635954756255760))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 6494001588452941152268) (lf 11745468587) (lf 11745468587)) (lf 114912724082885) (lf 16577781943)) (node (node (lf 96216999387275) (lf 7822239229252087496734) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416605737) (lf 129754184122416) (lf 35737416605737) (lf 35737416605737)) (lf 134704470319253) (lf 3408159)) (node (node (lf 7822230218758660702340) (lf 7896071249239915102252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362526761) (lf 1040479) (lf 3309929)) (node (node (lf 122058542669974) (lf 7822284278442500816950) (lf 122058542669974) (lf 122058542669974)) (lf 140750441922736) (lf 16040911047) (lf 7084369458605781860368))) (node (node (node (lf 4899086343) (lf 95667980976156) (lf 4899086343) (lf 4899086343)) (node (lf 95119232770189) (lf 130851414065166) (lf 95119232770189) (lf 95119232770189)) (lf 8707854109071898083468) (lf 70927023792239)) (node (node (lf 3288473615) (lf 9371909846634584522782) (lf 3288473615) (lf 3288473615)) (node (lf 864788446912544912) (lf 134154378182736) (lf 864788446912544912) (lf 864788446912544912)) (lf 12617996332616565440534) (lf 3522863)) (node (node (lf 100615582834823) (lf 98967723868206) (lf 100615582834823) (lf 100615582834823)) (lf 1548459) (lf 141302345490641) (lf 3539327)) (node (node (lf 125906229436549) (lf 1490998) (lf 125906229436549) (lf 125906229436549)) (lf 1026937276696404100) (lf 16040960235) (lf 116557896908816))) (node (node (node (lf 24740957921293) (lf 9371810766343270563868) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060943) (lf 96767089967126) (lf 61026184060943) (lf 61026184060943)) (lf 6510223437) (lf 17249067201)) (node (node (lf 10109185075051545919507) (lf 100066832859176) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 93091568025196665124454420) (lf 7231916401692590342182) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 761931) (lf 3195205)) (node (node (lf 1253401) (lf 112161863598126) (lf 1253401) (lf 1253401)) (lf 12685058205) (lf 7852597349) (lf 85771570872336)) (node (node (lf 100617059360903) (lf 123158187999296) (lf 100617059360903) (lf 100617059360903)) (lf 5436416071) (lf 140203773485231) (lf 6715371531134182948888)))) (node (node (node (node (lf 1089541) (lf 7527136356769936703512) (lf 1089541) (lf 1089541)) (node (lf 860201) (lf 78074720927756) (lf 860201) (lf 860201)) (lf 13758980235) (lf 16443416757)) (node (node (lf 6346382602072256233604) (lf 94568603549726) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 107763280150566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5839151123) (lf 3408145)) (node (node (lf 99516339658901) (lf 7896017206044386557996) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 127557308317776) (lf 135801968418967) (lf 135801968418967)) (lf 14832804045) (lf 3318163)) (node (node (lf 120958896808084) (lf 7896125296833490157620) (lf 120958896808084) (lf 120958896808084)) (lf 17114325175) (lf 7986815079) (lf 6641611572038928285712))) (node (node (node (lf 188423) (lf 6346436651858344083484) (lf 188423) (lf 188423)) (node (lf 15772016811) (lf 114358605185036) (lf 15772016811) (lf 15772016811)) (lf 121510062301381) (lf 140204310192311)) (node (node (lf 96217938911371) (lf 7527136360068471586846) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318524526761) (lf 114362363281476) (lf 97318524526761) (lf 97318524526761)) (lf 1098999269653364932) (lf 3522847)) (node (node (lf 17044108140563) (lf 112161729380396) (lf 17044108140563) (lf 17044108140563)) (lf 4362510361) (lf 17114603743) (lf 3539315)) (node (node (lf 29140078370853) (lf 109963377180726) (lf 29140078370853) (lf 29140078370853)) (lf 11953940561512800755716) (lf 15503777959) (lf 100065222246416))) (node (node (node (lf 4899282961) (lf 98966515908636) (lf 4899282961) (lf 4899282961)) (node (lf 103915460010125) (lf 96766553096206) (lf 103915460010125) (lf 103915460010125)) (lf 5436399631) (lf 14093884494345342271550)) (node (node (lf 5435957261) (lf 6641602578033813061672) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 1949806) (lf 3691421747) (lf 3691421747)) (lf 118211661586583) (lf 3277113)) (node (node (lf 118208171532435) (lf 7896026214343152943150) (lf 118208171532435) (lf 118208171532435)) (lf 104466222563498) (lf 140752589668572) (lf 6641512492847125954576)) (node (node (lf 1026919682362613892) (lf 7822338327135587500096) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 127008023060679) (lf 16040943787) (lf 139647641436176))) (node (node (node (lf 86321394720907) (lf 7896161312436369653788) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957880799342247591950) (lf 134150485868566) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 6510223377) (lf 3162371)) (node (node (lf 12013723795) (lf 9371810772940340330536) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 107763280150566) (lf 103915996881045) (lf 103915996881045)) (lf 1810643) (lf 3457357)) (node (node (lf 10268885140) (lf 117659421818926) (lf 10268885140) (lf 10268885140)) (lf 4362592311) (lf 7315693605) (lf 6420178585559972954128)) (node (node (lf 1035927981531660455) (lf 112163608428616) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7047028805) (lf 139654017663150) (lf 6641602569237720039448)))) (node (node (node (node (lf 565253) (lf 112160387203096) (lf 565253) (lf 565253)) (node (lf 128104984289445) (lf 96766418878476) (lf 128104984289445) (lf 128104984289445)) (lf 42336231399437) (lf 69826975031351)) (node (node (lf 7527046286980775231620) (lf 95668115193886) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959233624260750) (lf 127554489745446) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309215443) (lf 3522835)) (node (node (lf 117110136316053) (lf 7084369473998944649260) (lf 117110136316053) (lf 117110136316053)) (lf 1107989974220161190) (lf 1826911) (lf 3490145)) (node (node (lf 1288081172555022350) (lf 9371900851529957670964) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 1581121) (lf 7986798663) (lf 95667175669776))) (node (node (node (lf 10134610055) (lf 7895963154052764991516) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131661) (lf 90169483231246) (lf 26941055131661) (lf 26941055131661)) (lf 130306960629957) (lf 17249001705)) (node (node (lf 783705509597364358) (lf 9371810767442782191646) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524493969) (lf 1622086) (lf 97318524493969) (lf 97318524493969)) (lf 9003002017000365523092) (lf 3326245)) (node (node (lf 47832447000599) (lf 116559775957036) (lf 47832447000599) (lf 47832447000599)) (lf 1405158271735889944) (lf 17114587295) (lf 3219847)) (node (node (lf 99517413531813) (lf 112162400469046) (lf 99517413531813) (lf 99517413531813)) (lf 112713432342661) (lf 15638257865) (lf 9371810759746200797200))) (node (node (node (lf 9814001136676590682123) (lf 7822239228152575868956) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 8707709976289488486564) (lf 127552879132686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449698319) (lf 1153061708850118878)) (node (node (lf 97316511015053) (lf 95668786282536) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 140753461313646) (lf 12282388627) (lf 12282388627)) (lf 1108007568553951430) (lf 3522875)) (node (node (lf 118209782210711) (lf 7527136368864564609070) (lf 118209782210711) (lf 118209782210711)) (lf 4362575901) (lf 1594336947366314084) (lf 83572547584016)) (node (node (lf 10847144912193109426215) (lf 9371864829330008408128) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 126457260597382) (lf 130307833233612) (lf 7526974227183351070744))) (node (node (node (lf 112710479093899) (lf 117658213859356) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524510375) (lf 108861718052886) (lf 97318524510375) (lf 97318524510375)) (lf 53331750363153) (lf 3285391)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319574692) (lf 107763951239216) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1728715) (lf 3457359)) (node (node (lf 1253526) (lf 139649654702126) (lf 1253526) (lf 1253526)) (lf 4228309039) (lf 16443580645) (lf 86871082516496)) (node (node (lf 1384489) (lf 117661435084876) (lf 1384489) (lf 1384489)) (lf 128107132035271) (lf 16577896691) (lf 94568200896536))))) (node (node (node (node (node (lf 1106053) (lf 6715425574329711493144) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 1736788) (lf 57727649128487) (lf 57727649128487)) (lf 127556839325892) (lf 16309182643)) (node (node (lf 95118293082253) (lf 6346436652957855711262) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221903) (lf 108862657576996) (lf 131403519221903) (lf 131403519221903)) (lf 123159329734856) (lf 3514795)) (node (node (lf 86321931657363) (lf 139649252048936) (lf 86321931657363) (lf 86321931657363)) (node (lf 1499191) (lf 127555160834096) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 3424599)) (node (node (lf 1279072875734867988) (lf 9371765743541136310324) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 8523341855) (lf 15906676901) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (node (lf 127555161366694) (lf 90169349013516) (lf 127555161366694) (lf 127555161366694)) (lf 59928551661581) (lf 17114783959)) (node (node (lf 3154255887) (lf 9371756724247253647390) (lf 3154255887) (lf 3154255887)) (node (lf 35737416622121) (lf 114361021104176) (lf 35737416622121) (lf 35737416622121)) (lf 12544308438262509879316) (lf 3490077)) (node (node (lf 6641530511650192507012) (lf 9371765739143089799212) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362526773) (lf 778327) (lf 3178857)) (node (node (lf 122606218043535) (lf 139650057355316) (lf 122606218043535) (lf 122606218043535)) (lf 1153027620231151792) (lf 15638257863) (lf 98965710602256))) (node (node (node (lf 13356032135) (lf 94568469331996) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 114358739402766) (lf 59926403915789) (lf 59926403915789)) (lf 8707800064226900869260) (lf 16510779624)) (node (node (lf 1140973581) (lf 116558836432926) (lf 1140973581) (lf 1140973581)) (node (lf 106114751733905) (lf 1704016) (lf 106114751733905) (lf 106114751733905)) (lf 65426781003799) (lf 3359023)) (node (node (lf 87421443301511) (lf 1409068) (lf 87421443301511) (lf 87421443301511)) (lf 1414164371881738282) (lf 12987084341976450695248) (lf 3441023)) (node (node (lf 125905424130181) (lf 9371900852629469298742) (lf 125905424130181) (lf 125905424130181)) (lf 1026937276964864197) (lf 1049465172316979368) (lf 112159850332176))) (node (node (node (lf 13624270987) (lf 7896071240443822080028) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1212436) (lf 1433647) (lf 1433647)) (lf 12322920488879407022094) (lf 2105473)) (node (node (lf 114358941237388) (lf 98967321215016) (lf 114358941237388) (lf 114358941237388)) (node (lf 3557187621) (lf 108862657576996) (lf 3557187621) (lf 3557187621)) (lf 9076798001593970114710) (lf 3506497)) (node (node (lf 7896026202252887867526) (lf 9371810776238875213870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953559213) (lf 1990887) (lf 6641530507245635469328)) (node (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (lf 57729259987013) (lf 1957999) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 7084369463003828371480) (lf 1204359) (lf 1204359)) (node (lf 335909) (lf 139652339056726) (lf 335909) (lf 335909)) (lf 630859) (lf 16443662517)) (node (node (lf 112710479093893) (lf 92369580261406) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403384938639) (lf 129753378816036) (lf 131403384938639) (lf 131403384938639)) (lf 1008921229187940496) (lf 3293449)) (node (node (lf 117108525670547) (lf 6715425585324827770924) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258007) (lf 127556503011396) (lf 65424633258007) (lf 65424633258007)) (lf 15101305045) (lf 3473755)) (node (node (lf 121506572181645) (lf 105565196386356) (lf 121506572181645) (lf 121506572181645)) (lf 17114341567) (lf 9003074085041038983332) (lf 6715389541134645952528))) (node (node (node (lf 882795696851353733) (lf 139648178307096) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611234443) (lf 7674638245168773726220) (lf 11611234443) (lf 11611234443)) (lf 114912724082829) (lf 16577650871)) (node (node (lf 87420906365063) (lf 100066161770526) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 130853695766576) (lf 26941055115281) (lf 26941055115281)) (lf 134705007206597) (lf 3440927)) (node (node (lf 7822230220957683957892) (lf 105564659515436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362526745) (lf 778271) (lf 3342697)) (node (node (lf 122058542669966) (lf 105565330604086) (lf 122058542669966) (lf 122058542669966)) (lf 140750441906352) (lf 16040911015) (lf 7527091316375616405520))) (node (node (node (lf 1677860869) (lf 6715425576528734748700) (lf 1677860869) (lf 1677860869)) (node (lf 130303739125925) (lf 140747018862606) (lf 130303739125925) (lf 130303739125925)) (lf 5436432455) (lf 14093889002893308969054)) (node (node (lf 5435957263) (lf 1294366) (lf 5435957263) (lf 5435957263)) (node (lf 864788446912512144) (lf 140751448047696) (lf 864788446912512144) (lf 864788446912512144)) (lf 12618104422856248672278) (lf 3424565)) (node (node (lf 118207768879239) (lf 98967723868206) (lf 118207768879239) (lf 118207768879239)) (lf 1564851) (lf 141302345474257) (lf 5756068777307456864272)) (node (node (lf 810742502202318980) (lf 139650191573046) (lf 810742502202318980) (lf 810742502202318980)) (lf 1026937276964839556) (lf 15906726091) (lf 117657408552976))) (node (node (node (lf 42333143965709) (lf 109961632350236) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 108861718052886) (lf 61026049777679) (lf 61026049777679)) (lf 5436448785) (lf 141304358772929)) (node (node (lf 10134659219) (lf 7527136365566029725736) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 7674638259462424887334) (lf 99517816152213) (lf 99517816152213)) (lf 680011) (lf 3293509)) (node (node (lf 1677910037) (lf 7896161322331974303790) (lf 1677910037) (lf 1677910037)) (lf 12684992669) (lf 7047258181) (lf 85771570872336)) (node (node (lf 127005875364007) (lf 1572928) (lf 127005875364007) (lf 127005875364007)) (lf 7047028807) (lf 140203773452463) (lf 7084306412609045069848)))) (node (node (node (node (lf 106501) (lf 105563317338136) (lf 106501) (lf 106501)) (node (lf 97318121824421) (lf 8781289767206029213708) (lf 97318121824421) (lf 97318121824421)) (lf 15772246155) (lf 134705544077493)) (node (node (lf 7526974222789667537028) (lf 94568603549726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781442908838841073806) (lf 108862791794726) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14430150867) (lf 3457297)) (node (node (lf 117108525703317) (lf 98967589650476) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 129756331606096) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3375457)) (node (node (lf 120958896808076) (lf 112162266251316) (lf 120958896808076) (lf 120958896808076)) (lf 12819226783) (lf 7047274567) (lf 7084333429808762830864))) (node (node (node (lf 319495) (lf 7084306414808068325404) (lf 319495) (lf 319495)) (node (lf 15771984011) (lf 129751768203276) (lf 15771984011) (lf 15771984011)) (lf 130306155323589) (lf 9372058511608756486326)) (node (node (lf 96217938911367) (lf 7896071241543333707806) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 1605700) (lf 106114751783085) (lf 106114751783085)) (lf 990909030104334484) (lf 3178789)) (node (node (lf 17044108140551) (lf 112161729380396) (lf 17044108140551) (lf 17044108140551)) (lf 3557105689) (lf 15101321375) (lf 3252619)) (node (node (lf 10773348927599370633253) (lf 7822338321638029361206) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 11953940565910847266820) (lf 1908841) (lf 9371765723749927010320))) (node (node (node (lf 4899282969) (lf 98966515908636) (lf 4899282969) (lf 4899282969)) (node (lf 130304812884133) (lf 107761669537806) (lf 130304812884133) (lf 130304812884133)) (lf 7449747471) (lf 141304358953199)) (node (node (lf 44533509398541) (lf 7527046293573482151976) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 1998964) (lf 12282405043) (lf 12282405043)) (lf 135804116164759) (lf 3359035)) (node (node (lf 118209782145171) (lf 100067235512366) (lf 118209782145171) (lf 118209782145171)) (lf 1548349) (lf 1153045214564942032) (lf 7526956208386795044880)) (node (node (lf 1026919682631049348) (lf 7896125303430559924288) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 118210990497927) (lf 1071986469458493610) (lf 139647641436176))) (node (node (node (lf 95117487743115) (lf 116558702215196) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169870) (lf 140747555733526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53331750395977) (lf 3187075)) (node (node (lf 14161207443) (lf 109962437656616) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 8560226090190170095654) (lf 134702859460757) (lf 134702859460757)) (lf 1810635) (lf 3539277)) (node (node (lf 10268885140) (lf 117659421818926) (lf 10268885140) (lf 10268885140)) (lf 4362592303) (lf 7852564517) (lf 6641539514444890226704)) (node (node (lf 1035923583082487942) (lf 1638472) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7047094345) (lf 139654017630382) (lf 6715389545532692463640)))) (node (node (node (node (lf 2483134469) (lf 112160387203096) (lf 2483134469) (lf 2483134469)) (node (lf 96768366002340) (lf 114358605185036) (lf 96768366002340) (lf 96768366002340)) (lf 59928551710733) (lf 17114783987)) (node (node (lf 7527046286980976582788) (lf 95668115193886) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1450033) (lf 130853024677926) (lf 1450033) (lf 1450033)) (lf 14430134419) (lf 3375389)) (node (node (lf 99516339626117) (lf 7527091331768779194412) (lf 99516339626117) (lf 99516339626117)) (lf 1107989974220161174) (lf 6510338135) (lf 3514795)) (node (node (lf 1288081174635470870) (lf 117659824472116) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 11806492703664705601584) (lf 7986798631) (lf 9371729694952907980816))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 91268994875406) (lf 59926403964965) (lf 59926403964965)) (lf 121509793800333) (lf 17248985321)) (node (node (lf 783713206245908618) (lf 7527172388865490616350) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 106114751783057) (lf 127556637229126) (lf 106114751783057) (lf 106114751783057)) (lf 1098999269653250196) (lf 3162407)) (node (node (lf 47832447049751) (lf 116559775957036) (lf 47832447049751) (lf 47832447049751)) (lf 516157) (lf 1843297) (lf 3416479)) (node (node (lf 95119098552453) (lf 9371864823832450269238) (lf 95119098552453) (lf 95119098552453)) (lf 125908377215173) (lf 15638257833) (lf 109960827043856))) (node (node (node (lf 9597722763) (lf 7896026204447548293148) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 130851414065166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7449665551) (lf 1153061708850118846)) (node (node (lf 114908697059469) (lf 95668786282536) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308953267) (lf 140753998184566) (lf 16308953267) (lf 16308953267)) (lf 999917328870719638) (lf 3350935)) (node (node (lf 118209782145159) (lf 7822284274044454305838) (lf 118209782145159) (lf 118209782145159)) (lf 4094074925) (lf 1892581) (lf 9371630615761105649680)) (node (node (lf 10847144907794660253702) (lf 7896161332227578953792) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1035945575462789254) (lf 130307833233580) (lf 85772107743256))) (node (node (node (lf 112711552835723) (lf 117658213859356) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524510351) (lf 114359276273686) (lf 97318524510351) (lf 97318524510351)) (lf 123709085556937) (lf 3293443)) (node (node (lf 29139004497941) (lf 117659019165736) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098981675319574676) (lf 7674737344151785357360) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 122060556353738) (lf 3539279)) (node (node (lf 1253524) (lf 139649654702126) (lf 1253524) (lf 1253524)) (lf 4228309023) (lf 15638241477) (lf 86871082516496)) (node (node (lf 26940786663461) (lf 1671244) (lf 26940786663461) (lf 26940786663461)) (lf 128107132035269) (lf 16443662547) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 1138821) (lf 7084360455804573614104) (lf 1138821) (lf 1138821)) (node (lf 335911) (lf 139652204838996) (lf 335911) (lf 335911)) (lf 127557309112518) (lf 1108019665060905138)) (node (node (lf 112710479126669) (lf 6420223629252828135454) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218744414351) (lf 114360215797796) (lf 96218744414351) (lf 96218744414351)) (lf 114912656949392) (lf 3547567)) (node (node (lf 99516071190675) (lf 7084333445201925619756) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405351) (lf 135251742343216) (lf 3691405351) (lf 3691405351)) (lf 6241820749) (lf 3490135)) (node (node (lf 1279072875734867980) (lf 7822284277342989189172) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 12953575607) (lf 16443547845) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (node (lf 127555161366692) (lf 8781388846397831544844) (lf 127555161366692) (lf 127555161366692)) (lf 100344237589254090412032012) (lf 17114783927)) (node (node (lf 3154370575) (lf 7084369466302363254814) (lf 3154370575) (lf 3154370575)) (node (lf 26941189333009) (lf 1441840) (lf 26941189333009) (lf 26941189333009)) (lf 134704470319301) (lf 3522845)) (node (node (lf 7822122132367603810436) (lf 7527136367765052981292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691421737) (lf 8523604055) (lf 3211625)) (node (node (lf 104464276177038) (lf 7379562420672666271798) (lf 104464276177038) (lf 104464276177038)) (lf 140750441922748) (lf 15638257831) (lf 98965710602256))) (node (node (node (lf 1677860871) (lf 9371720694350722990108) (lf 1677860871) (lf 1677860871)) (node (lf 90671650296583557193433100) (lf 1163278) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8707854109071898132620) (lf 17181884648)) (node (node (lf 26939175854093) (lf 117658348077086) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446912544936) (lf 127557308317776) (lf 864788446912544936) (lf 864788446912544936)) (lf 65426780905495) (lf 3457327)) (node (node (lf 100615985504407) (lf 139649520484396) (lf 100615985504407) (lf 100615985504407)) (lf 1564861) (lf 1585337444088922192) (lf 3473791)) (node (node (lf 99517413499013) (lf 117659958689846) (lf 99517413499013) (lf 99517413499013)) (lf 954875284611965060) (lf 1925227) (lf 9371864802941729341456))) (node (node (node (lf 909820592747806859) (lf 105563585773596) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189316623) (lf 140747421515796) (lf 26941189316623) (lf 26941189316623)) (lf 1712209) (lf 70927023611969)) (node (node (lf 114361021636750) (lf 7084369471799921393704) (lf 114361021636750) (lf 114361021636750)) (node (lf 3557072917) (lf 127554355527716) (lf 3557072917) (lf 3557072917)) (lf 778333) (lf 3522881)) (node (node (lf 7896026205551489900678) (lf 109962840309806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953559197) (lf 1990891) (lf 6715317483540607893520)) (node (node (lf 100616656707719) (lf 117660629778496) (lf 100616656707719) (lf 100616656707719)) (lf 4899528773) (lf 8523735087) (lf 6420223625954293252120)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1835104) (lf 7046766629) (lf 7046766629)) (lf 614411) (lf 16443547861)) (node (node (lf 112711552835717) (lf 92369580261406) (lf 112711552835717) (lf 112711552835717)) (node (lf 131404458745999) (lf 140748495257636) (lf 131404458745999) (lf 131404458745999)) (lf 1728595) (lf 3326217)) (node (node (lf 117110136283283) (lf 7084360466799689891884) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 129755526299716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101305037) (lf 3490139)) (node (node (lf 103364630315148) (lf 9371810779537410097204) (lf 103364630315148) (lf 103364630315148)) (lf 12819292335) (lf 1892455) (lf 94567664025616))) (node (node (node (lf 1105927) (lf 86871887822876) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 96766418878476) (lf 15772000427) (lf 15772000427)) (lf 112713566560397) (lf 140204310421687)) (node (node (lf 96216999387271) (lf 100066161770526) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416605713) (lf 140749300564016) (lf 35737416605713) (lf 35737416605713)) (lf 121510330671253) (lf 3473695)) (node (node (lf 7822230220957885309060) (lf 105564659515436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691323417) (lf 8523603999) (lf 3244399)) (node (node (lf 999903581552427150) (lf 105565330604086) (lf 999903581552427150) (lf 999903581552427150)) (lf 1613893) (lf 16577781959) (lf 7822239221555506102288))) (node (node (node (lf 2751668241) (lf 7822230220953321111580) (lf 2751668241) (lf 2751668241)) (node (lf 97318390243469) (lf 6494001589552452780046) (lf 97318390243469) (lf 97318390243469)) (lf 7449747531) (lf 14093889002893308837950)) (node (node (lf 44533509398543) (lf 139648580960286) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446778294416) (lf 1900648) (lf 864788446778294416) (lf 864788446778294416)) (lf 103367511432038389123694614) (lf 3424567)) (node (node (lf 118209782161559) (lf 7084369475098456277038) (lf 118209782161559) (lf 118209782161559)) (lf 1564843) (lf 1153045214564942032) (lf 5829855753602429288464)) (node (node (lf 1026919682631073957) (lf 139650191573046) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1630279) (lf 15906726059) (lf 123154966773776))) (node (node (node (lf 42334217707533) (lf 112160655638556) (lf 42334217707533) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 1228822) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 6510223433) (lf 17248821441)) (node (node (lf 12013707411) (lf 7896071247040891846696) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573477) (lf 96768163708966) (lf 134702322573477) (lf 134702322573477)) (lf 1558297154291384394) (lf 3375437)) (node (node (lf 204823) (lf 116559910174766) (lf 204823) (lf 204823)) (lf 864795044384964764) (lf 7047258149) (lf 6198817656675055681552)) (node (node (lf 127005338427527) (lf 139650862661696) (lf 127005338427527) (lf 127005338427527)) (lf 57729796874309) (lf 139654017663206) (lf 7527028270378879615000)))) (node (node (node (node (lf 172037) (lf 105563317338136) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 82472767504396) (lf 128104447402149) (lf 128104447402149)) (lf 128656552321162) (lf 1103514964915290292)) (node (node (lf 7527046280383705464964) (lf 6715398556030482104350) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 114360350015526) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16309199059) (lf 3490065)) (node (node (lf 99516071190661) (lf 98967589650476) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 135253889826896) (lf 135801968320663) (lf 135801968320663)) (lf 14832738461) (lf 3408225)) (node (node (lf 990895282651824268) (lf 112162266251316) (lf 990895282651824268) (lf 990895282651824268)) (lf 17114325167) (lf 7047274535) (lf 7527055287578597376016))) (node (node (node (lf 581639) (lf 7527028272577902870556) (lf 581639) (lf 581639)) (node (lf 1053937981860438154) (lf 82472901722126) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 114912724033677) (lf 17249001717)) (node (node (lf 6420178585566483398790) (lf 105563719991326) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524526737) (lf 127556503011396) (lf 97318524526737) (lf 97318524526737)) (lf 1098999269653364884) (lf 3195173)) (node (node (lf 30238650343447) (lf 9371864818334892130348) (lf 30238650343447) (lf 30238650343447)) (lf 4362412057) (lf 17114587351) (lf 3449251)) (node (node (lf 10773348923201055662084) (lf 7896125297933001785398) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 117111747322053) (lf 13282128667113555558440) (lf 105562780467216))) (node (node (node (lf 9740205152083657146372) (lf 9371756723147742019612) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 130303739076749) (lf 108861181181966) (lf 130303739076749) (lf 130303739076749)) (lf 7449698375) (lf 141304358887647)) (node (node (lf 5436219409) (lf 94569274638376) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 2015350) (lf 12148170899) (lf 12148170899)) (lf 135804653068487) (lf 3391803)) (node (node (lf 100615985488007) (lf 100067235512366) (lf 100615985488007) (lf 100615985488007)) (lf 4362575925) (lf 140752589668560) (lf 7822104113566684741648)) (node (node (lf 1368103) (lf 112163071557696) (lf 1368103) (lf 1368103)) (lf 126458200129735) (lf 130307900154029) (lf 6198808653873847435288))) (node (node (node (lf 112709673787531) (lf 116558702215196) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 7674638250666331865110) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 44535388905489) (lf 3219847)) (node (node (lf 945853788350218387) (lf 112161460944936) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322458773) (lf 127554489745446) (lf 134702322458773) (lf 134702322458773)) (lf 1827027) (lf 3359055)) (node (node (lf 10268885140) (lf 123156980039726) (lf 10268885140) (lf 10268885140)) (lf 4362592287) (lf 6778560549) (lf 6715326490739862650896)) (node (node (lf 1035927981128999046) (lf 116561923440716) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 114912455614661) (lf 7986913395) (lf 7822194189957278826520)))) (node (node (node (node (lf 4630814725) (lf 116558433779736) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 1146892) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 59928820162629) (lf 16577880279)) (node (node (lf 1171471) (lf 9371729702649489375262) (lf 1171471) (lf 1171471)) (node (lf 26941189365801) (lf 140748629475366) (lf 26941189365801) (lf 26941189365801)) (lf 1089988771796639890) (lf 3391773)) (node (node (lf 117108525670533) (lf 7822239236948668891180) (lf 117108525670533) (lf 117108525670533)) (lf 1107986125593821334) (lf 794719) (lf 3539297)) (node (node (lf 1288081174635470862) (lf 117659824472116) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 141300197744817) (lf 6912794663) (lf 6715425569931664982032))) (node (node (node (lf 13355835527) (lf 92369446043676) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 96766553096206) (lf 26941055082509) (lf 26941055082509)) (lf 130305886822541) (lf 140753999134952)) (node (node (lf 783713206245908614) (lf 7822338308443889827870) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766697) (lf 129755660517446) (lf 106114751766697) (lf 106114751766697)) (lf 1761367) (lf 3309863)) (node (node (lf 87421443301523) (lf 9371900847131911159852) (lf 87421443301523) (lf 87421443301523)) (lf 499755) (lf 12987084341976450695248) (lf 3359103)) (node (node (lf 125905692598437) (lf 7896161326730020814902) (lf 125905692598437) (lf 125905692598437)) (lf 117111478853765) (lf 15638241481) (lf 109960827043856))) (node (node (node (lf 11476770955) (lf 100066027552796) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 135249460641806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 12322920488879407054918) (lf 1153061708849987774)) (node (node (lf 114910844559503) (lf 6715425583125804515368) (lf 114910844559503) (lf 114910844559503)) (node (lf 16308920467) (lf 91270471270436) (lf 16308920467) (lf 16308920467)) (lf 1108007568553951382) (lf 3375425)) (node (node (lf 6715326495144419672198) (lf 7896071250339426730030) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094074909) (lf 1925349) (lf 5829873768000938803216)) (node (node (lf 10847144912192706764806) (lf 116561118134336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 126458200121478) (lf 1067481769849749676) (lf 85772107743256))) (node (node (node (lf 86321394720901) (lf 1277980) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015240155303) (lf 129752439291926) (lf 105015240155303) (lf 105015240155303)) (lf 114912724066449) (lf 3350935)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098977826827436180) (lf 108863462883376) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810525) (lf 3391829)) (node (node (lf 1286173) (lf 7084369478396991160372) (lf 1286173) (lf 1286173)) (lf 8523341879) (lf 15638241445) (lf 6346436645261274316816)) (node (node (lf 2751782949) (lf 139651667968076) (lf 2751782949) (lf 2751782949)) (lf 1044949476249747652) (lf 16443662515) (lf 6715398552731947221016))))))
set_option maxRecDepth 524288 in
private def p26932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140af4c03800a05822fac5f500ad300601f83da8607070409182ff86060d2417f4bff8a420e145fec64f17f72ccc0ce4bf98a1a2fde298855096ff01145bf4bf5829214e426f4bf3931a2fc61ab8359122d059e0b88a6482c7059c0068162895b189c2564a8b842608345454bef804607325f6c3770a461ca2406c335064e0cc44064beb94ca05b45374be981da04925a4c50d0aa1178e007807b169117862f1855f0bc12f9e0c880ed169116562ca85b897cb162c0ea4be3895213f25f0c05d01252f7e1a38bdd8a6a06b25edc391072a07e25ecc38f06312f5e0768160967b2cf413a472d8dba1cb25eac01d048a06da5e9c0ed02552f4609082fc979f017404b4b5796ae13f25e4c10d17912f362d881f8979719bc2ab47378a1a143c1e64559857e0eaa2abc55909e2155a36dc74b068a1ba436d46cf8e8a1cdc3674bc98a2a064a5e3c3170c892f1629a85509787017404a4bc1892e181a5dfc05d01712ef6116801097770c2c0ef4aa987120e8a392c2d506a51b4601481268d1316b42b445f58bea1a22105c5f50e490816006800f017107f61008205153607f4545420584160814540420195062aa41008a908d7b17c411583528bfb17f427e433986721af439c86d0977303b40934bb5881a140c2134b9f82922e3e29c81ae813b14ec1cc866081330264003809c96cf11e406c4b4587222d12394c7290a852b0e28983b708852b0629b86330cbd2a561be8137033929ae1c080a7033d29a61c6861d148719ac32f4a378a8a1ca61ce871b0e3a1b92369c5330cda1ade1c68660875b133434086ac825f13c40d641298252002409743ab875a0d1c1d5467b80520f1a33bc5d1082d163e030842d012d011e02180468767187432f84f70c0d0cee2a280bf8ca2012e39f871480930ad45b3404789b22e3a019c3970cc500c62be83c4805f15fc10b85c4800300cc01a80370062030c0258047009203441d9867b148629b45518a95005e0a0419d858f0b6216b4560800103e20c5405f42158ade06da05fc0bf034a051c33187e70bce1fc2000c02f173e2af400082150cee2a1219dc02f173e2af400081f503f2085418b8a85158615bc2c9833a8cf703440618033006a00c40178bb5146e29a453582810b6602fc1ef8b8b0a720e440d546778ade0cee2dc87270e5219dc33d86b70da606dc19d823907360b2a5dac03500622ed454c80c3005e291c5c585b3017e056c1ef4bb5976a00d40188a990502291a5dbc2510b0a0742256c3930cb9129e25384ad09f92e7e2d3821903e92afe16e83529493184c3224a418b4a0f7251dc2d50635177e014812a876728ec18280d101a601240258035006e00c401780011572290c5518a95050207e40f8855d0ac6163c2d685a7042a2b0455e8a850ade0ecc2dc8b9f0e4e19dc35b81b7047209142ef8abe947728ec01a8a9894770c1406880d3006200bc5c58a3b154a0a045224a3b805e0c145c585b301a200d40188a3b14820fdc1ed4a3b860a00bc2d981f7171601240258031176a0a0c1408219042a292c52483b314752ed60688aa6976714f42444bb1892a13f22efc4350bbd10ee2c1843b07991fa62c5802b07911cee39d86b68d770c943f4467f8b4a0f6a2c8c0ef06a50ece2c8856d00020ecc2dc806f0e5a06dc33f86ba975f01b40378842975b019405c4bab8b5616cc1494ba9837a0042343c6b30a8a1a1c38f4b97801e05a2354cb970d512e9e2f2829696831184550c6830d5d1bee5a086fa9527172c2f74a4194822a841408a92974b07e42d685b10cc52e8e2d983da974316c40fb4b9f95622e2c5494b9d81da057a5cdc47d0aa12e662888b24972f1d0438a4b95823e04340084b93821204640084b1f8a2a2c7a5c8c51309692e3e2d783de971b16cc1ef4b8b8b6607e25c4c36707512e1e287847d08852e161b283a69707125425d43b38b220eca37bc7410ded2e06287844296ff16cc0fb4b7d8e2a1c0e3a087028e0f1a5c38b46838d061bea361c73d0d851c1638e87068d031a043824b7b8a2e2de61b381948ddb0ae41d246b98dda1c4c35c4b278b861022366c517164d1a8636687370d412dde0a4817a8dd7170c32343b3800215b41d985b90dd61cec3934b7596d62dce2e585dc96e308ac1494b6f845617640df825a96db15942b385ee96d715742af85ee96d3048c1e184bc96cf0d941d14b65811a06525b1c22b04bd2d8601d80b896bf1a0c34a80d88d3f1b8434bc73d0d3d1a16342869696bb0da411582b303762d6c21c825a96b706ec1b4825896b302d40d64b5781ea06aa5aac49109992d4e2d5804307b52d4616a8b4f84560da41a94b4d86d6044c0c94b4b84be06ec1664b49832a06441b5812a968f046c0be4b45828e06aa5a1c58707951c8635a85f58e721af22f9c5f30ac617d205ec0bd001602fa373c6870dcd1b2e34386ca8ceb19d4390855a967b2cf43284b418e621d1a59fc14b02f52cf63a386c78e621b1a362c7410d892cee07680109673125425b4b378dbe2cd63a086a896671d24358c71d0d611cfe3a0873e96630e8c597c34906352cb61b183a296570da412d4b29873a1cfc3a086de964f0244592c36d03291a9634286a4964701ac0c3869381b21a7c39e86929643147c2a24b1f822a064a58ec50506b6061258dc52306ee06722a4c4110881151e2a484e70a8d) (ReplayFast.packedGroup 6 0x10344d08a110a5608f443f851106ce06540708b22847b24c44e5837f06ba120c233817f0a1601c467a8a050a1a1bbc2148427075e08f434e818901f212d424784f7092a1a6c2a98a0b0e861994175c61b0c9d08f6286893113960dfc1ae82d30db21b54247823d096a12cc07c860903121a8417546ef8a1a0d7449889cb05a6120c37786f5166a1b6436a86a7091e08a40c4897901f203f415e8829096e12d42c38c3b01c605d404f80b1026206844664cfd8cde33ba67dc50d19de33e627b84b299ef14c42a94ceb99d614cc3368ce90902120c2338cef13fa281420689a119eb141c4fa887f076201c46798cdf084d33ce1ae850700e2040c0c44cf181622f72677c50d0aa533b616283aa99d719b41c6851106ce065407083a899d333a41628b2299d324544988923064e235a673c0b1052d33965b5859c99c71b2c37e4ce18a62137a66fc6f30d451c16382874899bb16240e74cdb810a065266cc259045e176a66bc02916d133561c38b2c99a7009c0e6493192622c8a668c1310c320c72667c1e1052124c61c380df17ba233433780e1199621fc15e8cc912620af4161848112d2333c484493189020e044fe8387058a0e9c1b182c3081a333c46b891512620cd43fc4931890624c4296846702f604c40a781a112821abc1e8868308c1333e07080df00e2284a666c57f039d332e2888b789993029c4bc4cc78a220652662c04307b1330e1c383a696cf01bc05082a3033e2d9c660c6950d5d304e2be8c12831b0084096818d09f92cee01d8b3a83bb167c0ee4cbf81de0b82613c03b184e05a21a2c2750d8e0d1265ec5330cbd32ee01f8c2a8e5715fc2e2471d807a1c72190c3210e5632e62cb85b8996f00845ac812c984715946114cb580460742653c58b194d32ce29c81ac8bff17fc1704cb1804212c400883cd00f604b2605c021181532be013858905ee074a413c46b104d32b601283c69957162c01583cc8cef018433b4ca98ba608da00dc01b00ad32661408c98994f00ac1e54ca58afa0ff461d4b4380522d0a61dc0251875328e37987089903085c6404c918afa3242650c0430cfd325e2d28c96993f0ff42e24c9d8822175264dc2d50639326606f82c8876b0f841da4c9787f6300264ac5a50b89324e0208c8099230fe41e44c8f8b6607d2646c36b031d06e60dc872699170b541c7831c991313c426f4c878aba0742642c14301ed320e2bf81d08d7313dc2a845778c2612e21dac577036e1ae41da4c818b4e15fc0fb81f503a62d440e84c7f8b16074a63ec58b03a131ee12781d083731cec0dc4c798226112e1b585170325111622284f5089531de0768c3317ad1c76146871c98eb0e4418e4c73870e0e92638c5430d361c5a637c2d505f131b6119856898d712c41e64c698ac6176a02fc5d300be08da633c63b0aad319630984b298c716846084c6187260d4a62fcb6d0c69317634b8b1c98b70d2c0ca4c598b560f7a62bc39918ab14ec0d64c538a1e1102628c10f01ed313e2be83c8989b0d9c0c94c4b8716069a624c2d701ed311e16d80f6988b13e42a84c438a6a06a25a1c4b11685310629d81ae8d7f104c033467d8cfa1afa5dac5790b892dbe59a819c8bf719242fd864696d3160c1e44b658b4217143348b6a96b301cc0084b238cde0eaa3a0c5a115251cf6288836b03291ce633485568e6714440c8473185061c762d681f48b2b0fb42ca471b86c22c8a19cc03506711c4e2358bb48e23144c5b4470f8a2e2d92386c39516b11ba61598b6e81d71ba407546b38dd21aca353c6e90d4d1a6637486988daf1c7436b470b8e3a1c6a33ec7130cf91bce39886f28d2b1cc434a469b8e7a1a6a33cc73d0cf1016e39e805a8de31cf437846d98e821b62339c7390ce517e639985f889df1c4427747098e1a13ba36cc70909dd1b5e38784ee8d371c2c27743458db20d1233cc6d7068903ae34d80ea800719e400146738ce6000a33ec67d000530fe2b385dc987b14445e2469180721a425eac57317a929ae2968a6a825f0e2c097404987120122017c5a7005d1bfe02086fe985316bc6144ac187262b025c5c045171530ee21b83c898730d441a7831a986f125426d4c35827e0042619c0a90021098e178835284bb09741a58262986303e40bb4c2f8b5e0f6a616c00f012530ae2d583da97c7172c2ed4b51871e2d425d0c4f309b52e3620984468e5b14dc01947238b52172c2b4433b8a420cea105c20b0b711bfe18b8ba08bc7145c2f145fd8e7a1bfa07ac5fd09fa03d424f46dd808a2e32078c0f109f912be2578be28d83010418b8bcc8d1f00fc1ef45b78b9a13f226bc68f0e5a16da268c4d709a1156e360855b0dba1c8a614c04309b20f7239ac513096d16762d085c48673081c18583390b391cbe39a872e984f003c06046d58e821b541a24c258122049a611c5670be112f6316831e897312e427984bc984318b42704c1f8a2a064260ec55f0be1306e27d84f909b530661a88290887b10f421784fc89a3134427e4c17829e05ea60ac61d0ad1304e1fc85c49777017406d80ba8b3b16745dd4c118b9617c2607c6970d55303611983529817062c09646918b3e077a02dc69100b530261cc8c078a7606aa271c4f90881138627084f709c52e8e0228ba28d1b125426f45958b2a00dc395805706431c4c346431f863e0d341904c058012)) (q (ReplayFast.packedGroup 6 0xe2c7144e4f8a3a2d526f6c2a91bd9370e2958dc29bcb14a46f24a5d86be297268fc3691a3d327e2be8c9e9bc70d846f14e438a5e390a175c37f05d537de10c8df683bb00e40ee4d278576349a66dc36d19b508f628a823c9c9b0e2c5ee4e1586ce2c7a63ec2f11c2931ae2c38c6a97cb00ac63e472380562f9232fc38d0d6e1c8c32f4e49870a2cd439f8e489c970e2c6e24e498a5e390c0ce86190262137a6f1c50b1bc5391e29a85529c8b079c110411f823e065a5e8c2d517a1390e1c2864e9c8304c45b74bd983c22f62175c52705d538fe29983930cbd36b62848dac9c37142c70d4e3d8cce14842a14e3b824238e630984b69a630db46984e37810a338a71ac7150a8538ce0438c1e9c6304dc58d4e2f8c4e0c72716c51d0a0a150a1d6c3ad0339352e29d83990cc6051c6a585e89c5714a409c819c9c530b0c1d44e278a86012e025864e999f0e3c6674e258a760e6432f44ef881a141c2774e2389e213dc699c6131a6538860a383910631344e149829700ba344a4fdc36913f60bea70fc6250c85387628b81949c3701b40c34c418a5a197c32d83710bca34140cf4c158c4630522f4c399188117262e485e89c3314b45a0819a9c2f00642b785949c2b03bc2ff4c6b805231aa709c00507b5384629e86709c1f0edc204474d80760302080c1010ea603fc3b24101820604043a64e078046381a706c5630bb9382e0158bb69c1316b46084e078b0a095c0e84c958af23252702c5a90be1380e1e784049827169460947218afe086c2e241b78e4206da700c52f033d37fe00280c0991f01146474dfd88361b626fdc5d70ad137e62e585790bb537de2d38bb49beb053c316831c8f071d843c180710efd37ce2bc8b729be3053c0bc4def8f321edc6f6c2a10f1d374e0138dd28d1300a45f445b98b961a222c9c5930b7137ae0e382589bd3183417e4de78a4636c26f2c1390335378e03881869bc3046c0bc4ddf8b0616042594ddd8a7218b40ad84de9bb7174427e4dd98a0a29722bbc1230aed375e0a981590021375629085050d35374e17b8da29ba308c414b4dc3845202946e14dcf872214e40ad81aa9b9b102420085a507bd372e2828dac9b930e440a381a69b8f14e40a481a89b8b14e40a481aa9b870a8c1c185e7167937061c88157034d36fe2828dad0e0e150a6dec4730a3e36ee2828dad1b731c1c2a24db7814611cc0cf86a90a8d1a662a380d90d321c7a6dac08d032d36ce27d84f909bd36c60cf8daf8d52150a6d6c36100d6061a6d5c2bb01cd36a624884a49b4f044c17f4d2786960d1c0f18d269b4b16042ee85670c2d368e2c481d49b43078c10e4d9f872e0a6631285370cbd0a5614c834f0529307e08a8c1e99c70dac6714d9d8b0e18fa6cdc6650aad366624886d89b2f078418f4d9583c2364e61c82929b2305340bd4d8f8a6619a4330c3970cc136362888b4c9b17021c0c840dd8576037414b4d898b6207ca6c3c11302f936161c483671b0719bc1d34d81853a2c8a6bfc3670cca0e9a6b9c52f070a186c6b94d7d807a07c26bdc3850a5e19426bcc5330aa535de1c482bd0745338e089818e84eb09d467184629abb0e246ae46018c02127a6bac363074d1b3e36786529ae704f43298b3303412e9e04f8ba68d931b2413a4d7187120e9a6b7c585039d35b6313865e8d931ac43644d6b83b209ba6b4c50d19ed359e33583aa9acb0d9c1d34d638d8a09d26b0c08716f5357e1bf864e9abb0af45964d5b8a6619a42a94d59826213326abc1eb17b135561bc864e9aa71c142664d51826230c26a7c04302f53536240850f0aa135260408d489a971c7418f4d4980ea00426a3c2c11a8b06ec10e4d4385aa0bf26a0c4f9088d34fe2238d3d888634ee2c183ca9a73079c18c4d378d9e193a69ac08901d134ce08d84b69a6314445cc8193004201e408280109a5f16b40f94d2d8a22064a692c36d1a4934ae29985509a53126407b4d27815e0a42380c6a70e0134962888cda9a4702140c7825f04b204446914d0d8a5a3432691c58503a534861c6866b1709347e0dd82fa8ddf0d9415a86ee9a3b02140c74d1b825e155a68cc40d08c5345e62284469a2b046c17e4d13807a0042688c66f1a1f121c2ab4d0d814e0682685c38d1a1319ac1d44d0780862e72682caa108c5317e2d48c5e9a070e1c1d14d018a6a2d1236dc61b05a61b6a678c39519e133fe599819e8df316bc1eb46b3814e14b42f384630df21bf4341869b0d661d1c0d084c50ca533d6295840d142933ae2f3865099930b0c1d54a5d81fa061250ac6510df6118a4fdc35104b526e624a84b28d430d3c12d412f825e0b0c591412f8cde04ba11ec121032504be11e8363090204bc28684830aa613dc1d3834d0c260bec3f484b2825f08f41b186f50d4214444dc812f07560e9c06f80e1071a17cc508894510fe2854466412f871604bc06f83a893730d8c24086f512d20eac1d380df07160e3446085f313fe029c498c5e714b91a8611e83630dea24c4240848319ee33244dc89f312d227dc4fd837b0a4a0e9c1c689ff0bce1a8430d87050ca5332611e83630dea25141d583a701be03841c5838d1996233450885f310fe28566648ce900e22852674c5e712f11b5e36b87488db71b6c32946f5857a1bbe1c483a8847b120411e89fc8d4314ac1e8861b0922132211ecceb19d2) (ReplayFast.packedGroup 6 0x15fc12e4fcf9f4213ec5614fcd8c12190a7e5c60f0c1639f27e4c60f0c913f1e1af8509020606125d3c385174d39a61be8e689f8b12545fa4fc3827e0b827e0c5a30c693efe34b818498ff00ac63f4fbd8c1e15a27ddc4f9088539f62f58e7c9f7300140934fb797723e627dac2fd004e0bea7d9c297052600f45df4fb18016001404b4faf8a5e0e140ce4e01870a38027d6c3c302462e427d5c513089213ec25d4cb586d6044c65a8ce29d3f2e740c945a98b523a7c0084fa9850612b27d3c23100f61afa7d2c57f0af60bfa7d1c4951f430edc5c84f9f82ae355a7cec5810bb93e6e08e81cb83960bfa67fcd7b070a14bc67f4f9985f23dfc0e846538c36194a352c6a50ca13e5e16a86110c1a396a7cac4951f27144c1db84b29f23055c0a880109f1f3e1c7c6c04105213e2e1be8e84861b0dfc2978e43061a06727c4c02100460bfa7c3c297052216b40fb4bb18a262ec27c2c3991db13e0e00280ba9953018c6544db58a2e0dac6da4f81893a13f2787c36b023a3c3a729c3590739178e735836b0a2e31e438785e31d42394a6d4c60901f236a2796c3911e592ce63098515167132d67bf8cb505f133462978385166a1cfc6684d6d872635b27bfc2f90b120bf27bec04302c93dee1c180a50bce14ac236840d04e934e61c88d389cdb0b547364e7788da39da59cc12116713de617d85851d613dde3a48652846f08dc1a94f7586f20e720afc03b02bd3dce11482469ee319ac7984f6f8b4e07e2266c5250dee1c0c23184ed09993db61c68f6b8cd635d27b4c38b03593d9e3328dc29ecb14e40ad81ae8d4b1a943a44f479e8e0c727a4c5a11e913d862368f609ec712441d6c52907593d8605280d89ebf08ac159825a9eb714247ad4a158a5628527aec50906b63d6e07f81849eb3052c6ab46a18d420e927abc369038e3cba7aac38b074d2ff630c813117f93aae27c807900cd126e24d861f0c1a3aaa7a9c5a70c8d2fee1c2852f17f635ea7a8c30b153d3ce61c28f389e9f0b5418c4f4d835600ec0d64f4b86d20474045818e955b13dc0d5426d952228fc1368aac9e93168c3314f478b6200f40fa4f45893e13f27a1c6b10e92390a7a0c529070a0bac09e8bfa950308341038a809537081c1098a9a85db0bb41a94f3f86d2071c08e82f89e7b0b54313831a9e77170c1114f3984560a445b8809f0bca3ccc7004f37839227ea79ac38b07453b4e29d8ed29e672ccc6bd4d3982ae34e2753c3971d4d3cc63138e249e5f022c12c4f2d8c5a056c18e4e7f8a2a39fa795c39d0dbe1cfc6754f299b122e2c0f8804109c13c8607c8f209e4f144c59c4ba58a760e645d24f2585ae03b417c4f238c66198a790c06903013c7e0a481769e3b184c08d82fe9e3716a431a4f198c3217943294ea78bda17ac7534f178c22070c17f4f1581462d7a789cecd1c353c466078e1a9ab318646ac4f0f83820be2786c5b11d011a4e03686929e170d3c1304f0986b6386a783c5e50c323a02675c52b19d53c1601d81749e07078418d4f01966a3bda77fc5c30c913bf60a683d509c13bee36f8ef9966a3a1277bc3771d0933467218cd103393bd627984fb08913bce34b82af1de31b841ce4ba79af62e9c7004d4189e23502777c4ff16993bb611783529dd70da40e4861105f530d60a28c349cf3024473c4de985b237a2774c1c90c220bfa5afcb5f0d5d3b9e09f8d289dcb02f451f4ee3966e0672770c381033d3b7e16b8b4e9d6f02d475b4edd838e045c17f4db5823a36d276dc0a1070239ca76cc1ad00ba3a3276bc04103e93b5629d8b449da70d4c0d68ed180c63a32767c10b023a0042766c69f07393a1e2898e869d972cdc1ce4ec9966e067a763c1f705353b166eb81aa9d87104c7464c5584461b06360817a974b2e9401e8c549d83170c6414ebf8dbe3af659a8a6a983b157460e4c25804230925a5cb4b05fd3aee05c829a9d730d441a582fa9d6f02cc0084eb586a20d2c11882fd05f6009c08380109d67101c21a840496af06ac5ab81649d570b6430345958b7e3aaa00bc01702e2084c2ca4eb185f60bf4757c02703a10ece16c860d07651cb6312872c9d5b0b5c0084eab8c221912754c6110c813a9e5a782d90ad13a9628983b71cce12ca364ca6b07021b2273cc517032d18c63188e789d47078c05a8294847b145c1b5823d0e1e064c38685e31d43042c00846858d0a1b9211bc411082608da74fc23105353a7601284089d2f064c74b81949d37008c6414e99807a07da74bc021012d3a560ca819300422f3a749c0d314353a4616c83529d1f04f40cc4e599cb20c02746c1ab035a00ec05d4e8b804a0f32393c00f02c906d6393873b03693a262448acc9d0f0edc2204e85814614b40cf4e839c4a381404e4e818a760e643314e7f8242065a73ec5ed0ad139ee07c86131cb939e631785689cef01bc06c4e75845e3272739c529033d39c62f58c9c9cdf1b9c1ce4e6d87220d4a63dc02318f539ae1b5823c9cd304f4294819c9ccf13ec2204e65823612e2731c1211cb939860e182269cbf08ac5954e5d876e12e272dc5690c5607b418d4e5986a2098272bc2ed04c1395612e826104560b32315c6210c5615a263ac2d518e9394e1b581929ca306ec1134b6787022d9a658c587196136de28f8db69927085c64945e3800e178a5e8c61317a138ee28a8e3a9c53))) (q (q (ReplayFast.packedGroup 6 0x1544144ae5a16a05ec4d08c2903662b941f38ae2a1870af41d550c189f613d425950bf9eaa0eac1b282c8a17b13dc2a747c3a17a1ef423a87c2a17b11ec23c89f28097148402550bb8a2612ca857c481215d1a8616186a0a17318b45bf4fb9801a3ee2350c3650d4142de2e08900a16b421c6ba49b98a1a26e2859c18321631c1c2a050af8a1e138c2a750ad826e0df457b4ddf800e001481d45b79bbe16dc2ed50ab981e0672854ca5d181e38aa68ac2d51a29429e1ca853b18ae42960d5813f1d6d19761cb865ca147373c3b350a18a0a1daa84fc0a71a093b9e1af8184839f07340e780050aba07da70bc20f1c2d398e3098e6291770d6c45d4e8f86fa3a3a738c1091dcd08ce1198e7099d70e0c6754bd186d62f4284ec50d1c8d38a61b28e289bb30d7c6ec46db86fe1b6a359c3850d65348e1b68d2298ef00ec63b494f86fe253a79bc57b1e6d02fe29080bf0a85426e1bc837506e6256284cc361030d425e0a78c2091770d8449748a7914e0bac45d5057838e415a84ac00b000a026a642c1071909232e29085230a3a232a849c587079941860509048a04f0ddc7154ee180822f5a509c0a11dc10f7602183dc819f148c34e8697166a1c5c0cf80cf0a89032e81380cb01a2284a745c43f1d1528fe37f84da81af28fc83080d714892bd610781ff15e908d611a85d4a12318448484e599cb20f1a848c1c90b19423e2908a36a11b0d6c51b508b86c206123b9c7730e91012e0258544a1130d340d65087869a0d1c17d4097801e002404b508586f20cea841cf8917852aa61b18aa880c7018c1a9508180120b5c0878f989cff0dac73f507f8962110a628c49918a141f61f98b0aa0f73b3c0c94af184222bc283cc06920ef0d6c0c34ae1841a2b82642c49d190941d62bd857f05f541ce2be83ca9a6f14044f0430f86fe34dc1874b37966e394a838c7910f3a0a843dd504f870e0e245c54e5980563962713c5211c4d3a4e8278e92a0df0b5c16c8f44a0db0dac7568ecf05f941ae2918687033541a6041801098a30b5c6285067821e12ea642c2d7190936be2918daf033541961bb839ca0c72f9425d5061819628fa82fc61505f54176282850310e102de0038005016d416e7408399185206aa43bc5050a0221da82cc58307893a2e2c18e8a8c5f0e4c3178ffca0af045c016505586b60d644225051a0a203340628a1ca0a71aa40ce5051948a034c5094c6186b620fa51fca3f019a2a9257bc5231b5e0672573c2d518c12b7e573820f04122b7a573cae703fe2bda72cc369004a00a472c504f81ae034450e4e939d262a92578c20704262bc27a7c03b007a3d3a461c50311852a7628189d8910f3ab41a9426784d6099c54e47738e1615123b7c76f209e0aa415888868edf1dcc3bc82a50edd413e44c82a7111538760438e1ca09b148c1bb904b8a8a1aa40cf50498702379a44ac3751ca62252823c5030a0227e2822c4f301ed36c629183771b611c9e0058726974f1cfc59a822b056e0e3c5d350438a2a336a820cfc7181e39a281fc00d000a04b27dec60b1f791a7e6f1869f1ca540f614f822904e140ee5c9817ca0730b4c33c5037829607ac18f503597de334c0c75033822a065a818c515032930e60f08c39199d40be01d816083f301040fc502d8e4607542c28440a04740741a9415fa046057a797c1bd1e5d40ae0458111031d40a61cc8f310532059280ec3132039409e50d80c5147d3e0e0038f82a04b001c00280b8a047003c00680b6a0431014245501f83aa009c0be501d81e6180a183c3070689180e30182e0a0373d941d550158a56029480a455b8a2e04442ad501982823f6a80bc6131a293b1629c8ec49cf30db473c4fe19fc20b8208fc51506da022c08f465386fe194a550caa11fd135be29c868c84ef0e3c13b4cdd99ba35bc5f7872319a63eaa710ce21050237222adc08d0321076e2ad81da9d8713e4761467984520d7433c50158bce3fa25fec38f03c20e142978bd917fa0c6a809c3671ea93ffe0de8ffe9e233c4474250078a2611248038446a02309642e585850bb5403e2738184a01b003c00680baa017189434650098c4e198a803c3b7091540161b282b51a15400e1b282bf1a154006319868c9fff023c12c46058c0a12741704ffd85ba0c6a79cc2b303c20e3c79c4b71856607841c78b708d9f0dfc367830e9ff712d425b860f07913fe62458acc85bf0b7c1a94ff7801e002404a4ff5801e02527f9cb350e7e2e9a7f8c5e50c993fbe2e18e0e8ca7149c3294f1386b63c4a7f6c1bd044d3fae31686469fd3103423684629fcf06f4047825c9fcb0b6c18e4acb95960ba45434fe38b7a18d27f0cb6d05353f7e0518de49ecb02741428c568ddb0e243764f2385963b9278cc3931e4530b61a4831c98170e447b2467d804230b460541dd807219f40ee4d93870a14bc15c838903c23f7c6c986b10cca1d241d2834906960c6c78c82929c87170c1124d93871e078415c8fdf0d621d247218d7b0c3217946c94fdf85720e142978e01033a027c0988fdd999e0d445ec4fdb85b62f62654c499092e0b82144c28919512cc60f082b907162cc26a5c6271a953d1e6e481471e8e38827ecc3851d09008e0118fd78afe074a5e0c60b17813f5613d8c3884ef2cd439f8cd106a22e9a139c277068209ca7e9c62d029e12f464784e09fa3) (ReplayFast.packedGroup 6 0x1c5c7164a8587a22a120dbc491036d1b262f286c899f3120468b4add81f23efa510c5351a99286e1b4826094333d4456e42439692143467c423f847e2884120c2431432090450d51c38a462a528e0c5210ca146fe2f380a71ae546f62918a12a3771d0c6754d1b8cde346a8dcc4831795345e2878d16a36f14346ad51b58cd244ca8d9c5c30c8946c655d8ad7098e29ba8d7c1311f5d402e0a784bc955714dc8054a8d88fa155a122c47d187908fe1218a8d047e2aaa121c24504862a0a8d6c079011600428d5c1bd043946a675b8c568f7b11bc3de51a783c228ea8d2c48909160ff422451a388e61d62413c53d104e206a8d0c2970b720a428cfc00b000a02528cec7010fd23c728c1c00b000a460a8cdccfd0c2d466629a85548d3f0dd4150869e9d970ddc1548ecb1425465e1ca8bdca22f445c70d51958a4a11c41e88464a3273af434e519186f20dd44e6914112a93c5674284731e29463e23d8546a31b04e457b518b872a02c40d351898ce22aba88ec53b2239188e31185ed0cb915b61ca856c9c07103423686f30d06109c23083af1c0506660988198a30f17945fd51858cd2077a8c1c535186a02b40d451819fb21aa4590517f87120ae4596517d9b86248a498c0bd126145ee0548b3aa19f0d9c2888cc7219e064a8bcc05d032535fe28e90da8d37147438b90da8c9b0e2c6bf4451801e0034836444d889a114434d87430c99433e867805d1c993bce1ad806b1de642620ffc66703fd28c6115829116c628c412c517798620612344c4b70d1212ca84fc6131dfd35e62f3833a8adb14d45ee8b3b03551296298910284ab427c53541ff86f2389a0efc5111af106de2848103094900d600c81ff006a06dc0ef424d849a09541a943218a6617ca00dc56d006a0824190801a80bb01740108b3aa2eb06b48b9c347032945c62b182d50aca157472d4e3f8c4e38fa8b7c03f07b1172e2e585ab0ad145b63138646a1b714042a15053892214742654c378a6230da65cc531092a436a2aac50f090215522cbc141029628d226bc52320a61502105c5cd00c2105a0dcc597006a15bc10680190416077c26b8057065206e465c44d78ade135a105c5970ade0834105506987b6158c20b4c038a6e189432d4ba9857219c25acc9730bce2832590c4731641033e1bb835b0a0a061c34b80cf1de12c5607f818284b7097c12d805d17512c3e1a8834b05f128d603b9068946701fc5ac4a318b0a16e2212c0091805108623789f2883f10842128a33083e28c2212c423084a2c2a210cb15146a10845874b3399d62ccc535445b88b631c28b5c2af1ca545a62398a36a2cf08ac67351658162372222bc5270922140429f87150e7e1c0c32684570991458e2a387150e7e33aa62ecc5d0e2d4586058839522bf08ac15b829699cf0e54673515d8c5a365a8adc53921ed4566299865a84cf027c13351578a3e15028aac3871935099e133826ca2a7021412c51138a42444a7adc3611eb5454615c9142953f0e147154a8f953e2a3a22ecad308ba2aea8a7c281229d100e2e18402a29f30b4681514d86ce340a50ac3830bce029450a50858cce42128a5c37f0675446688c8dd8a1ef02c487b51498d9a12228a3c375073945165af819ea2870d9c1d151418162315a896c505225944fe282835b21a54436886809ca16342c47e3513d871a19ac6b2513b87a2117a89cd12b204d44de2358544a26b13c425d513387320a62898d12b14d51c6e282871aa25f02947f4512d8a821c1c6ec512b8d521502894c3930c4e30b463950a9870242a2893ca6b081a029c2358d049ccb0e440a38c9a8e03184c73244a59f8e1c0425251258542448e11486c9814e1b22890c3631a85447e1cc8dc49b17145c6c54e2f85aa0e4c717511d87323a32879c69721e50c6616a83870631446e0dd82fea2331c1c2a34a9f83fe2a7a88bcfe90dee1a7279ec3931e7944563388642a22711e42a2511182622c6a887c6191aab14846aa50b381fe42ca886c63b1d01442e2418738a213185c32450efa1de2bfa883c53109b932ce1c58cb2a20b14d4881c5110aa544061ca8dc4a1ff13c40c950fd8ce22b6222ec45d148d43ee8438a3aa1f32ad41f38abaa1ef0e540d64a6581fe299287ac395035543ce38b90f287530d8c1d450f38a3e150a878c6a709dd43be58384c714f143b62e585cf052d43ae5678ac507d22aea874ca4708a62b12873c3d309b543962f3890288af115c36c49e993d2179c4af50e39ba61912870c2f70c2d437e2f38a1080370fcc00d50dd8ce2190286dc62909b54366653847d1955435e3938e8ca1ab35d40964d558cce35527bbc52f070629ac2f386b11eed434e1bb8523146d4346051847320993dae1cc8f6a94870e3452150cf8a6a0e2c0d550cd86d22d3c77685f0a19718ec56c50c98d42168c2e250c78822111a74dc21b049e3a6a766cecd163942de2878cf6a15f14843b98d549b4f199c50846a18c7618e42df85790afa170435089ed216e27d4480857f06620cac4d089cb1b4e3c7416a862710fe28147758a1106b614244f68901128a0aac19589cb0662268416a8ae1059e0b1c85789fd076243161068ae2a15f42bc5078e210cce2fb446650b792020cdc41446a18afa15e42bf85bf0c7218ec85b86a118531f44029c05313e92b9637f817a8d4327d4350894515ca)) (q (ReplayFast.packedGroup 6 0x54c75b48bf8a02140c45f528d892a144c699528b828600423e3c46b0f8d493e1c080a7249d476e7a591daa5132ef41a951db82263214671807923b60042943c383249d4a1603c806709ea2c9283dc07920f533d62f38cf48d0f148c34391bca5071bac2435281801a0014095527f83c23ff293ec47d076e100293dd249052149e628290d09d43187473e4d3983760b547368b0f1a723cfc1168ea0a4ef16c431a4eab872a08ac1b6885d0346484475b8c351d5606b20d1c13f020a068a93ac1d904e549ce1af8186a4e3199c0674c3f8ac230fa937c50f0a9613f2936c6432192192274ece9d178549ae90884f7020a311a815c1471a96189c6cb485d86da40aa41dc85d10a20c9c41d4c0f981e372a934c5f11d012d7e23680a316bd15b6288856ca4cf33ac5064b4b86d22d2a932c2cd04bd498e1168f90a4c30cb44e3525f86922f6292ec3630dd934ae287847d1a552d7e5af8e00a4b732b433d8732a4b33adc7d351e5855e479292bcedf16a2059280ad0150df633aa5e4cb7b0e1e2f2403d8f91242128564ce8dd910f5033e2398a14819338c44e440c7819e032406380d5209949565b1825914620b74126525385aa3882928c131189535f6335901283e335f40f88041189542961ca90a5232d493e2f3846b19e9493615091d6a4971484235840d14d6029c2f38d04a49303cc922524786f20d6467582a1165149160208164a48711ac842c5e721090c361c28b350e7e0c3436a52418a0644da91fc2b5155148f61dd8dcca46f16bc91b51558c5a455291dc6131f2948e63099120a46f0f7c0239235807e17a230fc6290c3e15a2919c149155547f61ba91fca4430e2c29c922119653f3e23f8fcea46314e46eb81aea45f1864521522d89ee126408c8eb70359023603d808d002148ae1db847f2182110a914cb1f068e371282dd05b09b5489e6c880109ce32c7c60f8349068e01fc0398e70a41b362c04385170ab604149065225822632146718a3323b705340ba5045a08a371c0888105186534761b68d1ca08b05246e28dc723b60d341a380ad032641145195223870a36da910c05d0355487e76c8b7aa43b05240898176989312740a9810b1891486e28f8460a43311b4213521786da063a90ac141029628ca738ce71186630d40d35173986645ca906c195068e30cc0d39175028a483461a4c33815a30ca909cdc9241e30ca782c115163e156c7824ef99df21c5277dc2af06ee3bec7294f05983e0d2403d8e71186a00441a38f05034d48461ca8eb7034d483e0568dc0972b2e5462b520d89f2316a5cac0ad172947661c591d91899482e0988c2ca4130b0c66a505b98ae32ec82d4b9581522e546c552078a621a32902cb9300220f0c25a51dd8ab64772901c3d707b2157400283c88adb0db45cc80790326022c2b64c0197ea13743148c00a40319a404e51798a220db48bc8b989e5b0b547964ca39946109a8ffc5110aa147f61548f129737143c5cd51fb81f205f28fcc4670aad47de1b187249ac70294051889a89cf02941ba84730a3e139c51b8b21067e358c38a4af9840e2be28fac38f03c20a4c1a88bfc84d72cd439f826a8d67103435940f1885603c42ef4a15a3d213ac50a51f38e0e47226cac38f1b2947c601f8a4098b728cc62d80668ad7041451940178ad6005a7fac0211fea049a8f7c2b3199d3cde29a8f91035527ee2de81bb16563cdc4fd822f0c1a15a28f6c43520b13fc61c382b917b2365c0f083510c323fc414951eb828e37240b980a9015a2e4a8f4c38308e635e28f3c503222547961ac908ea3c708c40335031802204940958079206147860138fd6a3bf19a48ac45cd8b0217342b451dd8a1e154427c8e33010e34f467c51db831e06441a391d989e206aa8ebc5e7224547561ab908ea3a718947404b3d87062cf28e8c51117ed473e1b58e1ca1ff11cc56650b986d22b9a7edc3651b053e8623e8bca9b1306fc7af4a4d949a03145114d2f892a1a3485c84dc990f280470d8882947f2dfc51f465b9a5e362432d4315816a02cc0088f911fb50c4618a831106a507d60088231177a321c0fa41a3a1fe06aa031c03b02be02ec0d180629c130a3470446218c420b7418e4f2189f213dc5618f211f413f263508fc8a197190c8658648a2e706a40d384f122e54006004800502c934d61608d349ea33d446ec4e3786b61ca233ec5372001062e0c5867c9a4738dc69151cd88e647328a8c38922a110862358420962b142458a517b86c63d52894c66b225140060a7900096cf148c5b344518012114271fc387147510c63348e3e841710c41054e758bae39d25abcf4d16ad16a62d885a8847b31e411e4e5b871e396a7cbc38f1f2d1b6e29386da9cb3416472c507b86d641ea82dc53b20b53cde2bc8f36a2a70e1c5c4460785ba181a73cc1151cf144fe1bb916a9d7b0e343358298980f301c8bd8c569cdf3b6460f44e786ea139c275846304ea1bf419f8e6e95b70a8c8e34a4b9e3a2f943804a3d9d7a1c522bac39706a509b61b6915284d738041358d7a84d3179c56d426784ce09b45258269147900d62ba80349d930dcc28f8a3681930d6c1bb8523227e0e740648ec89d9b0d6c76651cd8546029438d51cb8a0a0d6c8b4508f86f2423a8e4c35f1c35423e333908e8d271a4c78451c7a37a02845af51c586b6142c0c24f518d2e) (ReplayFast.packedGroup 6 0x39540e483bd16a23c745ce84b88c6719f4309849506d214f494687350e221d9408786330ce214dc55584db00862ef45ce83111e791af629e80631e9602f42448a448aef14e430984950e6a144c85d8711095e376c6b740638cfa05c429e80630aee19c43b290fe8aef0e5429c849518ae3b7c75b86bd077e15da031c67d02e23cb4019853d00c6426c338876510fe0d6c3df80330cfa05c429e80630ce21d9482e8b208ecb19f4309853d1f2a11cc7fc40639e5a14e4309849506d248cc555862518ae0e6474084db0b56018c76c8c1106a2395c5a5417182e21ecc28280c71199139e1bc8373116105c63d984730a0a2c8438f86e70e2e1a5c58e907700d2139c1ca822b0a720d6c282867d06d23cb43b2928f035a071c12c829d050a0e74847872d06e605c440844e78f661414590871f0dce0d6c33e8f2d09ce426c1ce875f855225e2273c50516421c7c37387170d2e1c5437b851f08e60d6c312875f1d0217943b48f5d257e0e7427383730ffd1da63b4839d09ce0dcc4a847bf8e2e1c7c34b86e71e120e7415489688f6700cc43f4765872a32140a48b9f1d6e045c0bc47578a3e103423584608cfb19f43e8474f814e413233ec74f00661d943d987e30eae21a42828b210e2a1c5c59a869723923b9c6ec80f91f4622cc40991811f16276c33e89a88eaf1d3c3f184950f661d9401984730a3e1efc2828b210e2a1c5c39f86f70d2e47247738dd901f23e8c4098bf50c3237743af89a91abe1d5a3f1c7650f661efc2828b210e2e1a5c3f0cfc713c11efe019876510cd1ece3b2898a8f5f0aa48a347658e9e00cc4d0876510fe14140638b210e2e1a5c7848b1d1f8e376419280f90f5e3e8c3f08df111511ebe3f18df111551dde86888308c5313fc29c887720ba12547ca8ddb0c52439c7de476593420c946e789ca8ebf315c04f81490c4a3a0427085e5079e11923a7c0f30f7203cc3de803301e61d3c85085230a8a1c5459a8b1b02621c5c34b904d0ebe0d5c192833321a60a741988765163a03e40bb875a8ecb027c3b38761014e18b461c87628ebf04c43b28b1d01f205b40bb87528e9f00cc07987a50ebe428428f85450e2e1a5c58e8dd9064a03e43d7874f1be21dda3d7c3250d2e3f1c3d784951bba1eca3d7c1010f5e05243df8c208ebf1d943af8325214540c628288689cab12542458acd0ce214dc3128aab09b6010c615872d1ca9402e26f84db029a30aa72ac0bd148935be2098dd7180335bc314c62925412c96653825c90d740fc0bc47a389162b123cac1490a7230023b4c2a912dd03ce29e848b01e62b123abc9db131e4724435468788f21a1a35ec62520b5196632c83e707e62af232ccab107da2ada319c6250ce1177e31292b08b974a7c03e8010818b0314523410182021da43ab80fd0f4503160628a1e81e711ec4fa403386da4ad407980330a2a047c08a819700f24a2c5554575845615d20f3c36d002246b40888196821b2bdc1bb83810f2900ce07992b50066425c0a7900b256607ac0f38c8e806703cc29e91db229203cc95a8625223e14dc1b6810d1dfa4acc0a191ad0d9a21745de928b250a02f41cb80330bd61f0c14285db16c5043636680f31766217408644758c2e1912086c3c708e903ce95a810d01e512363f4857d15bd0bc60538db085bb11ac3e240f381e64ad429b8625164a1232079d2b505e203cc29e86cd0912123416e811d0c662e741ea84558802101c2df83cc85bb03b429b836d0bbe4a042008b9d235a0f4c78c8ac10b960b7432c40f38a7a4b1427982f106da063c3668489256a189429b84db008646b45df80f3091a0f4c5238ad9158a196422a8ad28cb3196477686bc8f8715743e142f1a56a1894740929d02a60e6429b836d0a7a40c42469265229239542d585df07f20bc48664e558d9a3952818d29d242d1f0e2b0855f05c21af2246c53d0d9a12343e18ac4821b2aac3128537092a136c02185151672047c1b692c5021a40c2962c36d0325412e291904aa1ff122487f52c39716088c16652b38c4a14dc64484df093a4aca5d9cbb3258529166b18a44a58711cc5624bb38d9a2eca592c4df164a4a5a958d2c109c14a8e61192a30be139563128e810812170c2df85cb0ace126c2ed91e11ca90bc61788644a4cb4a7495884da8b97102459385bf254a172c73e822f24c94b067408cbb0bd14afe1548800a57b174495dc065082d4abe1118cab08093d2e23c89fc8c670e4c319836d1e962b9c64d822d02ba05540084b0b8e3a4aba3e5c2e10aca07da3dfcba3201511d63e587c50f7e0ec423a8b0aa5730c943d952b78eb641ee19687b2964b138464483d520f62c9295ac53d21f94ace8d68b24991313cc64452b189e62c9272bc3511cad4abe16a83229bf717646fd529fa53e0042956c5010f954aae7eb8c7f08094aa611582b304b12be61098af8a54f18dc17e494f86f20e0c4a7529d80f24a72952c5bb0b7e15a2951c2e11dd941a683484fc9bb7376c73a52a1892a3ef430f83c121754a7e5de86bea53b022c6eb529989ea019a797c22b05660db47974f5784560acc5ad8da11eae4a6294dc14f1915368615981bb1b414a2e0a6928aa53301e400849ff8a0627fa94bc36d09e612745928193011604aa94ac48901ad3be62918ef90a894a4e28f8728a5230d3c7a68bbca51f14e41ca81ad0356)))) (q (q (q (ReplayFast.packedGroup 6 0x35be0118a0a9abf08ac8f74c69871e469a603c38f22e11136295844c976714a489c4b3d8a0a1502595c09f167927fe1ba837906ee227a4a6c37506ee226a3cec37506f21e72400c373232100ce01989fc8f8f11cc3e3475588e61d52275c8b9215a26ba019c46b0065018e23589d6806725e427580330b26199446686250a6e018c4fe44eb92f213ac019880113fe2ccc461480382da2c72400c80309d600cc3a79085119d1dbe281924289d72cac5d9852306ee13ac3b785450e2a2cd40ce8131100238c419989571c5e2532275cbb3165614dc312874f09d6411c24a8aab0262136c1e780a71c312ece01988cc845f08b411784169657200c4b0480b83922caa401c03313ae147c28185450e2a2cd453588b68adf0e042b747c38a062eca3aecde314ba243a019c0330b26357c019c9fd13da35bc01987c30eba200c6d983331e5a25323aec80b0eba01cc603480b90161d723e1c9ed0f86200c281851f226e1c5437b8c691b670cb44ab47c3806627b43e185030a3e376c89b83591b661c523e1c5030a3e44dc38f86e70ffa1fea019c9ed1ade00cc03987c31bba200c199894c9bbb01cc4058c078a06490c19989a48f8700cc1b68085031e373c03983991812315c60391d302a6009c01487c3254622c42b180df0bb6107a6b7cd6f1bba200c42585030a3e44dc38b869714ba25341968f2d12ad37766ee850324860ccc19689a51e5a273a6eec503248620b26edc3750a06147c89b8a370e2a0a846d9c6f718d235e619689229adf140c28f91370e2a1bdc6348d199052309619689ca8ebb140c28f9243226e1c6438f86950dce1d7419987fd12323cb461247fd86ea35ba3aec75d1a321ff26b7c2a11ca5357e33291329a3301bc1518f6099b30e0c6bc4c698a723c6460585e518d12ece03890b29017373c039880f064a202a08ec51f0b961a0c38c853e80e714e4624811d00fe01cc6198dd70351047629c8c49023a45cc6eb8c3317651dce3b98cea98d3027c2e5411d86d604740c74c4192c20a8c4964c258ffa0cb44924c219bc61e2a5d9c1ad069e4a648ba4b85893618442b44235882a08d2587cded055e24223f8c8bb030d006e1f9801a8fcf3f4c794402380461f42395ca9b0e562a0231fc6032511172e28f8d188b032ef412c43018b020c0216fc22b1ffe08ac37481e31cfa0b7c2e542039532080c55346298a0a42ca310c16f14f915de2bc8fd089c713c427144d983762c3c5ad415f845a019a011c03300461bbc0af439f840e2bba10fc17d18d610120afc15f017a074e6b18a4682bf00cc1c580231709057626c863e807b00f411240f3837a087a011c023009200ca011c023017a00cc1c5802302be03cc3328bb31d7a17cc05e8f830a72392c6e781ab0c523ca40ae8e75073e059c3108a9b150216fc952849b03a50e7e5f485771771057629e848908e625ac480402380663af42f9839f1cea05740af80f306ca340c794890101962bc40118a808c431f9c8f487f0873f057429e92948047008c24d92a482bb18843168033073e057c0798ebd0a7a17cc4808c25191e1af46108a8b080a101c0aa815d0056172c2444c259ffa2a6c54092a5049e39d42449050973f081c54c48ab89e213e4224462182be3ca4079853d12022a6c540863b04a2093c828848907fa0fec77a8c1b09b613c48d2415f81e600cc29e815f1c9602f415f85c3044e06fc1128e511fda3af41b285f311560f545c5904f0c5a053c6fa91b30c4205e416d86170962172c2448b26915710142038489086e39d421a861f04be138477e81431779057e0798b9f00660d9415f815f0b86089401e8d0311552e7e07980330a7a2e7a5e6c55d18d12e7e1b282bf1a06170c1128b8b0b860afc2028407091210dc0654b4b8c8a29162b089e18aca17124b5c207152d057e1d18d030716057a458ccd904b922ae5c58bcd09c122a6281881c9133148c89591bc902717ec8844811880e100435083cc8fff18ec20247e389e6322468384da8b0b097c2c282588f7f125494b47b383d6057425e46058c0a0d4a3bbc011235a019a3b7c50312d51d9628189fc8d7b323c2d38ed7184107e65c5863b0b4e07e4270467da3263f1a019c0330fa1018e20680a7188100ce01980630b27369c4f640638c4a00cc33291331b3e14dc0318665119a358c239851f1dee310459a84eb0e2a1502019c03313d915be053904a80c702f40318a46836b1a5438c8b2080c7028c052889880672b6470880330cfa0e5c76f853700c6126c39686251cfa184429e81b50b2a191480586bd091615f42bc84f31ccd06d60e4822b06d21af42ec82611656023c14285cb02e230947744033a56a1d9433e8033190a447c05e8d910b96043608b817c8067189429b87650cfa126c019806321421ddc3d980bd036a0b342b78131021a1dbc553456f991236cc27084df1f020f541e985cb1bf6023c1dd8ef4836b0f8456b82e3047207ec0dd85c315122b3c2b781b50b251ece0318dcf256d1dde031853d0f7a1e8a3b4c53d09120b74566476580c61af629e848905ba2b12319c5af0b46101a1dec3c50b0e39620b8c49509b6010c34640c785520ac446d40638066018c0b886330d7a41741de876506b6031c4608e1b0d2e233c38b91128ecb41743bb43bd8a7a19f424d8613092a14dc55586250e5a136c2398e7d0086) (ReplayFast.packedGroup 6 0x128a50ac25f04ba0d4411681bd1f220c722e5ca110b9627b2452c2c32285172e2e58033114a322c28189cb06fe285464589cb06ce140c235914b1aee2d62645cddd0a42322c4bc4ddd857a335605887f8942b186c71349a3858a4532452c0330a06282c39788cc913f1c5c34b8a5d207222922e5c5cb113e28544d189ee99a33e3492b49a38a3a140c2a187170d2e0e2c4408a5d1bc6268c4a3836305860e8a50ac89f142a147428185430e2a1cfc17589ad0a3a140c2a187170d2e219c52e8de31916262c4968b5112c1285628e85030a861c5439f82eb139621fc281851d0a861c5c34b8a5d1bc6285415e8cd50092245250ac51d1fa2322c484489f8066283401989e50066148443d92410e2a1c5c39f869724ce28546f18973247e25022e5c0330b9628344f788cb19a2233c28185430b9240f4024889e99a3232c46785030a861c5c34b85c912f6220415e8a5d19aa268a2e5c0330a06172c4f2872f116d1306260845e8b97172c01988cb08d6458c281853f0e2a1cfc175872f115a226c15e8cd51cad172e01988cb19a2172c9204cd18066232c28185430e2a1cfc66882bd16b235ec4644cd18a0600cc46585430e2e1a5c66a8a148ff30e443fc81a69917140c603c46b0ee5249623588e38c36115a401c0b11f1e462a3fcd20f02a228cc07144c189821b623d9cf291bc51cbe1c2918c8b97232438a8b35152a27222e4c381231916661bc837313790556316838f06d6301c16a849b19161ecc606856902aa3e5c7bf8f9b00220bec11882ec82db141429183770a8605b457b41b587120af48a1403393fa000e414853d000606d401983198cca44cc6d940338066000c0da853921ee1f443328395009e240415c815b0752272c19489a0836b20a40da803300061cb42f28c57013e147c77e9240836b11ac18c85990006140c2e481b51f2a0d643e982af1d9227320dac5031816027c7ca87d3055e01bc0da80d88b930c642cc85030b92172c8f2907a86331664179872e82b7056c8ae42879bba0a1c18c472f8b3200cc39787d113da45447ff472f8b321f442e5887f1b76148450845cb8b32008c4a245c99b9e000a2ccc0030a7243dc01944298d2e249202dc05b0ff1000e001882880b7378c3ee4003800619940198d9f000614f402d8db28683251c333892c80b7016c0018665006604d61d5813385723ffa001c8cd0006140c019852300b611e42a287150dee1cb42f280a30b95000e466880305e6200c099803300461f4c281852300061512099c5230a06151438a8b351fb2016e40187d0809b0784111400384ca11e429187170de21c5437b8b350a06251c2068e8501463fa43ab806f0682066c2cc842900b604d4099804d0b921cbc0014725871e1c92401c033100619946cf880319a2164a448c36d010a0adc5b185db06da08ac042858484db08ac1364885910a31a4448480390062332448c3331121215e05580af0021200e29192411006148c77b48038a46490442b83770a46200c01987150e3e2cd43738b1b033e0ccc098809f1f4618b46cb8c8b122a394c15588e29f470e3c1b6822b010a0adc92a915e9c370784721485799a227b2401ccd1100600cc3328d9f0b25200e668803310ae200c70d8c5c9007148c82692410a461c5438b8b350d2e2c6c09888031f463bdc3168c8aa09b148c9208ee990ce1c5c34b8de31259215e42b88cc974f41dc417485799a200cc291885724821894019872d0bca14dc29187150e2e2cd434b8a95174e2c6c19981311006272c7178852974f018c29185031dd1215e29192410a461c5459a8a95139618b41c787150e2e2cd45d3869713e22c6c19981311006326c42b4fa38666214a668c03307120af48a1803319a2233443f82bd07123af450885230cca0ea44d08dd90d3a2cd454a8faf1f46272a668c033057a233475e8a1110fe148c1c4904d166a3fcc54a835119a2272a826c5030d3a29746f189a1247e251277bc715166a3bda81ec7150e2e2cd434b8a95124940e638a8717166a1a5c54a8a5d13093e061bd81d9207930867c08010868b027c943403392f200cc75e834514211f0e29191268dab11cc44c434593fa3084019834500460e0c290866510521f444a2847916ce08a4466805113ea40e43758eff202618b443f89cb1bc60d843e1869d0daa28141698613134140e63e88fff809e24021a2cc210cca00cc6768383184219940198901249623346e78e29196645ec4e58945013e26842f38229053e0d7416983449ff30e0c81c4fd186ca0b0c6814c21984227f27d1cc730c5a482a610c46b12f200cc6108ebd14213e5601189468d33029434c4f6197a6063a7a5cceb0fa93cde28f8f298e0e490278cc5e7119d395672a89469dfb1c5437b85ca9def2a544e54ee98dee103422f83cf09b6399e24786d89cb342b44e546158b5a3b5a0e5c6150246072a72bc8a3223220c272ac6971bc621fa718c2c5165924964308de31249386e38b869719b3224c6f1882e9843140c66c476398421d8a62ec51f2481227e4ac90ad113d2ef623c875882db05b462e46bd8d7a07e23bbcbbd0eed386633390ae9a730db469c4e118a2648aa620cc41161f030c58745cb88d6172a3dec4730f790bce23982dc85db0bcc1764df586d2395a6f8c38f24fd37761c391f69bb70e4479b4db38b26283a273c37709cd)) (q (ReplayFast.packedGroup 6 0x25e4136c7fd128903fe019807f0a0609b450540c98066055c03f80ff0192198c3ba85db06da15d41158399065a0cdc4c188eb1dbe3cbc1598eb709d51dd66ee8b51066e0ccc4724663866626843318c248ec70aa43e846638c4e34e47178f3d0c2a3a02064c0ff00fe055c01980c90a7a12241798ac481930324281826d8a3a150c38a8b35204e2332064c51f24821c5459a876312e622442f580c9056e0e4c3138fa3015e198c278826c8ec7147c9208715166a1d8a3b8c51d0a85032606488c88edf31046f7476394d6231a136c22b06da021413680ab032e009c2c880108c63147c76440ff90fe03fc0198a0b1c5a1c5c34b8de3128913ae1cc927b0bd108b61cc822b1dbe0adc0588b510bd2491414840ff80fe055c0198a0b0c6213ac43f85030a3a150c38b85fd0d2e1c5407f8a050c2608b461246318a0614742a1811d8e2e1a5c08e422da17208b475c44eb8a0614742a18715166a409c38b85fd0d2e20c419b80ff163a297444788c501f2228c309911a894738142f885ad1c7d03ce29d83991da2315a03fc07f0186322a03fc0f302ae00cc251863109d6279c3b1836b0a06279c28e85430e2a1bdc29d83990f72315c7a6840d08d6027c05484631d9e17940c78e81013a01fc75692a68ec7140c3b144eb8c62128c07981570a0600cc3b7836b13ca13ac16a8e2f0c4e3cf4212804117ae3e6463487f88edf140c4f387638a3a3ba42a146318c62128e25189ed02ae35f43e8836702ae1d8c3b78503119a17244bc476382ae00cc1b3851f24821d8c3b7c66b0de91d8e38a8b350ebb25d453588cc894703cc28180330eba128a0e2c1c51cf91d760ab866b15b1128e4f2851d0a861c5c34b875d10cd03ce07984a30c62055c28180330ec61eac8568779073214ec6048f4d0e4e495c746476382ae00cc27589ad18121dbc16087628edf0e643b7822b016233423b7cba51a8a26b43b1c32f11e113ae28184ea8c633db40ab456f88d615ba251c0f302ae00cc31884a30ec61eac19487a08ec7140c275808506da302482190011ec1128e28187630a3a150c38b8697094518c66908156823b26846ec887e81e703cc5a8811d13d908b60dd83691cda08b41c982d51dda07240e386311f223a0458585e88ed3172445c411d81e6047490481570ed23dc43be47698a0617243cc411d81e600cc90487cc81e7055c28180f30ed204743b7851d0a861c5459a87b71f46027c0588de511711dbe01989e6823b0db408e47638a063cdc3b1411d856a1d9a079c15700661da4079876f0c4e1dc474085e502ae140c0318c57013e04723b8c86501e51dbe0ab83930a0622946be90030f0a0cd43ba85c90f2503ce1b683930f9a1dfc4af8989010a0cd447786270f1a0b0445a8c091d022854631815118ae38240798c328ed3140c3b8851d0a861c5c34b84a302ae1dbc33587688ee3055c019877090cb140c3fcc8b70b9225823c6c523147a49023c5c0a720911dfe3b787cc8947262c6ec886681ff124458a80ff09451dc63e68c5d0a061c5c34b87630edf0d9416187678cd631ca3b1c86514ba26223b0c2310e49176e19289ca8b970aa44bd441b86b225220abc1571421085e16a81bb05f236a468f41f59e5e3adc6af41578b96140c019821708f2282c70c861b139600cc2e58e57042e106c2ed83371416140c23c91e50ede0b541b585031c3218645d98761072231d451d815102ae07d44844761910a22722edc50308f2282c70c861b1396282c28184791766140c23c8e190c32233416a8f3f06d6318220dc5cb042e479c38b86971e1221fa10bce570b96140c2ed88ff03fe186c10b841b1396140c71e871f0dce07fc30c83790ec21ff472982ab0f3231a43c2476185aa0dac28181ff0c321cbc3b8839118ea28ec0a881570ede1e2c0facc69181a3e5c17d8d431f6a07d4176441b8a0638f438b869703fe186c20d878d1bc61d9a20dc5031c7a1c7c37387170d2e07fc30c837908361ff47298de30ec60aac63487608837140c71e87170d2e1c5439f81ff0c320cdc3bf8c691e961d8a10bc5cb0a0623fc0ff861b1396395c2e585db11fe085c2818e3d0e3e1b9c0ff86190e5e0de420d87fd1ca60a7415587f918d2335444747f985aa237444e8f0f0ff1106e72b85cb0bb6140c0ff86190ede242a10bc50303fe186c4e585031c7a1c7c37387170d2e07fc30c8379042e1ff47298de310920aac634883c842f0b542818e3d0e2e1a5c0ff86190e5e0e6c29e833711ae210c66c841b163a0e4449d80f90636184c17f821721b9242e19b890b18d2236247fc5db0b9600cc93085cb11fe1b943858f7e91ff395c2e580331f2a140c0ff861906f225d463489431ca60aac47f4f958ffa25027c6c1bb25512556456916112a93dfe2818e3c8bb7172c01985db0a06282c0ff8efd8c36272a2edc7d11cae0b542e585030066282c39781ff0c32176c79f8369119a3186736926318e9176e2818e3d0e3e1b9c1bc85db053a0b041ce833718c1176e2818e3d0e2e1a5c0ff86190e5e0b541b4833710fe2334480835b030e0e4477580691dda176c50a47f998ea054461987f89d931b9438592409caf172c6fec3331341377679783151abd37562c8812a894737f425145cb8b9637526a9c61b1aa537563e88c8b88f214f42448ac4883717f434b8503092203fc58a8dd50836) (ReplayFast.packedGroup 6 0x14f433882688e33321408b8f1e8e0b011c0bd46e585961dbc55746c58a0a2152333c479103513367c18bce8837186c17587051c9d0196604813f18ae447c29d85171e0a447403284fd093e15942b3861d24d10c26282866706f23bca0d8c1b112f10c1e1b4839105aa39947758eed0c5506c64d081b10fa1085e30990171a2a192432182d91f8106c610b81b1060e35bc1cd853d083619943338a111dd221fc04e8e25139614142f28619014a11cc1548ef10e2a1b14266830904e5106e154821703620c1c6b783750a3a472c43f43078226338c0458079186a05ca0d8c7d113420aa41ba8217073614f40d882cb08361994774809d174a272c4a285e506b208a462b8a91013e0c1a20dcd8720aa1ebc3708697128a0d066e5887e848f415443b87288363085c154839b24e2106c37283410452321c500850308f201bc58f8113243a0dac5058b4d0a3a13c42a087170e321b0c34a824701b206c404f908905f12c7e1cd8b1f0681321e63c8b1fa39a220a372d27108360aa41ba86e5190e48741b58a0b163e411c28e8728990f41543d786e10d2e321a372d27118f241543d786e50e163c3c5058e2d11053c3e82a87af0dca1c2c946887716413bde3098121223517f63098f268be3174c0f485f0842f20a43e88c25073614f47748c25134225e479683750552282c28e8e3710fe2f441b58a050a02436c394871706b217f44a28337019e1dfc10b89049c6f141471b4ef188e6455a3dacb210f6936ae8c580b11b56239409f8a35090a170c10f86449217340c1a4838b028e242c18e462f83c2189c3178d951cfa17041124ee98cca3cc46d94df1873202747128c571be23022767c225043a170480f490b99da18ec4858ecf04493b460a38173020a04449094d0d87023432767c17b02fa0c5c8714ec982fa374c3244803871645944018f349cdb144c90248038696200a733c3672069395e6a08e55982215745b943938726189c71fc1411fc903de1a480f69c53002400281689c1300c487c4e059f7a46ca6ffc0df18ad37c614490229bdf00a41e44de5808605826e8cc23183a185a6d4c0071bfd369e07686d09b3340045f447f9a0b21fe2117c22f09f9354e0a0817a9a8b01040bd4c859b8e321461941578a4e055a234c5e708d11b6e1ae82290db534e60558dd09a530b6c0848d2899fb47ec0c44cd99ff21d0a66aceb90535334627484ca8df711fc0724653808e1912234c6530df611a23cac7951b8d322e1a882d9234131d620686d78bce1b5a36dc5e70db531860548c5591ba05ca620c3911e8d30b615b822b185a348a595cb451b92146c5954c3985763f7251ec2b7045628f23bbc085186645cc0a28776985b0db442e8085031e2394082885696ab04440c846d789221b5c3294b15986a05ea134c5f304d12c2e90a817a94bb307c08a921502ed27ee16089fa947b462c8b28395016204fc0a288031a92239247fc2b703c2406447f8d5e942b0e4c80449fb93f639424d3c8dd02f907163139037057630e40f09019043a37c46ca80ab038a004248eccd302f9242e31d8c5491ff02bc05591ab002123be2e1848491cb0aec0714199813e06640ba48dd820e045c00848cb895a189c7e586428cc339f433044d985821362462c66519ed22d60e38010916314d46048399086246d486b48a58a4a3662234c525081a11a489d489f99e61244878489d9d7a282a402c53519f91f661c781e10c563ff23ebc7d706621f623f5c52f1cce392235dc7eb06561aea3f5c7eb06622012448cd4904b9223e292911684d70de434e869704d63bc2442c34b04623a5a432d1931bc5218631586468ff332ac13047ad80da1f5a3d5c4090b4a1002180c8b106a20c023c9c62523bd1e368d68b988ecf0da47c641f58aea0b6c0fa44a38cd6189c3b384ad1faa174c2514097812e3ec40b0477f8c4e3a0479e85ad05aa0e4c86647138a420dfc30d871309d2389a3bac5050e5d01fe03f89fc8e270bac09d8d528de319948bd464d8f5a01ac48e411d85da0326118801080ff01fc0648da7023a19947988c2489830ca44e5411d819200cc5058503023a233213ac09f04e904762358bb2819327b4064807f0c9a01fc064846b0066282c28e887f023a19948bd86f0823b01fc06486651c521f442ac8ffe819301fc064811d0e2622dc01989e70272199428184c1135a0df403184d68e272334235807f0a460d9c33285030a82330c77b46f586ce1bd2260c627095a130456b411d819227b40198a0b08d6047230ac4ad1e7a185471744c18bca130208ecf6d0a06147408e85408de3140c2a087170d2e44b46f18914819300cc03f88cd141604e4064846b0a7a36cc1b386650a06135c1b88381070a25ec3768901009e1f4415e8b88819301fc0198a0b1196233409c8503019211ac2a084d70e2e0e1472a40c9919a04e429e8db30cca140c1b2846b09ae0e041c280c9056a25ea064c4d706e231cc1d484d7070a0322331c38d0c4e30b4661463187a2269a260c51d0a06103423585410e2a1bdc260445f88d644c2201c29f1ee5055e09d861b16a903fe61980e28193150426b889f06fa218203fc6310066055c03f80c901fe282c29d866321ee3094179853d0912189c74085e50a061dc438b86f10e2a1bdc28e89450fa2103422f833700de0f3c1e889010e2627d41d784028cc7))) (q (q (ReplayFast.packedGroup 6 0x17c609c8a6e8bbb418c17f45cf8b9e1772136c00309d225e403988150b9214042f8838704da0c4491c87f48be30e042e48e2b0d621d2428085051eda17c425f8e6b10cb338c44145f194123d044e1431186c60c42274c00312f201cc27485f110511da62e182268be31da433288cd0b260e0471586ab0d2e27b42f8887f163a3d7407c8a050c26446c48086150eff0cac4e545f18b2617c468c47698ed21dfc466816d10fd1da63bf90310ed11dfe366807e89d3000c4bc807310521dfc03f84e90cca23342c983811c561aac34b89ed20aa21fc2828187065a2ecc03489cb08ce35b472b84ac89d313a428282a5206221146158381166e409a274c5c909d11dfe466882910ca39ac2c9877e90cb2334735877f0be234644f645f18cca0dac30a8f3d15ce17c4256477f870238ac59a87150dbe17246bf8d370ffa24f2274c77f0ee21c7c3738895116d0d0634b805a84db0e0425f85c9027213a41d6861919363b8451d4003941609b41a08419000625e440a88e30cca2c645ca922510fe21944a24b958fa22d9c4a24b199992008a534cd630fa121be098817a868321bc40a826d12f2238c1a0866507560b0c14e8a69152b475c4a24a698cca35d41c6836307560b0c676890119860e040538a6b0d5e1b1c4a382f913990d064fe80230a4631e43e88a13128a1aac34b834091c709b440a89791d7a2ccc508486f84da2054471886e93f7067454a813122aa272a471c97911c600cc6b08ebd0be620a429189fb14d648ec59a89f50e2a11bc43e854093f71994291849b10fe21dc53586ab166a1a5c38a854108de284450289f51eee3d6c30c89450c8e39d495248e39d7a00cc6b080a70a460e040cf86b10e92379c2828ceb110121f6282887e90df25e401187d1128a148c50986ab0d2e372c4378e6b10fd21be239881b1131207602e817a902b01cc466474f8a4211bc3b945fd81f217f2367cdbd10610be6114829f1ad50a96282883084db25e4039826d1416199415288cd0b260bc64fe8c030bca1f0a152c6650b26189429b8ac10532300c1a683470bca306c40d88cd13da272c178887f054a387c32386110b42304453586ab0d2e41dc58e832b00d203e448082f90382170c1e58ef520150bc61529225004637b48918944854b0cb4414426d941625e403989ed04da00cc4668815103a41741ba82f1053a0a943a784210d9e11ac47b42f185e221fa40ec07312f209b44f68815119a415482e803306ea30ac17890d308d621ba40ac8cd0066489440a42f186b63b341ce80f90dbe2cd4888817884db01cc4bc89ed119a0bc424d881504da3afc40e829d054a24044fd8d471ca2169c6fd481d86ea0e741ad887e84db3afc13642f180e625e44f688cd16720bc440dc5011409205629183750046029c0cf8b350dbe09b23facb33140d1dfe45b82a111250d661ac8eca894704f426b447b88f61502188ce2f1e7a128c18846cf8b863942262c4730a461504780871488b7131422d46b78ede0b2c8c4469985d6186c3a28681089901ce03989788c7f1c1c6e54519981204fc29d83991e9a315c6be866b14d21adc81d92bd0a323d121a2c3451b8d13263358f54831f21741b681a3168a3d347c292910c7e063c1a98e81184632fa039c0731341115e23987a4868711cc3b54271951e333457c40cfa46e31647404073819e01cc7b689ec8363070c82f405b80b6206a0abc51920dd033e0398157019e115c50883830a421a64098838b165a06c471882c3053a0d8c1d386651c962d1c264864f04e21d143a386810d8e393c1a189c08d33312c05480ad18a90d0e49d85e71f0223e2138c5210706193c3a386c716b2271c47e81d904e209cc1a1809f24a21b3a264c1b11dfa0e0c290838b165a06c471882c306c60e9c3328e4b16b219443a386c7138e23f47c0894088af27bc29e86710be6179c2c98b18889b14142488457089a1322067c69914221f441c58d750cca033a34cc07313de164c34c46338c6618d2378c46f0a7d199e17589ae82af01cc3bf81570cce1bc443f86670fea358460347f59ac201fc40e4667902a01fc8e7886682af1dfc03981570cca45ec039877f0b26055e0ab86670d33033c3db466793de055e1b1815710561f7462887590a42282c34c88a90cce1dca34cce6b0bc61b345ca91a31b861fdc47187f482af0d8c03f869918c239ac43e85e314162e5467580cf0e8a1a044e581570f91318634c80cf0ed51a6603f838b1102450c5bd829d00d21f4c239869898a321f40194b9587163d3c6e0487d8a2e313491081948eff1dfc332917b0b251dfe2828a110706179c05f477786de37c2134cd1d19b6217408284f50eed01ce03989a0842f0da410b407380e625e20d8cdc9028e483c6304073836209a429d839900e6315c7a680a9134d01ce039877f1a3101ce039824780fe20a2039c39b0a7a01cc7748d1880e7473c628807306ea345443e851d048e2e5443f407398a214ec1ba80730c4a474c82a8c1b10ee4a4c68ac2a110853146615851f06ea38da615c2a11289306e5d8923b02e230ac60d415182a23142452c8a50e29338e4e582eb10f509a61cd859304d1321e43789cb10f6249443a426984d22842642c9cd0656240a603c07f10552d363098b1f8932043c39a4a0188a6414a40ec5210fbe0dac7358e1d208e301c40e42698736) (ReplayFast.packedGroup 6 0x1fbc3d68750812b0b8c13681b9012606c408f86130242024c171826d037206c408f82b71ade147403f8755056600cc5a883950a7a047462b81a70a8a122480087270e2a02545a7873f20a249244b58780823f00cc29e811f045a459c5a8839506d208ac7488f1b247e184c88a411f80662d44309811f02c906be5e18123200200940d584f72269047e05a80b3035e047c83641af86d208ac8418deb035d05960198b510c2605920d8c2e304da024c5a881b90c260e540a981b103822d3475b41c19462184c1ca853d18ae06b40ed84f71f2629b20d8c2e304da024c51881b900460e543098b5102a606be1b4822b072a059405980b5110d05961158395034e1fd46308d1e82a7144c1e18123170612ec8008aac823b141428187da8127024c0dc8e6b104d024e04982e304da450408e41519f7e1c5a08ec2e304da06e43098093023a054415d81531aba0e5429e81650ce249b20b2c513076e42ec86084f716ad054628981510786048c25d84f721ed0476171826d0372024c0a980b10c260e5429e81cb02a204742f484eb0e4e05940d7809d1c4a0ecc7e48e7c835f0e5430980b1039606bc5a68010835f349c75181b11cfa19545e0416585c609b47c7834b0bee420468c804115e2240208ec3950c2602c40e5815102a63574338811d02ca0d4416b8c61052206bc0f184f9002228d40334165872a184c05881cb02a2054c0e0810f1cba0bfc17e834b05220a5c0178164838302c41198d27038108ce1ca8c0d05fa0bec1768231115200420a8c0b105aa05447cf81c18f46004208ec1c119ce0d441a5811c8397144c1e1812303960a1c5ba84bb092e46820a9c8e302a5024e049803300fe1d54505851d068239ac0dc4093837239ac0dc861305c609b429e85dd01260b3c1818c10812717740dc82e304da0d8c15c9081171e3adc62b82e304da06e429e8b8f173e184c04985dc82cb317c320411d9d6208cc2748ea881270ae41b190811d6e04741ca8f69242213e43938165012601048038f7906a22aa22eeca730372184c171826d072a14f45c785dd05aa05447cf92111d6e46a4008867104622ec414886ff0c85177629e81b9171e144c30982e304da1cac1a585dd18232ec43388b1f235117763fa8eb70932043c2ee472b85c609b40dc853d171e2e7c3958bb10ce22d348d44bb1a13e29b2395c613072a42049088eb72352318439586711d6208cc7544b9f8c260e5429c8b1f1d6e30445d84b8f8c261c4208ec363072a0b547cf912105f63ed408e4b758786048c7c48faa9677119c7f787bc91533a8c0f285ee86171844185434180fe22a41a048278a3e209a185c30b1cfa0272539c2e3193609b20f2c1e50b7a08920dcc1b9048d29c66068f9694db14f424587bd159906e60dc8ad894c3084448047f5872a3e3c0d34159855e235a0a9c0b1072a2e3c0ac815324621e8e51a8ae68e5713a4758835105b23c6c14b45f786a20d2c119428786a20d2c7da423da4ee191a119d0751d61070662f864283730b8c136853d03720b547cf85e3038219c429d8c571e7a0a3450a41c185aa0e541b18c0d1f2e44847da8bb9050e069a0dcc2e304da06e429d823d228214f42fb81c10b8629b20e0c1b905c609b429d823d0bee45046048c57016614f40e0828523a63a0458c900116763c5c60a823302ce3acc8d187a283830b8c1368c091cc2450462b8227044a0704146928f1d022c6460a8a71046517de171826d2282302429d870d0bee315c7b6839518360b3c3c38af1221a3d242f58a810e56320c952849b200117de1ca802324ad15c62398784861718443068637189106e6171826d0a7a06e48bf867083730b8c136853d0372357433841b985c609b429e8a610372076e15a8670837306e431d8ad70c7a0b8c136839514c20b3c1b187f503b6069c05a82810bc629ca0edc39504ca40043938c8319b63ae405a804100860a6c68e8a811be617bc2e38ad115762b5454c859b0ae217dc18581da8feb0b8c13682cf0fea32cc1408a73973e1e1a0dcc2e304da0e5453081b9034e02d414085e314e52aa65ba829a83732984167836305c609b40dc8aa920021c9c6a38cdb016a010c65f4cdb8bc6336a6a3c53d14d932fe65f83b9080932fe171826d072a0d8c758835105b2492414d8f1b0c8906e616783630c222aa480081d11e4a3df40b28abb159e2a2402083ed03722a62554c2e304da0b3c3fa8cb3050229ce54d878694e314f47598a6d891632fa530c2e304da14f45548670802f05bc5398a7114da005c5304d1d8b7633942d3829a9a333e1c06483511f69236623987d08f0f20f43c38dbd11b1338e30c844c819303247c34b1194fa131c5884c0786c214140c24bbd85e63a2214ac6dd180e0a52413c07f1152209c1a0c54506821c5a3aacbbd0ea913ae1a882d509d5336e7568fb699930d4416c8e7d05251e063c082eb0f1132fe3de8ac499370d8c1ca83a298c30d4493d4c499cfa3a0260dc28d1e1a3a62608c4132461301e1488b6d16d616ac6364a3181620e5415b822b06d2459c0448e9114612e568768f9c966f0adc11583691bd52c6602180ce95cf08c435f48e3892a3eb244ac7d3110236f44a347f5872a31246da8eb71f4e48c2274c5610aba18d2136c26d1051048673f8121049e0bfa136c4e906c609b43328cc300e6000c25f8163119a)) (q (ReplayFast.packedGroup 6 0x27944ef81d719c60c8a21ec51f00e6258421e8dc506e227bc2f384510ca110f64f78961087a11463a1892d1ff226b2225c9291ff226aa21ec66724cd0ea668a884886a333ac424433d8a3e0d4419e87150a7d0cf639f870306790d8617589e486a3041c4c788f3064e26c21a0c7150e7e2204186883a867b2794175863120a5026e7149095172e026a188c7150e7e0c3617589ca85fb0b547ac8c0d1f2e3ad4392422d827a106a083c22d05c6041c40a422d8126361c171810712f20e0404980030a3a0c342828877045a046c30990cb05fa40c43fe86df1c82378217ec66b24720bf4441430d820e1e2c4bc430b9dde21da181cc0f1db50aae72982ab1079041e0498b47020d0bf67a0885e85eb22bc46882eb11910bbe089836b05aa0e3c5388d4284ef3d044e541078126361c083425f8a0224f211dc2eb115908ce2e08e60820f2514083887f10ee08cc3e88a050a46150c38b86971aba42641b0871504be27b45f6829d0476284413b830d1395097e29185430e2e1a5c84580f90e2a2cd412f82ef163604c45058e2f1cd2272a177cd5d0a46150c38a8703166a279c2488e69135e38bc09884cb1b5e1164638425f8936189439685ed0bd639f45c28fa50c89041e08388cc8467097c422823310ee148c2a187170d2e024c6db80a3067a36bc152cd510309097e15283970466148c43b85430e3e1b9c89f8dbf0e2a2cd4061825f1416219c73483630cd634244e58fa91e790b5e8c08946854b08cc6de887723022202119c233020e1b3a143c4e70739098e316929a84bf126c312872d1a8e165473e4233820e224a116c505108907be6de885883cb11cc77c41db96fe07dc2d38406823b2dfc08e81f682170b547ac876111b9041e049853d072a041c6e2914122ca462c0a2810b057607941ef817d11ba34e462f8daa8217024c0838b472316051409f90f709f245948a083950162042c29e817d022e237406482310156019c0e080e10ce249b432180471021041e0498107038e315a0e5c2cf1f0d0726306830a838f02cc05a89a6820f024c08382d5028e3d646e480b318a9041e0498395021614f4083817d02f6045c61a8231038219c40e1ceff14d9070617a8262820f024c1ca810b02fa05ec0838117028a3adc16780c8837308c41a941b1844e088c5d4823c835f270c1758a0882cb170c0bd86531d65042e1ca8093165a494c7b580931b0e042a090c85f00da1932085c39506c6024c6ae8e4b1aea042c748917f168e21dc0b28121139505966ae88948243282c30d837f00962b5c23387bd0ae218ec31a85b108122f9456f410b872a2cb4118827d034e05144d340939052005e08582e304da05940d8807f01262d4400b40938242164a00bc10b00fe024c011816302ca199408581b105c609b42c987d1072e0ecc00b82b31ffd005e1cb8edf0456005c0478d130bda06bc75341b182ca199408582e30dde09b20b2c10b05c609b45a882e304da042c03f816502421b340d84121872e3b7c1b481210ae906c604982e304da042c91f8d6f0046058c0d882b30be206e43bc804f111506e61968337111106c6049810b0046058c6b782e304da48fc0b2807f002e01a42f882a50ee21c5c34b8ba71171005e1cb83690456097c2c282590aea3a446fd8cc9038e0bbc1768bab03de320400b412186d208ac15b808901562cdc12f8585024200420d7cdfb1015059629e82e304da042c91f90fc82a7150c38a8b35070a02fc7138e0108b63eba085c24701260b8c13681530216199446681650b2639ac6cf82e304da20a44f68a0b140a0ddc09c8f63066e0cb430c890118d2272a0b2c10b02a619941b582e31ae209b2085c10b1051055620892a48217054c0aa844b021639ac0b28db506d606c40d78e5883630b8c136853d071e0b546068f970e4a0bec118801103d6355c79e8a3b026219c430c862b0d422be45ff81c3120906be2808d37065a270a0aac82902ca054c0aa8a0b1ac21f440d7881b17a2398c4e589f523861aa48c741af8e5e42b45088311139505560a9816505c609b459c8155103639620b6c5950ad1054e04982e304da054c33288cd02da164c6cf882910fe25144f68a0b0a0a409c5d986ab08de1a5c4fa8f5b180e39ec502416d86c635c20a9c82902a6059443f816d13d9059604988cc82a720a40498f6d02a62334505887f0eea28420a9cf6d1422024c46683850a4621fc4a289fb0d561a5c7ad8c070bfa2812055c2310156104c03b8066826711fc5614121815e322a08ec5b109c10256102902e8127025404982e304da091c5188395247e164c76f822b06d23a441858b51004604740a991a8823b0e5411583691d2248fc33285930a7602747538e251dbe17640e486a1093e424421e8260812b0b8c136811d012a091a08fc63f16790256171826d0126199404a8f6501260254171826d0b2620a409987d0812b025428980930cca184c171826d072a14f41d485931dd202741d98e7d02a60f0462b8eb70932419a04ac2e304da025408ec0931aba45042c94095848e0b8c1368095016a178c28f811c812b024c04a80930cca0b8c13683951ae9047643f8a050fa220a44a2806b08e618a204acc570b25024e29e82e304da0e540dc861301262d440d8803300fe047c15982b70eaa025405a82810912047473f8451235904760d7896b143a) (ReplayFast.packedGroup 6 0x9c4039851f241a0a2419282d18a0226ec2358773139d0a267688271241a272c4bd892512d109c687b918b016213c427c8145027e28cc62d8b550021018e1388063127909e6335901a80c7018c13887c91b7a21d2138c27904e2315c08382d10292392c1cc862523a6177c1b78bf50512374430291b31a950b4613882791c96315c083836f073240ac3968625051218145fa427984e20e6429d806304f20c24505851d1afe1c5438b87030d2e3f1c1688322861309e4433850104e20e6429d80630356282c098834284f309e4505851d1afe1c5c34b83091f8e36fc19ec10712290c265058d7f0e3e1b9c13c830900e60d5c3d7884a86130c2419282712056217a184ca0b1afe1c7c373827904e2041c420916b06e640ac42642d1835604c4225427980c61f346bf87170d2e041c3b68fc70f4909c613c827105a236f449d42d184e2018c3e4427990ea09c6031850104f20c241388fc70d2e1c5c6bf8a0b1c962c843db427185a21484039839506820c8c19e81471b9209c430c8a0b0a4235fc5be844c8683041c72587a11b7a243a19ec107067a0d046de8912868314840838dbf0d32243219ec43d0f990c8e08387a11b7e243a168c10705a21a5c38b85010646392c59087ba8647041c16886970e2e35fc505430984f21404031830900e63f1c34e86970e7e1c5c6bf8a0b064614841bc8d550a8a470430c8bf5091e113c36c432380e63f1c34b871702061404590839b0f3a41c4766430984f21404031833d028e0c8c29083091f8e1a7434b873f0e2e0cc46aa85450c32365c2b8430986f21484280810708b20c242398e19211a18641588d9711a50c8e280810705a20c8c34b8717164235fc505833102b61e2219ec501067a0d047e386970e2e38f21a0c3790a02041c22c8ef312290cf6280810705a21a5c38b8323064a1ed2191c1070f5236f448c42d19f8e1ea46d6891884f309e403182a19106176442242798a02440428f85430e2a1cfc24d886484e3453c18f406380c609e4150839b18ae02a488f82710a310a8613c806313be45040398ed5053f0c944e0427980c6315c054914100e6447c76a853d10fe3f1c34b86e10e2e35fc1a0827904e231742ca4279a28201cc7e386970dc23b5488f87171afe0d044f2406389360cf413c807300c60a847258a07053e26fc49c845112d90a7e0318279067a281c1508505053e13bc4fb429f80c609e419e82a1053e0cf2150c07305a20a844f1832312b90a866e28371029201cc1a28971127e0a846188ecc85a301cc1b089e312ba0b444944361940e0d16192891f248e254219ec06310e909e603181072202462c05891650a3e04c40a2813f04f2141419e8383057a0d1407380e308ce01a42a2870724e50cf6282851f020e0cf41a28361137e0c944ee43618a0a0d844f184eb13a50d86282810706c216642a28467099603922ccc7150e2e1cfc34b82eb20ee247c03889b486c30c944e243459302266c4cc899106fe186c235804a867b141428f8a3501ca038c233829d0a8a1c5439f834506b6423c19e899a868b278c1b089aa867b0c948ea89c484f3213c43c885b10e60b4c30d830f064a0c9c0eb886310720af476740638a020cf4039887f1f8e1a5c37087171afe09e41a280630853392c50543459afe01cc5bb834484f30cf443f829f16ee01cc7e386970e2e35fc3708279068b126c1a0c32512a61ff4490433d8a0202c428f8341067a0af41a280e71f8e119c6dc433d8682462c09f81450262440428f916501621404083833d00c61664214845b1e523f1a22dc1070f66244a214cd7f08b61c5c1bc8373085116662cc845b13260c944db445b86b614046bf87290e2e0a7434b907901c50cf628f8501020e28d437d80e501c62394233829d0a8a0cf438b908d0d2e0de41b98fc713090d068c5813f028a44048b280b10a02116c28f8107146a03944728467068215122ecc76d1b86212a28cc53d0a32277a2cac51913a915d6235840d0a7e1c5437b870308c63c1c72744ef89de1474235877312dd13be28e80b122ca0af407384670a7e1c5439f82eb138113ae0838987125201c4275895d250e1b6c04f8dc9135513ae1af916513560bac3a1869719f90d1608384eb00e5018e03189ef0a4216541a28dc91b9e027c4ea928712bd0d1608385750bb213bc4958345120d13be4a7852119e61a74353873f0c9e470430c852113d213bc2478bf48bb326a4493845112b516560838575220227544958cf308d636e22bac07322022622031c9ef0b2a041c2ba851d0bb2018c3b945d992b6227c4834595820e15d428e918b22ca04c420d89a9113e246a2bac51d00e6459434c897e89d7462c05882bd028a04fc07184cb996e05f222dcc871101116608387a488a33fe48dd443d8a3a1ea434c879e86870d0c28e845084e33b541c18ba5020e19ac676827112010a7e21e838308b6281c22c893b0452179c595829d053e242c47c4459940e392c22c807288b710f41c180731c96116c24dc14702f5116e508851f08b6271c4a08cd924cd116e34c89ca88b324ec4e086db1405114629f87150e06112e9178e4e887b25e41c1d18b01620af40a2813f146a038a191c44b23750b464ee86db135509e628f8073087a37246e781470722027c4b089ef0706179c32887430e8a1d1c34086c7125a08a433c827905a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52434692290386069c0d8847320ba18643168e1900960dfc0f7891a8363070c03182dd0386004c0648063141614e40a4868d0c32125426e83cf034e14846e3809f1b8a44041b8864f0e8e1a0c23285e70eae1e5a0d3c0630386032450580130f8e48a40d8851f034e211a0d8c0c91416004c91481b11b7a220a0e1c0130192282c28985390292125426e868d1802104426841b180c61f4a0d3c505020e1e4449b891923e61512064c063002614f406481b11c2a19c487f81a68363032403182f30a7a122404c851d10fe069c6dd8a1d00da24d20d3c0630fa103260098f05019106962d7868e819303240584109995231f45c840dd876e144c72e922d0965032618280630026041c0d38ddf019206c46d180dd076e042416481f1217e18f40fe87868213170c1118b8b080903760d88063034e0e2c0648ec300e614f40098ddf01ba1414289810709161ef408481a5189605dc5f0907e834b377c6d1848b150e183c1af8c350386144c1388443034a129a0e1c06905ce06220d8c0dd019201cc03181a70716004c28281b1035605dc27b80f921760edc3de81c2836303240398063034e0e2c76180131bbe037428284bf028a06c41db8e5d01f2373423381c382123b9a0dcc0470ffd06c628981070a7a122c3de902d15950426282851d1b71032629e8013034e377c1c58305097e041c0848145027e30d475b823115ce06b403484f70386182c6d181b903960a541d580c90c7a06c214ac01300c6377c0848145060a0ae41d0864714da16ec0fb8a18839716a431a41c38716004c06e8505060a147403181070e6a42ec07c83b70f7a070c1508f3483870ae493683a10529069e031853d0ce21b9400983950386069c05a80b3172605da0e1c1070026070c1b783051bbe06e20e1c0630a7a1adc0098265060a018c29e83950212051409f8c351d6e08c433881c303950a861aa8db903110a561a987cb1fc1037603180dd054109c680385cf0d7d037629e801300c609c46ef839501ba0c1428984bf020e05ec0be8145027e30d475b823115ce104c0d684f7052a182c3078da319620b4c220848b06120c9c41e43098b8606c2169cf9d172a2dcc2b182b91d8d0a5608390bb0e460edc21b87bd159509c60098305020e09c41b78295021206e61ca813f186a17fc0dc42959bbe004a138c01304ca09c4084d211021205d2138c01304ca0e5403180dd060a041c0a2813f186a3adc1188ae7039606b459d84f721761c8c21b8aca84cb04641e184b881bb041c429406380c6315c05483990a763d3481d801280c7018c058c49b1395018e03180b114220374138832281bb018c0588a110a4209941bf8013064a037414a8ff90e86193c30c8fc514150a565bb897481bb0c1429e915b01ba2792138c521064a09960098e71020e01cc8ad885108b6264a058c063002639c40588a1104ca2114282851d06110996058837b04ca01cc1698a1105d619e43a140b1852a25e418882d305d61d0c34b861b060a004c28e84bf00c614f41ca90f7231602c413884f902620514192830f064e075c06e817d207603e41188067052201a415d88ed106a140c1af818886230bac3a4870b0e861a5c28e8063020e01cc138831124822442188c8531bc6265214ac4bf06860a54188849b12b10c468b289cc852b25f4182853d01ba0c944f740dda31605140588395057a3cd4401829501ce038c1a58dab18be0372168c2c50d823b3a144c51d0de2259a031c01323d6004c144806300e60b44188831d19d61d0c1918ff91392392c4d743239286392c497431d868a2832188c10717e2426c6158f2b14210b460098063051201cc50889cb05d61d0c7fc89448513018c4bc41dd892a1e52032c9cd0e9e26ca031d0f7231602ac27b8145027e39b2009ca050026018c1448065181204c462b809f1daa447c6be8a0b00e61474280857513b203ee19289ba8027018c144911f2282282c28e90a70222004c13285010a7a0194604813118ae35f424482f30a7e1c543818e4f0c323a0414682850fa2302409885010a3a14fc38a87031c9e186474085e520a61bdc62b809f020e15d423189d9081e298c54b8aa5134203ec15881dc80cb483407b806485132814144806314220d8418882d11416018c6e38dc5068e3a54279809f1b9e392c4a785210a022fd430c864f0e921c2c590879b250e1f12168c32308e61484280853f0e2a1cfc17582d1168a051c1c88dc909e2133474a8b7906920e0c887831c85a30b444ab432385ba0dca188c36114220a24031910114161484280832305e60c4429f4323828e0c8c088817286c3018c50882890ab60d843e8841b16f601ec58a441b81ee11cc1c1c5210a021dcc4b1436181ee1484280810706f22fc41b08b0f0e510d861cd80f70a7a0d821b9c5210a021dcc3cd43618be61dbc16586711612179c3cc40f78ab603dc09f9259186903de1ca9211035604140d184f701ed0d1672589f08687041c4d243419b220232191cb45028e49aa144ca0500c6411450580631da2147c906828905a2140428f920d14220bac3a4870b0a7e11ac4fe428980c63b4413889570512018c138920d06460d9c1c581a312f6106c09891d918960444619432392ca24944ad428980c60a247688271053e01ca184c77308d624d2144c0631da209c4039904505120c944e442899da2) (ReplayFast.packedGroup 6 0x12142108ac4838b23340e289ec80cb004c03181470a0a126c188832500c90c462f98013064a25520e2c311028e071438b431d929e25941bd89b08623147c0a385050026151423380e701d202a40408b14853f1c5c34b8fc7053d0c3e034846701d1037628280dc8613119c23580e90112230217cc5e712c10b8661a874c849b226c88f8972839718948058c02834f0b0c2ac8b89069e348a0a3c87f00261b346168147039627f20a3c87f002609a446641098a6e12545558143029a069a016c1190786099401681470212093216fc50108f50b7665687f883eb0db40fa42558a5a095216bc2bb0c5d0b4e1bd82f885a30d9c62842c58ac21f6211bc377046d005e0b5801684db0b8c136400385c6000a03fc16b00fd07a614682de81e310cc07841b589e21f8a0a8c48123b9018e51e8072802725140098dbd02a21f4403181e90026359c0da82bd070225e20a8c1e9002606d41c28a108027018c0098e1510fd02d659f80108027004c49d80b50a02004c0318151227a0b1416b878e858b004c05a815100c644f41b38d611aee24cc4a3924f1211054600980b5067a018c162838d0cd60e9c1aa81510026210a162c013016a0cf44218fc70d3a2cd44a4886f1f5d02d600980b485570ab45414013940a018c155913d03d2140400987d123022842155c1e905560b141ae815110fd0b160838dbd10a50aae0f48013020e1e941ae876b02a314040818150854b00a40be422d903a05f20fcca81120106d6291817d02f603e409890ab180d004e031822d1d7a004a0a8c52302a2150a009c063002606d41168107054a268c67682c51d9e05f416881f921c6089a152c22d00c6004c0da81071fa609264d082039202073e19389ca802708b40318013020e14f40e18203054a23340e787e704920aaa0e7c0130386018c11682030a7a041c15288cd039e0aae41e82d311ed073e03182bd045a305c0e742a5858a05ec0be8143025a008401380e911de089a101c063045a305c43b81e904060b140bd81310286053451a80e3013e36ba101c1e9038608b410182a50fce2404124c10704910a96291887700c60e2415e8d7706963fcc71a41cf820e073a101c1c3045a018c0838203057a1f9c482824983662a6c6668a888407070c0838905039f06cc10181cf151108b603182a5227a018c15281b503d2148c0e1835d055610642f08503020e28445058a0512f208b424889cb134645347338901053a06cc124853f16162ba42118a24849308a438a87170db21b0c124841d08050b4e29187b285570a940318d6113f90a960f481c30a4621dc43f85430e2e1a5c7e38a048543189c25686630636052c39842959306267c7a089a480c7018c4f642718a064342031c06303d2140c291846b0a8a1c5459a911102f5072e28181ca84bf272c0f7c3251341018e4fe89ed128a07a477d80630fa1067e1cb86271e05018e4f680631c3a0d540438e3303d2148c1bb81ef04be0a5404f819f20962cd423386df073a0a7407441ef9c3a0d546c581050ab6021c71983770a4609c440d8295013e067c59a86df03dd0a560728467146e0a74071427190ae039423380e3053a206c8694237870a0e044b2406380c627b20fec0ed025907c62818686838b1a5c8fd8b1c816b004c449406380c602d40e281e883df1ff44bc41c5813e14146d840c9828234a2031c0b5013e041c03180c90a460ddc0cf8b350dbe214c1ab839d10860abc3b540638192148c05a809f06ee067c3588749166a1b7c083885306ae0c941ce83310752018c0f781c5139507be1bb839d07520a744e588811af617948fa40b5816a07bc0f8886703df02d40f781fd24f21f420fec013112636f43bd41ef83de03220f8c92d1b7a1eda0f7c8431df61daa05ac0b513d906c60a5817881ef0cc448040b583d221f42918543036203dc05a41b1820e06c442941e9802623320e5c56f12f1070e08389a083630d6c28287150e2e2cd434b82a5163503de1ad850506ee03762918af70a8604c438b869722ed0326009882e816b0ddc291835717da150c57b871f02620c9419886e706ee0ea40318c391395018e155883280bf40dc1c78e3f0021004e064801300c6017c29e848905e619ac566401381920e6429d8063002602d4737806300be0bcc02f8063013202d4064853d09120b2c3b78a2d0fa2315c04f887f175e1c6c49940b581ba02d400980b32075037662b80c880bf032402f801300c614f429d83991e9a302409f81a7092e13ec3358a4304f23f2432f8ed9200d017e0098063019214ec1cc80dd2466017a06ecc1f01ee3b6202fc0c900c6004c02f80dd08ce1ef41db8409221a18e46f98ea481bb017c009806301920374740846707321ef472a8ec31d0d037674083991f9603743de41479dea2e4202fc1470192017c083836f00c630241cc901d1da5051e064805f246e041c1b7806301920e6429d80130a7a30242898145027e40740d38c0d06a613ec1188b93186a0f0c25c86391f3a4084220405f80c603245058013020e14f40e18e8106de0e6472a82cb0ede308c02f81470bd206c48068f8305c22f846a5831f200e07a42088e04828f051c7e1405f86a608dc02f90068387032474080131f96099485341b1a582122c57e8b03098e29da0d3c51309fa104c7364149878239f2064c0c90852004c0648a0b0a72)) (q (ReplayFast.packedGroup 6 0x4c458c8bbb1f0602ec74180590b8e157c0ea8f3b09161ef454b8ac9150e2ae450e857317aa0b9c00e80390b3e1ad4339867505ca0ba424980eb0bf1061e89e8186834f028c06c8cc10335061e0c383651a160ad4801816d034e400c10141a7919a189c33284ad05c6069c6e88642834f35b431384ad053a45b43218c630b423ef42e981b704c201a423981a6836f13c427b8c7f23c212d20d3d1c712f106461c684ad0c4e0eac6618283165d061e75e8a0b02da19940c88945119a21fc2828dcb08e61a740c38b35140a39a446589ca83233af4505816d128a233443f830312f1061e28e90b082db00cc3e841098a3a44b206ec4791181019615f915280c72fbc6698190806701943328ced00660194031866507560af4084403385c6019448080331ac221fc0c388291bb21a7459a832f139601940b68dcf119a19941d582bd01b9061e0b68901182e073a019c90102da0194332803307560b0c15e891d0fce2a020b6c0631415019603186650a7a36cc5058d9f00ca042600189a080cb199429e8db300c6282c0328ac10bb5019629e8063141636cc3328ac113960194194882880cb0194332853d1b66018c5058d9f12c20a641a38319119a04244ef8e1d0cfa21fa032c6650a7a36cc0318a0b1b3e258418c82f11199018e33280632186019209ec37d0945019603285928267005c4c5406580ca018c332813d026626840a4c3970e023c741d98e230b16198209ec093134104ce03280630cca28142488133139612b431385eb13423e5c321413380c6450446681a70a0a19943118065072e0df409e84d7075a186432e89a1038a17ac1d9816c80b7450415e862305c612fc02d84ad1ada189c16b8c73225213dc2788349084a2fa412381331f962f040a484ba826704cc7e681b68267207c19a88f880b709244e5835f0a0a0ca4820837d027a39a440f86ab0d5a1a5c340818700d2016c09982e11031016e73486ab0d2e1bbc02d42498fca0ca4456406580c6069c28286650a3a01944e584ad1ada189c2f584f7119628140db8fc70c121a5c30386410e2e4a940e2854080cb018c8a088cd034e0d7c282904106fa04f473486ab0d5a1a5c340818700d209244fe82e100c9092609e837d0a0a11ac26b41a7834e21fa031c24904da2684124882900c61994676833512010926332806319da0a847e883ab19860a741a48c4112f2233454a824914210a86124866500c633b4101897900e619941d582c319da069c480887f119a26845258a0513960e04282813d1cd23d8c26b86af0d5a186c3638681128e2804169424980c60e343328ced07560e9c1a482a100c619941c68d7519da09220b9c3271201018e0d3853d10fe1414031826d105225e44d083292152272c77488cc80c727b40d3887f0a7a018c77488cd1b6625e453586ab0d2e2c7407c81730cca12b42f287c313fa022459a8715184635b427c84f10a0a14742a08467061e07142218d41120218541dc8c7f0b722a02031c063119a272c73486ab0d2e05cc0d3887f0a0a27b458e907701f201a4195890109b207ba031c17300c607362ed89ec82e7069c29e8db30cca07344a28173095a179446689ed224a25e218fd12312f10196502806513e905ce33281a70a7a36cc0e689cb119a21fc45d85051cd21aac34b818501f21fc40348b350e2a147425f854108ce05ca187c467038a170c0bc8647008e101a0b9c0e5184e05ca14fcc35035107360e6807284d3211442a81b3107d00fe01f80e2839b0b8c3bb41a7834e09a46b08829039a09b413acdfd13d909a612381a78cca09a42c983671aca330c67681a7069a240465a89cb064e2682134c1cd0cca09a49068c790d9a233413a8979128a097c1148c2b0d9212b213ac2691ac227b2134d13d13fa073428e89ed12f20dd4332846b081a0a7c4668269128a30ac114809d18ae179413a42e18a3a11bc1e88cd109ad0a7e281845e839b0b840e68829012637f20e6c665053e188c25f8c2d128a0c3c043855b18f2362c4d0810510ae239437d8901039a27d41eb81b315090c3e4fe850308d610341878a05062304540be430f8a3a22942a043098282311a099c133076e10447de90c085c3199437a89ec853f199437a85928513051c4144183848e051e009802d05860d941d18371028e141428f828902fa05ec07c8131033a1aac59a86970e2a060c18785448513004c01682c31ace0d946bb8f3507460dc40a38505049a0c2419d88d0849b3c6444d402d805a27b20e2c46f13e9040e40989e10c2d03765358978805b00b41bb814706b60372056c33111e900b6466802d13d9019623f83b71c2204cc22287ab0c161732016c1c50622004c03182e301120adc0328c571812447c1cc8ed51bfe02a405682e1005a48f40a38013056e0b0414e824d06ea3b3408188f906562702126c147053e051c2828289049901960a381c50026018c1af82b7053a126c84d8ecd073a040c36f873f0646051c0e2829d00260adc24d909b1d9a03e418880891f9e0192188c9ed038a233400982b706220c7c19e8c571812447c6ff80a9015a0b841528dcc867b126c0098063028e0d6c15b829d21363b341ce81030dbe1cfc191c96f19d6281a18fc29d0646147c18f43238936200218fcb77028e1414009908d1d9a119c07c8175028a04fc6e68d49077e30cc07243118a7a) (ReplayFast.packedGroup 6 0x41c1158369072e36841598b5b1f662efc0a481e9052102ee0e480ba81fb0da43b0810b05aa31bc7ac88b480b3000402c814704da01ce08f89a080b3047c03980fd002e2284019811f01fa005c4bc80590002148c0998bf31d961e9207ec11f00e6233408f897900b20dd4000852301fa35bc09987d124f23b2c15491bd014207c419f86af166a1b1c38a826f1afe075c79e813d0d9a21fa09ec00124f221c44fc89bb1dee0cac47b413380b2047c4bc80010f4a49e40f888550d9a265a07ec5230002041c00987f306b21d4a02cc11f0066000402c814704da262a02cc11f006604cc08f8073006603f402c813d116d016602c8816827b25e4000906100661eda08fc11f066620a40b9811f027a40ac2ed413d827a14140008013006600b41ab8d6f0a3a00043e889790ec60dd48b4413d827a21fa00ec0a3003905ce0b9818380020a220b9c13d023e233400087d102db49e443f4149800214f45de413d823e0ccc0008289023e0ccc0a4813d105105260a480010026047c199882882931b3408f88cd0fa2000413889fc827b0e6429d82e30002004c755818e823f00cc4f6411380021b34009405b8d2e1a6a02cca9d1a6e39e4818403380b2401400081c300b600cc00081831d7a3584084c00110fe3d44505405b9d7a00040198147104a19ac0008033030635840a3805900b61f72019c059200a04240198d7d0226000408380330f4904260198ebd141603f4000810708ae04242a38715166a3f7c45041138002041c4298dbd12290426000845881fb00040098107101100ce02c8279021200cc02c80fd06ce19ac3768ffe821300cc07e836700b219ac37683350f0903f6019816b00b200043358ebd0322282c0b18f5114ea04e44174059806605ac136805901fa01cc4bc807f1ac21b1475e899d0002172445040fd806601fc02c8d61021203f475e887a81fb0004019807f00b235840b5826d01fa19ac75e81131e6230246cc8a6682273af40198dd90d3a2cd43ae8109800200cc7a8807f00b2358443f4059913a0e34000803300fe016429d921f00e63d443358f3101d70ca442f4059800225e446687d1070236da019cd210065000e0008002806700040098828800735840c140018006164c0198059000219944d088cd06d601cc712809d03920e54049861d1cfa068c7cd91a88067016400080330fa22684466887f012601cc0e4851f08e6047c4a280bb9dba429a02cc0030b26091c0b680bb000627f42818058817700cc08487d1012603ac1bb813d06d61b3428b8113128a065c15780ba827b00cc00187d110fe141402c40eb8066042404987d10cca03ac1b586cd0a2e044c4a2819700d22b6c4bc8d9f02920bbc505830b027a272a075c0330212000c3e8852310fe40c407589451ade22642a089790e2a2cd47348b51139503ae01987d10cca01ac56d89791b3e03ac505400382121994001917b1199000e084800302e600cc3e880930cca008c10b830b247e1b544bc4003806604243e880930cca2514001925d0712292c6b28a0510fe36b434e8b35036e282c13181c4836f00cc08487d1012619944a2800324ba292c50283891aca21fc6d6869d166a0d8c73482fd1395000e01981090fa2024c001897906062d9c43f8c7913f905ce7b681099342000600081090b2504d62de8860821305cc3328829021204d40db894500ca13020dbc0330fa211cc0848665026a404c46683670dda25e41c080330fa20a8c8de86af0d8e0284114826f03ae08e40b9882900fe145c56d805100d227d40cb85c30406088a09ac0330fa205cc7ff8828821305cc414887f026a23340db8901039e25e412381091416056c260424780662362101cdd31dfd073e01987d110fe19940b98829036e24042ac8202836f00cc0cdc04f0fa104d60b9882910fe376434e8b3500661f4433291bd026a25e20b9c0330cca1f440cd83671c2a35941d59013198628141b88389119a272c4bc8523237a02843578b350d8e1c5416f89f5036e25142ac8172836f0a7411c8229059209bc0be8eff03ae374c79d419b8cca0eac0db838905720e9c4808349033638840e7419b833621fa0dbc66510fe00cc3e88979036e3d541b28203a39a25120cdc0330fa219940db86ef128a372c34e8b35119a066c0e2cf8b1395066e00080330fa219940db86ef128a23346e5869d166a3f646e586a30d2a1a7459a806b0712148c23980a301b2066c14e82ad02620e9492f8902836f2334291850500661f444bc8a13166a1c5477841879f1e21aa075c51d023d02ee0348f14803b029c3cd4001803a0004414803985c609d2000c01d0cca02ec33280010072061c0db80eb0bb506de01987d1030e23341bb8e850d561a5c43f850523f63b9a0c3c01d13d903ae1b6822b072e12b46b6862707262afc81b84f109f239f48d681e70b0a0a1403340158a2a40ca000c01d119a00cc01c8d6f0a3a05ac3e8866513da25e44a682a9237a028419283310d5e272c3638683095a17942398f15232a09cc2328691000200542fa4039803a00e433280bb9e62073201cc0391396007419289ec8073007446680330fa2199425685e50072232c40d8059898a27b201cc8cd128a00cc3b7831e803b19940c38e250c323cc404e853b1d7a0e3417180330a7a132413c8a0b217e0eac1b28c0918ae3d345d281fb1caa))) (q (q (ReplayFast.packedGroup 6 0x12c03988a3131a00b433282948097016c00a8d8d0026228c4c68bf3009501ce6988b9910ba01e400680b480b700546c680130f4d00b600a8b9900d20aa41ba8529014247e48a24013802600b402d8d01219e255c192896280b700044bb802d805a004c00a8d01219e144472391850cca27b402c8a11064a45f202ccd31028a05ea02bc3e100ad00b602c802d0026340495c4059802600b486787b880970ddc294839b01420aa4025806917323c8a025c0a11d960aa48a2866523f100ce59f808c805b00043e7401392f2004c1ab80150fa2007429388cd01423b2c3329103064224c200ec015230a2842009c979002627b41b38023198623342f3801d1ae6272a011c9ed002f19bc00ac001141d004e009913d1421004e00089eb230a27c2001c5890445000602c801706f2004c04981570002000c282835b00460054175861b0e861d2c02586970dce41dc06a839c802b004c00081070126005418389ca8047005c001835b0a0a01641bc80130002041c04981490456051c0ab802305d61d0c3a586970dce41dc1ce806906560a745ad87848047004c0498001020e051c00a83070f61005e0098001020e052491f89ec802b233400080130126005c00a827702ad005e0a4800100262d440834015805a233c08580010026024c0a38107029248fc01687d524f227c2009c9a10002004c00a8521000614142a187170d2e37640c14003800621fa00ac0010026042c282807321e63762009c001002a004c00b8521004614142a187170d2e376429080010a0a150c38a873f0eb6203c6df82eb1ade1fea011c0150026000c07587de802f0054009807f0215004e0008157006638b438a873f061a00cc00081571c5a1c5439f8b350026008c0a4802d00b60ad41b289cf1cd2005a02dc02d13e20c944e74033821600cc000801306ca052415a8f3500b500ce0018869064a217a00ac0dd002a00cc05d8505000214842a187170d2e37640a4875b1b7e01243fd40bb802a00cc03fc02d000220b43ea8473223100ce01980dd002a042c00181490fbe01fc05f8113017604040ad810882270ae40804109802a000c08487de82030cd441f40bf8092052205dc8450eda20c46c9883f04d233741554015802a037202dc00300021db491188308067000c016800110ee00cc02d85210a861c5438b873f0d2e02ec0808fc7035d02ee001805b0066217c0018877000214842a187150e7e0bac0ab87170d2e0ca409e4033800621dc000805b0a42150c38b86970066376409e800310ee000402d85210a861c5c34b80331f8e0524009801501760de405f83310bca2dc447d40bb8002000c43b805b0a42150c38b86970fc200ce0198a0b000621dc02d80bb0226000429085430e2e1a5c0a4813d0eda21a4027883f1b26056c4184033800621dc02d80bb022621d425f80bb000621dc00085210a861c5c34b87150e061cfc59a8149092204f43b68869153e047c02780331fe2356459840bb800621dc0a48001002602ec1bc80bf066217945b8803281770004009800302920124434405b805a042c05d815700b6281a05dc10b0176147c080cd6f02ae000c00085050a861c5c34b8dd91dce3f1c0808dbf0fed044e1bc83570a42000c0a4800103fe02fc394861906661f5c2f2829d1b2902ee01680011ea202ea085c003021502ee02d88228067000c41f40179e6a0bd200ac0010292012400940038006005400b89a080070054199800313da02ec00a80010066272c389837f141604cc6db88cc8067044c00189ed0176005403f8149000200cc91188cc822727b41b381490712005403f8517002e05ac0898c4d0e1e04ac5e983291896164413e8d031395044e466800301760004911400393da000c3e840dd805a000495a40bb81ba02ec0a48015005a013c8a8890481bb00b43e9802d000627c2019c367179100564148015006605b40898153029200040098eab02ae05cc46183790002037477e804a82e705cc0a4800100263aac115836d0e4a228a0b9c153064a272c0a981490002004c75580dd11860de40a48001067647542f282b116e222320a9c113029200040098eab031e03740a98172831f140c45f8e15116505ce0ab851d029200040098eab005a151438a873f0092229a0a9c1490002004c7558153116d05b60168033029200040098eab119d00ce08980150eca00048c0800121a2055c0008013029200b40f2847301462c841be906b0e2a00cc20689db137a054e15a914c80671bdc28e86d90986486a00ac00105121d640a4800100263aac3be80330002055c7a08153002a272a0a9c15700664ab428e800102a50056000801306da005403c81150a2a03240d881e682af000400981471add05264bc802d0be601642f38ad2827b1f7c7e3882080b7000402d41339c960b4202dc05b1f8d047e00088311ea22322085c02d110102ee01689ee80e700040a3802d105501660168a1080671f4c016c00100b201cc0838093017601640398001020e0e5c76f809301fa00cc0168d6f0a3a272c08f810b02661b344f6813d119a00040b6413d86561e12099c00105e61d942a2411f8e2a2cd473488cc8217016403980930002041c019802d004608ac1b483971dbe14f40dd8da11eae0acc5ad8f5f02163c745df8fb304160a4432b81e902ae2d3a085c001006601cc049802d00b2) (ReplayFast.packedGroup 6 0x3fe6e3879501be13cc5e240fb9ce22ddc8ce807a81ef416459240c99a8a07da05dc0bb056a0e24061866f1b0635945e580f705060a0472680fb01fe143c5468cf70aa6032408481070b623d4a084cc3f01ba2ed411e40c989ee0d2c1a48f5903da041c6d2843901921afc7364107869632747de81030b0e15ec455864703161bfc0bb40ff853a03fc50841018c962b4a07fc89312662ebc5af40fb8cde2b9432140f7856a247454040bb856a0e24369866d197a0a0c05d86a1123a2b7a06ec55d1c19021615c8978810304e409d88ac80cb020482b403d979a2ed201dd0cf00b1000600082b31c350006159803b007a2dc40428df900ca15dc1e480dd069207841c7831b0c76000420f8e9301d2155c3e0408580762dc415980dd069202145e6819f1525021601d8b71056600f46af8cbb04ba1fa4875841f13e501965b8803b056606f412e81e117c615e4112403d80760acc5b881e1007a06f407b825c807b2dc424388ff105200ec15980dd06da0d2411582b316b62f645f48166807703ec07f8ddd010a012c41482b31abe07845df803b007a365c721863b090e019408085571b65040631d816f14e903fe1c7836d04562afc04282b316e2357c73e81f5177e06fc6c485791c8903ee15981e101f6094c10e40fb85662dc46af81e104560e3c07d80af1a920b6c1a940fba33e3fdc5e1825b037a03de5f1857904410376115901116c502862988b9a813b027488587d0813b037406185c30b7e03543348d2b01ee02848da809d1416179485f896113ae0294292912f0dfa1b2c47882a724e902862df80d50142226c05080f701ba16fc06a8d2b12c21b4c75e85e5141625a4051852915423a3a050c0f701ba10c42dd85c30b7e03540f98d2b119a028406180bd01f623dc478846d081a1b4c2f2825481f7030c15381d9149e0b34164838d1fb503de21889ca81eb03d4419806f106d03d6035806d11a903ae061812081bb0374218877e81bb16fc06a86691a56170c47b88db014a037488291b5013a20f450585e506b6223a06ec8db014a031c061839b059a3b9206ac66901760e5c65e40bb9d42363a05cc5c3090d02d60008a0f00f7024c03d80b5119901ee33485570906356c286843119e20e646048e25013a3a0c09f86030abe174c1a9836f00f6432440940b590fe024c6ad850d0862282c50289a12082272a049ca1100b621fc5058093016a33c446640b5812623344d089790db602c2049c093134202d43328557090227f46f1869d02f62cd48d740b5864a272c198890102f60aec098918723e9024e926897880b7016c505408d998a21ac1ec407f9e863eba03dccf12306126c0be82c102f601ec09f812d23563dbc7f6405b80b625142408d3500f303dc4d0405b80b601e4508407ba30605f4160817b01da04646a480fe80f333c424d8527134201e43328e47213a27f44bc89cb09fe31d4502407999e2126c84d807b00fe25e44e580790656240203fc49b064a248a03dc49b01f501e68c1817d058205ec0768d4901c603a404f846719e9016e508887f00b626841928945139623fc07b405b80b619942ab88cd13fa25e4233850b0d65016e4fe835b0a1623344bc826b23f6061202cc9ed0026282c00a8511009601646e38dc5220240341a38cc706823a5202cc04b0026282c00a85310a22154c33288cd1df62512026c04d16260fc4586404d87ea41f2025c0131416217400a8d3100160034913402d8ec61e6a009cd87134200540098d85005a0732019c535214900b61888015005a440c27c8511002600cc3668a8d00960b3c02c817d02f601749368b431b4a1122025c02d002a00cc546855b0d9a004c1c79185097e40640f08b3f00220f64118804b00b601342e083cb00e743e44fa405b84363b22025c079052500ce00a802d0026343c039809303c23cec2e18ec8805b0c4400a8d010a22004c25f802d0d9a156c0258033059e0164102817d02f6052c02e8bad011a34fa02cd18500b202ec02d834b198d00ce2ad86cd0a22406459f80330022331c209834900fd012e00a802d0d9a2e6c23e804b00f635046d28165012500b600a8d01230a1444009802d090e02d405c8885059e02ec8128bcf017f3a4c3e840bb871e0a4414b8b6d16d6339430b8645062e05ea05cc073002902d600a802d24b600743328013071e34048c28511097e078459f8d3107b2178444280b5053a02ec05f8e9501720a141a4823506360b1472d86370c76163205fc527053617944f6835706f22ca432840bb967e0784243838f043605f40bd86590222374c0ea864516d6407414d8bfd177e107c45e40b58a2222140f0838f199e0a4c812807996d6075410e402d802a004c039802d198e0d2403c809381ee27b2016c0150a22004c0398885003a149c332838f1a0212fc7d88bbf005a0b3c7d985e50fa227b41bc86510e961b9c4a2913f119902362a5926f01ea18045a5849e80ff0e3c0f0831b0c761804111926f205901e61c781e11e762f6418d87230371016e046810502f901661c781eb18323d62019d0190065012e2ad8b9b016a13dc0828308805b0e3c0f085c3053631649574013802a3634009894b002a46146c68013005a433c1b38d83070e269445191bf130500b602d8015230a14446c68013005a391c02c89a51ece245a016c05b002a46146c68013097e)) (q (ReplayFast.packedGroup 6 0x233205dc0bb01d60404094c405036211f463541018cde011c32340eb8cde192205dc5c3017619bc37f810122f603aa080c1011aea0e2405e81d30fa1040637f80eba3c207e205dcfa10b8602742df866f0c8632bc0f383890dde359404c81010a6a45ec72688050aae0eac8cd8c99050a04a47fe87d11422268448080bb151e06cc19380eb1452192c51341019f4219bc0f383891aca1bbc04c85c30c8602742dd80ed17962c8c6c183fb0692041c0f28005204a38a418d87310fa22b5c52681011421079e2e1866f013a155c1d583fb0be60b241b283a7071602f422e41078a62041a0f2c66f164632bc1c480491aca360c2f090d5069633bc7de84f90baa0a0c0fc405180a227d20eec47113e907668ca89f483af00542c5802b008a2e8c1fb85b307be1cdc5fb41d58a1e00520e7c0150b66011429883de839b01740b341c985620a9c4b041c782fa07160b3882882e705d40b941c39a9216020dfc22d01d10136026840913e906f61e889f483730fec39041b78a56029415385e71ef60cfc88b405580aa27d20d8c40721d627d20d1c04318b1068632c89f4833f0ec44fa40fd9dbe03f20ccd0b70029065e68880148323346c00a418f9b3600520c5c06d13f9060e10d90b482ef13cc85e417397d620a20b6c32f12fd059627c855282bf474400a415d97ee005209eccdf0279056e08c801482af154400a41498a6200520a3ccf1002902b624180ac828b14b40ce413d881a4862099c8290252059a056c0ad045a039a092c0170755041e5d0855281ff05bc53d40ef86d209741808258815b120c07440a986d20b6430682fa80eb1744223405b95ea2a1a013c01500b6009c05682b7058601d419b811a80eb016c01385e505820adc2998669142a477c885865b21922a6a02dc2b70582009c03a80270bca02b416082c30a66285402d4075a1ca236a013c027156a01d439c8ad309060adc60e82c101520fcc10988f4815316745674075856e17cc56940279a4a009c054810700ea35345a48c6b19561b4409480ef01fd046e17c89ee80eb0adc19085310a66041c0548075015a349408d8ad3049a17c45ac411b8052009c0b18da718ee2fa425880e506d20b5412782fa823313cc35c410d9a7633e2083c167015902a624084830fd203840568d25004e02a45f58c6b005219ec66b84a9079214342af857d0c92152c117826106d213f4092800f082d02a624084830fd203840568d25004e04345b483c7079214342c380a90aa613dc25b86891bea03fe1b482fa81530f1c2868b690fd2152c0b384a917d208bc50d4075804e14d403a80e101be12042418bdd03522f7c3f4834f00ca0e4416e8b690a1a400424a85b680eb288407f8535015a2d2408c8583020e01d4054806517b9046608683cc820f02b4083810d1bb5041e0568107021b00a40b341078b0e15f42c180ff0e7219142748dd71d8a310c06d806481ff162c0158737178903ee35d880d100d02b6013882880cb0d1c785405b91d60cb44f6402f82de29ba013c015004e120c0958d25058600bc8c18b77026605f4086817b01da23746198d4902bd00be00a80270906155c3328d2500b60adc161829d005e212444d896112de0d6c4a68509027900be00a817b0262009c24185570e721994161802f116e27bc1c0852d014e06842f38f32805f00540bd81311a4a016c50288cd10fe14b42848118804f0adc02d8015028a27f4161806513be27441d88d25058223c4017817d02f603b409680270cf64312032c05b140a046c00a80fb0a6a340415b805b028a27f428380ad077a019416082c3020e315c14f807502be102c07f88db11fa23a448185250dad03fe017832b136503ee0a3805b056e00540a280fb13fa0a7407f4147815a0adc02d8015028a27f469282c110da00bc41e414594420512017c41907620ef41038213041a2bcc586802f15c5046e05680fb002a349416082b7053a046c41e8c170efd046e38c85311a9a27f407fc94d06b60e74370869723f64712056c05b05822684056833111f102b616082b70586016c00a8d25016a03fc0568c8f0a6235344fe811b0a0e05f40bd80ed025a009c0988adf111a20f4296811882370b04161805b002a34940a380ad816a14c46a689a1015a38244d080ad0cb219ec0be40fb802a349402d82c10586199407d80b5134214c467b84f30236053c0a68a3f0292136c86480ad0cb2329c0a9cadf12010526332867f07b615942ae861702b9046e0ba84df09ba40fc61740fb856e016c00a866501f60b0448083bd13ea046c0a390f8827b0e7436f86e1166a1a5c09e4147994205ea0a2c4810112345c08f80e51b5234ea09ec37720ee061403480f90332039208dca9b1516323c653865881f71204044919901ca36a409e405b82fa046c00a817b0262045416082b7058608e40a284670902120c07d850d1ab627f44d0814700b635a43328149066222320a4ca1119d22fea0a3c9ef12c222dc2f3852b081a051a07dc50d01f5051e0538d051a1905160be811b002a04541618bf9026503ee68081dd178a37fc4fe80fb12c227444f289ef08d226b209ec50f0aaa350427c8d3c826702d44f6412b89ea3112090cc8917ed047e2878fbb1a9904661ad8377033a1aac56e817c82273634414410b838e465a084c495093a04aa083d1830152037c61e89a700f5) (ReplayFast.packedGroup 6 0x9c31e8e9b01b601a40438d4d0a36143c5fb809302f6421c75c8b731bee165c14d819103d605ec0988b6f032205f407c80270d3a02bc0538a46815f258c82a8181109102ae00a8481168e143c5fb80710322009c0554087802a143c2408bf700e2064401380870157345c07280ab03ca36a408685c3080e037434740ab802a120407280ab015e269a043c071002a12042ab86651a9a146c09d850f17ee06440138069010601dc04380b520aa037c0f288c702fa03e441788cf03021a7431d873f00be08ea06fc02720aa01c415d817d049a27fc07c882f119e1a940c040b580e2064445b408780ee005424081b100f705f46a788dc80cf0054031850f09022fdc0c8806703ce01ec0f280b51b16021c08288570df502d603380150902143c5fb8093076e0054033850f09022fdc0f3817b03fa05f2049c4011a9e373203dc01500c6143c24080270256019c5fb81e7205a170c0d886dd1e75019e00a850f09022fdc0a880b480c7019c03180790435018e4148063002a044c033817b038e04c40a58141022e237404980150aae199407c807a8127071c07c81310322005407081e5023e024c0b2406780ce0054089882902f604c40be82bb0205024e332807a80cf005403184311052018c10d8015167e354c0bd8c17038e024c52e8a330222047466383c7002233141a483470696068410c831b18ce037c033863b02c904760918014822b14c45bf8a3f220d018e4148063002a071c0bd81310576040c08989cb03de086a081c1030be628446748ad28207009c07c801500e2356c27f821b119a21fc82a8377030a1a7459a814481373b8c143407b80e2009c14e821b119a21fc82a8377073a1b7c3708b350d2e403c0ce40639052018c00a819103ca05ec0e3814d00f6032413f8b7f023a09ec2b2855d1972169c32281c10c2d01ee0e3802700f606cc0fc407b95362402031c829002a01c4013807b02f6071c04d85110226018c2b5804103f101ee4148191002a0794038802702f6071c71480ed02d2215c021804101ca120c0818669022a04cc0bf8b651906086c03d908719a905fe32284e907920682099c1c70c7a31ac0d0411582260454663834706960a6c6728b6b16da3c6c23a4103802a20a4038817b1c5206440f281c701da215c072848302d2010493681330226045466381df02060d1c1a58b6b053504ce0138015038e49b46e9817b00e203b40b48041008606440f280b5168e184406a8a0b142204cc56b8639049104ce30d8a8111d102d605a821a80e3094c0e980150322009c4fe850b026606ac414817d16ee22ec07c894500e2062434e873f02fe155c39c866514160c34508417f83a6094c4fe850b004e064400a81ab105222ec0be80f916ee251403881890d461bcc34e873f230604cc0bf853508ce120c07080df1bfe086c0d680b504aa0d3c46e80670816059421386651416067c0d741ab8266309410d4133802a0e445ee80df1b36005429a839117ba037c5a480db03a6094c4fe8027128a01c468081ab0322051c0f2817f144620a409981671b4e013431d863d0415074e43f801503a630f2114c55f0782105a10dc19113d9082e16a821b0432421c18d41ff95b215341148ace83e707cc0ff8ab703e22af20ffc20b03fe2ac212ad19d0169033e58c9235019d07ce55c8ab303e62b1a129ca210029091e115838f16a23752116c42b095d07a61598d5f03d2078418a8fe7044a16f46fd41f583ea2bea10bceff0c8e05ec023821e83772c4458b416d94be28e42638a56823b1bfc08e413f9fee05a2079c0fb01e6239c19488e081e720340b640d1845a240415889ec8187028c45b40b994aa084c0fa8a5b0cfe295a009c01314150186030824681530bb4096403b802a14d401d80d101860a74116876f018e2ddc50580a90732315c604813f1f063b640798b5b02fa46dc09640a981a21d7c01184bf01a208b406380c30ede005414e8d010172391c2ab81bb0152143c9418fe3044d031e06180c7042d02e6723850f0aae4274680825309d202e440942539c8e143c9418556845b360400a40d1802a465c11680d1143d093e11f894482b3056415882ad125905660ac88f0849306841e284e91b39091e21684168143028400a423d97360052118c483002908be8b780e683a70054288853501c2037c8ba41238b86074a01cc495002a14c4286862d09b6481c0a788290072268471c812318ca3244524413b8a663532052c13b014a225a07ec38f01f908a655a820b1589088e0de8aba843b14347fd416589ea059208fc85723c50436086811e842f23c40e4c1c90fa1070e01381c284270fcc4fa420d88ee27d2105c3ef13e9081e1f689f484070fac4fa41ff87d227d20fac3e713e907ce1f289f483e30f8c4fa41ed87ea27d20d3c52d034d047e240811e80f70e6c03d40bba37202ea07bccad01ed02d61cd80b4837316940dc403b818600ea02cc0c300b107ae84d831c83d3159c16241e7800a48f20e5c33706660cb446f40fb8d7603ec3f641b58afa37ba0bbc42517d1041e00a85370c4a19a421891b5038e191c04e81070a9e05dc0e581b4820f18943348647013a041c85b848683cb0b1c01382cc820f1e4c334862519ee041c8858b531911074e241817b02fa06c42048c6b0ca506ce2bf8eae8203155c00a40eb88fa005203fca1100fe)))) (q (q (q (ReplayFast.packedGroup 6 0x140328eba82c307540a4815d802e042200acbe5195601f400a414f8c7613820a1c13b03d6001c834412183ba1f4208bc9fd08da1f4208ac35b20c9020e0ae816102fa07f4026815d03aa1784041825104ae03a405f4083820218ec090814302fa056c0a48bf502c204ac0af8083031a04b4043902503fd020e080863b0242053c0a1817d02b6052426d804302ba07542f0811706d2070c3e8816103fa075408a8083158904560ad8b27022a07e20ffd0510fa107f6014843a83ef009c16741f1804e2242064c027003e1fa4113801f038e05ec6f78b430aba24042468bc7019102be55a8abb03e22b1200ac0af0029019e0338014822b045400a41f58e7a00520f7c1ff002907ae10e8014817702ec00a4129825200520f4cb810029079e6298014815b02b400a4121824200520f1d201002904ae09580148217042c00a409d813a005206ac0d5002900ce019801483bf22c400a41d38ada00520e5cd2b002907068ac80148377345c00a41b383be00520d7cc37002906b6190801483572a3400a41a1a32e00520cec2450029065686c8014832733ec00a41919c9a00520c4ccc700290606665801482ff2f7400a417199ee00520b7ccef002904be097801482db310c00a41658e6600520b0cbf9002905465e28014829b2d2400a4145979600520a0cb87002904ee2868014826b14cc00a41238a6a0052086c669002904262a9801481f7153c00a40e18a9a0052048c54b002901d62888014809714b41bb81c701f2471434e8b3502de0672024c0150902120c00f8cd7038d01161098afa808300542d6850f0b7201d42b440359ab60052000c0150a220db40c980150ada00d4692804b00022f5c09d4039a35a048a000c0151a4a012c4148001008200ba01ac01506da14440c98015000234940258035000a01140208109220d00d600a878d006a0004006849d01da00e40fb862d19c2005201cc0150a6216c42d984e4806b005400081e303c23494025836d0ada144474f813a800300541b6851103260054070853100020124692804b0ada00e46028b9d17a605c401a8015094a038201cc03901f62b6400a80e10a62137c00080491a4a012c01ac63b006a024207dc01501c2349402587be8073005401c80e1802a15b40008d250096058c099409181c203ea045c01506da34b201ac2b30449000600a836d0a2200040c9401f880a0682000c0150116007c00081f923c232bc324400184560e3c1b68abf00020acc374809116c6175c09a8dfa803f043400a8d25009604ec5e98305047205047eb863d0c76007c6098ad715aa2a645448abb0b3600d200fc0150c7a349425080ed009615b411c89b91bca01cc5408ab51512007c1da4141802a0e3c1b6822b0a22050432284b1095601342a586cd032a45e427e8677053505061c7831306a504ee00a8d25009604ce017882882472e6400a408b81162e6208fd27d002904762d5803f87b6009c01f411984222b82089c20315fd044624a8a3f1a5d043e8398025804e0092086c6cd000100b63af802c820b19ec1e48229095d040e2e18216804b009407440ff81fe080c31040f383d20002072c14711b503860e580f281bf05643e840dda20a005206dc42b005212bc83940b581a21f42057c50f171902ae2188014814f120400a4087804e03a2041c20d13f901ee0fa8afe80e3134437c40678a9a13f2013c02700ce282a031c55d0452002c1ed40398a222312013c19113da041c00a853100c601c40c88027053a01ec28891ff1a9a231407089fd0e7a2fc44668a1120ca0cb420686df13961fac01c8507140901ee43f807100f62334332807700c619940838a0514223d7434e8337065a2cd448089cb1f5e3fac0988219097901ee013905500e2041c00a8531053a01ec24a88cd20ca1b7c7248a1080f721fc013905500c601c414e88cd20ca1b8434b8f5d140901de6b4801480cf00540418483004e01dc03d806300ce04e425f816b00e2021c0558425014e10040d8857d1d820f3430982ff18ee0392053c4bf00e201dc0338063027201ec00a80830906021c05380ab804e178450b8a7d14fe108c4fe408780c601c40438a6f014f05ac049c04317ae059a043c0150906155c031816b00e2009c20081b10afa0094760863d079a0bfc735810f14de42540b04083897e018c033813904463314537407b810e005403b861301260edc28784bf004e01ec67c80dd07ae120408c8e390e22018c0b580e5036231dc041407b80c6021c00a80770c262c7c2408067027212fc0b58071146a029c03d81b102c6010474d8c6721f5029e031816b00e237945374093802a12041214087802a01dc8e7848100c612fc05380870126169402640a780c601dc8e78067027205ac0b38da714dd024e0b5809281373ee40218bea8127059c7dc83de810f01dc8e784bf00c605ac0388087084a2ee40b34087802a12040d880150902020e63391b080f70054240806301b606c463381bb02da114c07f407780c6064413a406780e22332031c829002a018c2408d4d0276155c28d866500ce044c5a38087015601dc15d817b0262165c041838500f5020e0c88c8513dd01ee0388191004e0a7404d89ec80ef00542408d4d0126138c055807701062d1c0c881e500f606c42e190728137415404d4093802a120409d8557168e02ac745804d0af2) (ReplayFast.packedGroup 6 0x19a04dc181047a05241ef809b1051026601b8029010216cc0268ade811f00dc01480eb02560502040c3f902aa0502033c1fb03ee037c1004029806e03ac0a28029009a07ec0fb8118805300dc04080290b4a37ec0334029810200a401b4081809a00dc1fc81d5011e01f421780810dba2b7a040c14907aa308202dc1d50ad237ec863404d83f600dc02d804c80cf03ac077405783aa015a02dc0eb03aa16941fc857f0ad2015e20885491c0e07a2026c03701d607ec02681d707720eec5788c7b176e06ea022c1d502b900f62b48e7503a100de01e803703b900f601b81fb0b4a17142bf803d01ea046201ec03703f63254077403783f6304c0058045006e07ec0ca803d18fd015602a8828807b2d1c0404037806e07ec01e80450b1631ec0dd404597462b7a01ec1fb1746382c090805a806f2e8c5784019880202ba007c5b5007a013405680a7006e003c00c87d100ae01140eb8a83041e240202bc00f13fa02b43e885b5007a01341d780a7002e015a022caed019a034c5278e9d145500f601b800f003202b400b83f7007a1f444fe8059008a2bac02bc20911e2038c41e4045803200f40b5801b152100f65bf8c170db900de00780ad090e0112007c00f006e011421a8ad100322e8c21b8aef007a0824583805718fe097412088d680af05ac1718338808b07b4580400f8142006400787050dba0b8c0b58a9106722b5a007c037077616d407580ad014e383c00740378b6a0114014c0eb0099006600c85b503d606c401b80e100ae06c40a480eb003e071c0bd821f0052191494584d509fa105430f858b02a5015e2da801f03d606c40758019212e05240888cab150605ac70b8aa2806f16d40f581b101d6019a00cc5b50362007c00c8c7f168e065200cc0ad00262a0c2da81eb036203ac056816b15fe083c00c803700ae1a2c39d8215047202640608a2e801f02b400780b702a205b40ea8bc3017d02de0078175207e02b405c8bbf01b5003e05b800f025a05f205bc0ad016e036e06b87d0817302b405f40b7986a02b45b0408586b604547ba88ce80bb045c0ea8156802f005c082805d021e036a033c21f0c91017608e805d002e190c0be817b01762d0c039405d824a043c0a28009002601740338387093605f40bd80ed0296005c31c80bb0326432486a82b9016e29a405c406780ba043c0a280090026005c31c819302fa05ec07680bb2192044c15c903f025a019c0b4405d828a168c2be83fd193e005c04282b900ba04d40d690df15a5047608e83fb028904762d2810f07ba05ea089c017030649b2087c16102f605f405681450176121a082c17d017605ea07fc143159d02b601380ad001503de6508c9702d9018e0268063036103d60398ba303722a02077c12b03cd03961b48de881c7142c036813d1e11036e32386490df2070c00f40c9815e01340bd80431481030607a8782814f057c0094081801201de41480510fa101c604089c7026e231a033cf830321019600b81aa80c3052407d405d82de0634084404b81b606d2024c07503aa467a01fc009090d00f60ea842b00e1002e00480270016039a012c1131601002e01e8009004a021c01f800b0362313c087815b0202009c31e81bf0e6a20a402e80fe807f04ec0ea8cac807b0024013803d0202056c05780e7010e01940a4863b09be01740e3403d801207cc080800b0cca07ba005c009004e055c0a4822e801300f4004800b0462029c01381fd019220a43f4822700aa2402005c06104620472004c1ff007e07f405382310fd200243328061004e002c03b80f723da093a005c2231415002601e81fd03fe00fc00580c91052029c11887e900c2009c025800701c6015403380c100120394024823e81cb04bc013892d11ae08840f08d788013002c00480a704621fa402481f080cf01840fe804b005205940138231007a07fc01f80c91052029c3f48055025e27f44f6822701ca20f434f833311ae03bc4d0404b80c2009c0fe81ff0016029c11887e907920f1c5b4855f0276097411f804b1126048c0a38909020a4aec619849900cd04160bf82668097009c053823103fa1fa40308b6904ba08fc097892d007a07fc01f80c91052012c0fa8dfc809704bc49680a713fa012c421400b814e08c400283c7001612a40e3400b8462029c00283c70276002c1e48587096e2b64048810483fb07fc0fe803f80c208c401f41ff8aba00f4053823103fe077201ec03d014e157411881ff04621694039403d8462080c2e2802700c215dc2bf8231014e00f40308027049d080e030802701c6325c2e080a7046201cc0ffcdef038d07f6118807283f314b40de8b411d1d01860fc8061046201cc650817b026505fe5ed817e83f3018411881dc80cf019c08440618462029c0308143194a2b3a030cc3b0abe01846569203029201dc24a80668193029c11880c883d72c141038afe83bb2b3c1098ab48287081c55d4063835e480c24a8149027613f403183c91bde00140a141af80620f141e3855d1c2606c2032c02723e2039a019c5bd006607740394033804e07ac2de82cf03ca168c0fe80330446282c0d7806500e500ce31e81fd004e07ac2de81e5090e00cc13281f900e507f60138121158907e6152907283d701cc2de801703bb49b40e1cb4302f906360ea83c480cb08ac65285a70b4247b48398ca7000e)) (q (ReplayFast.packedGroup 6 0xf401d823d00ab068404f869313f9012e028882900162ddc032805502fa03fc03981d50096055a012c03d004621fc012803b00a620a402e805180a200f202ec00b007a034411e85c3031627f42858f090d4614ac701809f034201da012c02310fe00940294055801620a401f8b77029a06bc0644053805227b2012c00b007a01241bc835b1e263dd436f86e30e7e1a5467589fd047a25e40d080b30e1a027c06c806b00a601444a289011052042c1598b7702fa40ec046802480930024005846700b9008e43f8049119a00f40058029070a00dc78889fd03aa04240ab8023007a2ccc4bc8fd9166a1b7c77d8f75056224044a28f3916ba097a024c87f007a002402a8a11006a043408380ab02f607544fe806d1446012409f40559052020402a8a10810321fc466802913da00f42978029006e20a41968ecb139625e477d8945066e3ce44804055821a041c0558a0b02c60152032c00b00c901f656c80e1158901ee2e5803c80f301e41ba897c80f300f4789888080ef00f48fe897880cf17442f74065a2de33140d4406383ba03dc0394055897e0152030c1390149017e03a8be680b304348144017802e016202dc0a30a5a380a02ac07114e901160048a6880672fac0238c05079a007a014c0330052059a017cfff007900a601480bb005e00ca014c009032e002c022401382de002e00487d1001600cc028800b006600bc00580330176059a005c00b02462332005c009007a017c09a805b046e052401480131416048c5348e73166a1ac436f874900160d4467f811b0ebe0212005c0090292282c09a805b046e048c5348e730d5a1a043578683007a017c02a803d0016017e09a8a1080b704d450880090fa227b402f81491416016c7a080291df613c427b89cb128a28146998f3900f1017e00481491416016c7a083850052004c7428efb0d561a5c43f89cb128a3f1c07e89a080b7016c005c0a3070a3a14357868300be1a5400581590cca251473b81ab13f9002e05183851d0a1abc341805f120200240148149002621fc74286ab0d2e00dc78889fd01d6002c7908a050a123f1c0c289a101f2039202fc0090cca0524505851b037a0484230840d13fa24040058a450bf5016e05183851d0a1abc34186ad0d02015601486650202119c0a48a0b0a3600c40de81d908c2192c276886f099d00c60d58102805300a441481490246024c0174029826600a40188055001202440918829029213c427b816702ee184c63286490fa20ff402840558012048c0a4809521d22aea018c0290292048c2128bb9038900a602f80610292048c2128029006211540d885c30012052409180950d9a07dc06b803c80630244075803121261922014c05f00c2048c0a48163084a13c4200801f012203ac2e18be700c64b140148ee100aa07941cf805a80c700240a48123012d01860a48123084a01cc83980fe80bf002403b882902ce002408f811709ee38ec0a48123084a3b84562809100b607ec9558a8080b724042e181291dfd00c61fe803080af002405e4055818e00f200cc00900321f42020c009090e018a01ec0090fa10096091807b03d6012c0124027813e0682004c03d005e00f4004802701ce0734074403d815a20a201bc35b13d900ce00b8828805301d41b68247258900664a382af13dd005621b818902ca0dac11680f0801700dc014800b01d606c400c857d002a07ec2dd8033007a016c5408e9b01a22a9a01ec01903f607dc5f28118806707ec0148015001603ac0d88019006e4a94019803d1cea17cc141871d01ad00f60fd81f702b22f9457040378052002c075801903f606c42be87d10b7600dc5f28027023100de044805a8067072c005c05300161f4200ac065002a0152015c19b1051005601481fb006e00cc075801507fe015c9524015806603ac01481b1006e162c0fd8be50066005407585bb00b5005601981cb002a07ec01980eb005200dc2c581b1005617cc01e4015806e07ec5f2824b0b1631ec00a8c7f03aa00cc07580ad005203f40308f8f052e06c473e804100bd018601b81fb0b1631ec01980eb005206c41cb803703f631fc5f280fd0056075401980eb015a00a4020805f19260e7a02fc05f141618cc877405f829e0182020c1fb0169005601983b7006e07ec5f2802b0b1607540758151015a00a410280bd045606c4020801516c2017c147803d8b7600f202fc0ad014e02a40bc4041806603ac01b81fb17ca00a40d885bb1bf500ce01b802903f6010405681fb003e15fc2e28033016a01ea019c033003d010663f8b47194d00de0338101006e07ec0148067003215f431d80810776047c0e585bb254a2a04041808f18da021c3a08041051a0a2c02f809b0131017e05680a71cbe01f402f818703b5026e056801703f6037a04cc1fb006e02049528a8101062a9a047c0ad002e07ec35e81c91dae43bc505408783f6020c01480190afa31b464e843f0171020e00b81e503ee0a0c73a4081806e00a403380190afa07ec2e285a71501019e01b802901d601cc07581fb0afa17140198118806f00a401b404d802e030a01bc0ad036203ac6144029806e0134014808100ce16cc56f4067810e02b400b8037011e0ee40148081009a03ac0ea856900b61044033844701061b72043c037011e0ee41db802901020134075809900b6026c11e8087039e) (ReplayFast.packedGroup 5 0x199400e800701aa161c04e8648800f00443328013003a0274004801f004a078c1cc8c1d079a001c005402580ae0114523401d801200fc00cc18f00210026008866503aa0082000ca0b002219940cc8a0b020e014c00c80110cca01944fe80090002037443f802f0a16012403186a314c201442e1804b0a562842004c09f002a00dc466400180a623341bb8019003a27f403280430d561abc34b8695009221fc004829d00722404012803b00022512012c0110cca05ac080803f1416016c2e18b390c8e08cc77f876905ee00ca004c16b004a0ccc0348035001226844a28767120100760328053003205ac0148a0b00221994016804f10fe01d406e801d119a01144a6803f00861abc34a8025066601a400489a1191a24042e1805b1dfe04a417b8059044d013e505802d13fa019400c8063013e011401bcc0b1849006641480291416041c0088067119a005c43f866502e2305c0ea89fd006e0064273804e80cf2ddc505405b8b863faa01ec05b007900ae062803c8013002401540658012045a031c69300790186030803c80bf06dc01e4017802e00f2016c009005901760d3803c80b30024961405580123fd2027cf1100790136004919e8097380c01e40499e1200f2021ce850079002e004800b1d1900ee157803c80730ac401e403580de00f2017c06d0079009606c803c8047013c01e40218016042200ec00b01f50066004803d13fa142c03688b7022e013400c89ef070a00dc7884019807a103429681070156282c4d68e8f03f21abc04e8e028023004400c4015814600f2008c03d0022005c0994011801600f400b801d105201d40ab803f002a00d4008802f026220a42e1801f02ce31ac8d9861900fd00460218011011603b401c4011801600f4004801d0bc2010c023807502ae00fc1fd80171052005401a802902ce19140768d0717ae0f4c26984fd175a019c008800700423a5c0658349059607dc5088bfd1199004601e800b001201d40ab80170022163c11a8fbd00bd007601e800b002e08f40288828802b00a44f6803d002a00741bc89fd202a00f44bc81d30342251404f82af22d61a1473b4015807a002c03a8157002e067400a8062803300a4012801913de01240114019804a00640248881004701f401a4019807a002c01280230052012c11e803b02d60154068818b065a017487a870d00b2006407989cc80b3002408680591fee288a02ec00903be01ea02ac00b001205ac025823d009201540ef806480ab015401e403b801600f40118025009608f4024882900760174557810d00aa019202ec00b007a00ec11e802900ba0794018810d00cb01e44fe405d8016))) (q (q (ReplayFast.packedGroup 3 0x1c0188152800f00244fe807510fe00bc09d8055143d00160088665027619242fd858921c1000e0038001097e002c00286dd003a02740088665001a03540018efe801b001c00084bf019e01140038001097e00340d2800b0dba033c00e809d015600240328a591472296c52883f714aa01c400d400d800e002c002801d00221994375400b800212fc00886650346011c0e04005805202ac5308001097e001c067801d013a001406a805703ca2c1453c8a53001e01844144005800e000425f855d0d1e0f7c0048005002e01340154005800212fc2ae83df000a00340088665002606cc0938172800f007404e801f0022) (ReplayFast.packedGroup 2 0x328a001c0010052000c292801102762814248807510fe00244fe84ff00ca199400280071052006401f80311202002c4fe840d005e27bc02f870912c200f402580271199002e0ba8131120200bc01c805d154e018c466802703c9001e09d8a0500ea299443f4005800a002400084bf00221994020801f0dba)) (q (ReplayFast.packedGroup 1 0x1994010802913da04ec502800913fa019427f807510fe00042488525000a067c1d780030b86240401c806300460054195882901622332002c40d005e) (ReplayFast.packedGroup 0 0x22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26932 : (runProg 6 (evenMask 217) (s26932,get4 s26932 0) p26932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h68 h80 h92 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have u4 := (R (R (R (R (R Z6786 u16 16) u44 44) u68 68) u80 80) u108 108)
  have u28 := (R (R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92) u108 108)
  have good : Claims4 f s26932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4975 u56 56) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R (R Z5816 u62 62) u126 126),Z993,Z993⟩,(R (R Z1866 u68 68) u108 108),(R u113 Z2933 113)⟩,⟨⟨Z285,(R (R Z5189 u56 56) u120 120),Z285,Z285⟩,⟨Z1180,(R (R Z7398 u16 16) u80 80),Z1180,Z1180⟩,Z2071,Z3333⟩,⟨⟨Z475,(R (R (R (R Z5413 u56 56) u62 62) u120 120) u126 126),Z475,Z475⟩,⟨Z1358,(R (R Z7660 u44 44) u108 108),Z1358,Z1358⟩,(R u45 Z2330 45),Z3715⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5591,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u29 Z1567 29),(R u113 Z2553 113),Z4787⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5040 u62 62) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u68 68),(R (R Z6941 u16 16) u80 80),(R Z1038 u68 68),(R Z1038 u68 68)⟩,Z1937,(R u124 Z3029 124)⟩,⟨⟨Z308,(R (R Z5243 u56 56) u120 120),Z308,Z308⟩,⟨Z1203,(R (R Z7424 u16 16) u80 80),Z1203,Z1203⟩,Z2136,Z3454⟩,⟨⟨Z504,Z5448,Z504,Z504⟩,(R Z1411 u92 92),(R u45 Z2385 45),Z3765⟩,⟨⟨(R Z750 u13 13),(R (R (R (R Z5648 u56 56) u62 62) u120 120) u126 126),(R Z750 u13 13),(R Z750 u13 13)⟩,Z1647,(R u113 Z2602 113),Z4827⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5089,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z7072 u16 16) u80 80),Z1108,Z1108⟩,Z1971,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R Z352 u103 103),(R (R Z5281 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1239,(R (R Z7457 u16 16) u80 80),Z1239,Z1239⟩,Z2203,Z3506⟩,⟨⟨Z541,(R (R Z5495 u56 56) u120 120),Z541,Z541⟩,(R u29 Z1474 29),(R (R Z2457 u16 16) u44 44),Z3881⟩,⟨⟨Z923,(R (R Z5689 u56 56) u120 120),Z923,Z923⟩,Z1755,(R u124 Z2669 124),Z4871⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5137,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,(R (R Z7173 u16 16) u80 80),Z1146,Z1146⟩,(R u39 Z1999 39),(R Z3261 u125 125)⟩,⟨⟨Z395,Z5341,Z395,Z395⟩,⟨(R Z1304 u81 81),(R (R Z7505 u44 44) u108 108),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2239 u108 108),Z3615⟩,⟨⟨Z560,(R (R Z5538 u56 56) u120 120),Z560,Z560⟩,(R u29 Z1508 29),(R u113 Z2508 113),Z4752⟩,⟨⟨Z967,(R (R Z5736 u62 62) u126 126),Z967,Z967⟩,Z1818,(R (R Z2784 u120 120) u126 126),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4987 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z999 4),(R (R Z5852 u62 62) u126 126),(R u4 Z999 4),(R u4 Z999 4)⟩,(R (R Z1870 u68 68) u108 108),Z2946⟩,⟨⟨Z289,Z5196,Z289,Z289⟩,⟨Z1190,(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),Z1190,Z1190⟩,(R (R Z2080 u103 103) u120 120),Z3351⟩,⟨⟨Z489,(R (R Z5427 u56 56) u120 120),Z489,Z489⟩,⟨(R u28 Z1368 28),Z7684,(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u45 Z2336 45),Z3733⟩,⟨⟨(R Z696 u13 13),Z5602,(R Z696 u13 13),(R Z696 u13 13)⟩,(R u93 Z1581 93),(R u113 Z2557 113),Z4798⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z6957,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1948,(R u124 Z3033 124)⟩,⟨⟨Z328,Z5249,Z328,Z328⟩,⟨Z1209,(R (R Z7428 u16 16) u80 80),Z1209,Z1209⟩,Z2171,Z3460⟩,⟨⟨Z508,Z5457,Z508,Z508⟩,(R u28 Z1416 28),(R u45 Z2395 45),Z3797⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5654,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R Z1656 u80 80),(R u113 Z2612 113),Z4837⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5111 u56 56) u120 120),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1117,(R (R Z7076 u16 16) u80 80),Z1117,Z1117⟩,Z1975,(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩,⟨⟨Z357,(R (R Z5301 u62 62) u126 126),Z357,Z357⟩,⟨(R Z1250 u120 120),(R (R Z7463 u16 16) u80 80),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R Z2210 u44 44),Z3542⟩,⟨⟨Z545,(R (R Z5508 u62 62) u126 126),Z545,Z545⟩,(R u93 Z1485 93),(R (R Z2461 u16 16) u44 44),Z3885⟩,⟨⟨Z927,(R (R Z5696 u62 62) u126 126),Z927,Z927⟩,(R Z1761 u97 97),(R u49 Z2682 49),(R (R Z4885 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5146 u62 62) u126 126),Z247,Z247⟩,⟨Z1155,(R (R Z7294 u16 16) u80 80),Z1155,Z1155⟩,(R u39 Z2031 39),(R u124 Z3296 124)⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R (R Z5359 u56 56) u120 120),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨(R u28 Z1322 28),(R (R Z7547 u44 44) u108 108),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u45 Z2298 45),Z3620⟩,⟨⟨Z564,(R (R Z5555 u56 56) u120 120),Z564,Z564⟩,(R u93 Z1531 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4761⟩,⟨⟨Z971,Z5742,Z971,Z971⟩,Z1824,(R Z2809 u56 56),Z4939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5001,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u28 (R u4 Z1006 4) 28),(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),(R u28 (R u4 Z1006 4) 28),(R u28 (R u4 Z1006 4) 28)⟩,(R u109 Z1905 109),(R u124 Z2987 124)⟩,⟨⟨Z293,Z5209,Z293,Z293⟩,⟨Z1195,(R (R Z7411 u16 16) u80 80),Z1195,Z1195⟩,(R u45 Z2084 45),Z3363⟩,⟨⟨Z496,Z5434,Z496,Z496⟩,⟨Z1400,(R (R Z7769 u44 44) u108 108),Z1400,Z1400⟩,(R u109 Z2359 109),Z3741⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5618,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u93 Z1591 93),(R u49 Z2576 49),Z4812⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5071 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u93 Z1082 93),(R (R Z6994 u44 44) u108 108),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1960,Z3043⟩,⟨⟨Z334,Z5257,Z334,Z334⟩,⟨Z1218,(R (R Z7444 u16 16) u80 80),Z1218,Z1218⟩,Z2182,Z3465⟩,⟨⟨Z512,(R (R Z5469 u56 56) u120 120),Z512,Z512⟩,(R u28 Z1424 28),(R u109 Z2409 109),Z3830⟩,⟨⟨Z883,Z5662,Z883,Z883⟩,Z1723,(R u113 Z2616 113),(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z159 4),Z5121,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1134,(R (R Z7100 u44 44) u108 108),Z1134,Z1134⟩,(R u39 Z1983 39),(R Z3235 u61 61)⟩,⟨⟨(R u4 Z365 4),(R (R Z5312 u62 62) u126 126),(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1254,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z1254,Z1254⟩,Z2229,Z3581⟩,⟨⟨Z550,Z5525,Z550,Z550⟩,(R u93 Z1493 93),(R (R Z2483 u80 80) u108 108),Z4735⟩,⟨⟨(R Z932 u81 81),(R (R Z5713 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,(R u39 Z1770 39),(R u113 Z2719 113),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126)⟩⟩,⟨⟨⟨Z267,(R (R Z5163 u62 62) u126 126),Z267,Z267⟩,⟨Z1170,(R (R Z7301 u16 16) u80 80),Z1170,Z1170⟩,(R u39 Z2037 39),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u65 Z441 65),(R (R Z5369 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,Z7572,Z1343,Z1343⟩,(R u109 Z2313 109),Z3672⟩,⟨⟨(R u28 (R u4 Z579 4) 28),Z5571,(R u28 (R u4 Z579 4) 28),(R u28 (R u4 Z579 4) 28)⟩,Z1553,(R u49 Z2527 49),Z4769⟩,⟨⟨(R Z983 u81 81),(R (R Z5752 u62 62) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u4 Z1831 4),(R (R Z2836 u103 103) u120 120),Z4951⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5017 u56 56) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1022,(R (R Z6932 u16 16) u80 80),Z1022,Z1022⟩,Z1924,Z2999⟩,⟨⟨Z297,Z5224,Z297,Z297⟩,⟨Z1199,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z1199,Z1199⟩,(R u109 Z2116 109),Z3399⟩,⟨⟨Z500,Z5442,Z500,Z500⟩,⟨(R Z1407 u92 92),(R (R Z7829 u44 44) u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2381 u126 126),Z3761⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5632,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u93 Z1595 93),(R u49 Z2587 49),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5081,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1095,(R (R Z7061 u44 44) u108 108),Z1095,Z1095⟩,Z1966,(R u124 Z3080 124)⟩,⟨⟨(R Z348 u103 103),(R (R Z5266 u62 62) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1232,(R (R Z7453 u16 16) u80 80),Z1232,Z1232⟩,(R Z2186 u108 108),Z3495⟩,⟨⟨Z519,Z5488,Z519,Z519⟩,(R (R u28 Z1437 28) u60 60),(R u109 Z2421 109),Z3866⟩,⟨⟨(R Z907 u17 17),(R (R Z5676 u56 56) u120 120),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1750,(R Z2652 u60 60),(R (R Z4857 u62 62) u126 126)⟩⟩,⟨⟨⟨Z194,Z5127,Z194,Z194⟩,⟨Z1142,(R (R Z7145 u44 44) u108 108),Z1142,Z1142⟩,(R u39 Z1990 39),Z3246⟩,⟨⟨(R Z377 u16 16),(R (R Z5325 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2235,Z3594⟩,⟨⟨Z556,Z5531,Z556,Z556⟩,(R u29 Z1502 29),(R (R Z2487 u80 80) u108 108),(R (R Z4747 u56 56) u120 120)⟩,⟨⟨Z941,(R (R Z5723 u62 62) u126 126),Z941,Z941⟩,(R (R Z1813 u97 97) u103 103),Z2779,Z4908⟩⟩,⟨⟨⟨Z281,Z5177,Z281,Z281⟩,⟨Z1174,(R (R Z7336 u44 44) u108 108),Z1174,Z1174⟩,Z2045,Z3321⟩,⟨⟨Z459,(R (R Z5399 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1354 u92 92),Z7622,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2319 109),Z3682⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,(R u29 Z1557 29),(R u113 Z2549 113),Z4773⟩,⟨⟨(R Z988 u81 81),(R (R Z5800 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,Z1847,(R Z2916 u61 61),(R (R Z4962 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4977 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u28 Z994 28),(R (R Z5839 u56 56) u120 120),(R u28 Z994 28),(R u28 Z994 28)⟩,(R Z1867 u68 68),(R u113 Z2934 113)⟩,⟨⟨Z286,(R (R Z5192 u62 62) u126 126),Z286,Z286⟩,⟨Z1181,(R (R Z7399 u16 16) u80 80),Z1181,Z1181⟩,Z2074,Z3335⟩,⟨⟨Z478,(R (R Z5414 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1359 u92 92),Z7665,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u45 Z2331 45),Z3716⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z5596 u62 62) u126 126),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u29 Z1568 29),(R u113 Z2554 113),Z4790⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5041,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1039 u68 68) u92 92),(R (R Z6945 u16 16) u80 80),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,Z1940,(R u124 Z3030 124)⟩,⟨⟨(R u39 Z309 39),(R (R Z5245 u62 62) u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1204,(R (R Z7425 u16 16) u80 80),Z1204,Z1204⟩,(R Z2158 u44 44),Z3455⟩,⟨⟨Z505,(R (R Z5450 u56 56) u120 120),Z505,Z505⟩,Z1412,(R u45 Z2386 45),Z3774⟩,⟨⟨Z767,(R (R Z5649 u56 56) u120 120),Z767,Z767⟩,(R (R Z1653 u80 80) u92 92),(R u113 Z2603 113),Z4831⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5098 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z7073 u16 16) u80 80),Z1111,Z1111⟩,Z1972,(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,⟨⟨Z353,(R (R Z5283 u62 62) u126 126),Z353,Z353⟩,⟨Z1241,(R (R Z7459 u16 16) u80 80),Z1241,Z1241⟩,Z2204,Z3528⟩,⟨⟨Z542,(R (R Z5497 u62 62) u126 126),Z542,Z542⟩,(R u29 Z1477 29),(R (R Z2458 u16 16) u44 44),Z3882⟩,⟨⟨Z924,(R (R Z5691 u62 62) u126 126),Z924,Z924⟩,Z1756,(R u124 Z2674 124),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5141,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1147,(R (R Z7194 u16 16) u80 80),Z1147,Z1147⟩,(R u39 Z2001 39),(R Z3263 u125 125)⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R (R Z5348 u56 56) u120 120),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1307,(R (R Z7524 u44 44) u108 108),Z1307,Z1307⟩,(R Z2240 u108 108),Z3617⟩,⟨⟨Z561,(R (R Z5540 u62 62) u126 126),Z561,Z561⟩,(R u93 Z1527 93),(R u113 Z2511 113),Z4754⟩,⟨⟨Z968,Z5737,Z968,Z968⟩,Z1819,(R (R Z2786 u120 120) u126 126),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4989 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1002,(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),Z1002,Z1002⟩,Z1871,(R u124 Z2975 124)⟩,⟨⟨Z290,Z5197,Z290,Z290⟩,⟨Z1192,(R (R Z7405 u16 16) u80 80),Z1192,Z1192⟩,(R (R Z2081 u103 103) u120 120),Z3352⟩,⟨⟨Z491,(R (R Z5429 u62 62) u126 126),Z491,Z491⟩,⟨(R u28 Z1369 28),(R (R Z7741 u44 44) u108 108),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u45 Z2338 45),Z3735⟩,⟨⟨Z714,(R (R Z5604 u56 56) u120 120),Z714,Z714⟩,(R u93 Z1582 93),(R u113 Z2558 113),Z4799⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5053 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),Z6959,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1951,(R u124 Z3034 124)⟩,⟨⟨Z329,Z5251,Z329,Z329⟩,⟨Z1212,(R (R Z7429 u16 16) u80 80),Z1212,Z1212⟩,Z2172,Z3462⟩,⟨⟨Z509,Z5458,Z509,Z509⟩,(R u28 Z1418 28),(R u45 (R u39 Z2396 39) 45),Z3799⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5656,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,(R (R Z1657 u80 80) u92 92),(R u113 Z2613 113),Z4838⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R Z5113 u62 62) u126 126),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1127,(R (R Z7078 u16 16) u80 80),Z1127,Z1127⟩,Z1976,Z3216⟩,⟨⟨(R u4 Z359 4),Z5302,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨(R Z1251 u120 120),(R (R Z7465 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R Z2211 u44 44),Z3543⟩,⟨⟨Z546,(R (R Z5517 u56 56) u120 120),Z546,Z546⟩,(R u93 Z1486 93),Z2469,Z3886⟩,⟨⟨Z929,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z929,Z929⟩,(R Z1762 u97 97),(R u113 Z2708 113),(R (R Z4887 u62 62) u126 126)⟩⟩,⟨⟨⟨Z261,Z5147,Z261,Z261⟩,⟨Z1158,(R (R Z7295 u16 16) u80 80),Z1158,Z1158⟩,(R u39 Z2032 39),(R u124 Z3297 124)⟩,⟨⟨(R Z429 u13 13),(R (R Z5361 u62 62) u126 126),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1332,Z7568,Z1332,Z1332⟩,(R u45 Z2299 45),Z3633⟩,⟨⟨Z565,(R (R Z5557 u62 62) u126 126),Z565,Z565⟩,(R u93 Z1532 93),(R u49 Z2524 49),(R (R Z4764 u56 56) u120 120)⟩,⟨⟨Z979,(R (R Z5745 u62 62) u126 126),Z979,Z979⟩,(R u4 Z1825 4),Z2828,Z4940⟩⟩⟩,⟨⟨⟨⟨Z35,Z5003,Z35,Z35⟩,⟨(R u28 (R u4 Z1009 4) 28),(R (R Z6886 u16 16) u80 80),(R u28 (R u4 Z1009 4) 28),(R u28 (R u4 Z1009 4) 28)⟩,(R u109 Z1906 109),(R u124 Z2988 124)⟩,⟨⟨Z294,(R (R Z5218 u56 56) u120 120),Z294,Z294⟩,⟨Z1196,(R (R Z7413 u16 16) u80 80),Z1196,Z1196⟩,(R u45 Z2096 45),Z3393⟩,⟨⟨Z497,Z5437,Z497,Z497⟩,⟨Z1402,(R (R Z7797 u44 44) u108 108),Z1402,Z1402⟩,(R u109 Z2360 109),Z3756⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5619,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,(R u93 Z1592 93),(R u49 Z2577 49),Z4813⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5073,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u93 Z1083 93),(R (R Z7009 u44 44) u108 108),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1961,Z3044⟩,⟨⟨Z340,Z5259,Z340,Z340⟩,⟨Z1228,(R (R Z7445 u16 16) u80 80),Z1228,Z1228⟩,(R Z2183 u108 108),Z3467⟩,⟨⟨Z513,(R (R Z5477 u56 56) u120 120),Z513,Z513⟩,(R u28 Z1425 28),(R u109 Z2411 109),Z3841⟩,⟨⟨Z894,(R (R Z5668 u56 56) u120 120),Z894,Z894⟩,(R Z1735 u33 33),(R u113 Z2617 113),(R (R Z4847 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z5123 u56 56) u120 120),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1138,(R (R Z7111 u44 44) u108 108),Z1138,Z1138⟩,(R u39 Z1984 39),(R Z3237 u61 61)⟩,⟨⟨(R u4 Z366 4),Z5314,(R u4 Z366 4),(R u4 Z366 4)⟩,⟨(R u29 Z1255 29),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2230,Z3585⟩,⟨⟨Z551,Z5526,Z551,Z551⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z2484 u80 80) u108 108),Z4738⟩,⟨⟨(R Z933 u81 81),Z5718,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1799,(R u113 Z2720 113),(R (R Z4900 u56 56) u120 120)⟩⟩,⟨⟨⟨Z275,Z5172,Z275,Z275⟩,⟨Z1171,(R (R Z7304 u16 16) u80 80),Z1171,Z1171⟩,(R u39 Z2039 39),Z3317⟩,⟨⟨(R u65 Z446 65),Z5372,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z7590 u44 44) u108 108),Z1350,Z1350⟩,(R u109 Z2314 109),Z3675⟩,⟨⟨(R (R (R Z612 u68 68) u80 80) u92 92),(R (R Z5573 u56 56) u120 120),(R (R (R Z612 u68 68) u80 80) u92 92),(R (R (R Z612 u68 68) u80 80) u92 92)⟩,(R u29 Z1554 29),(R u49 Z2529 49),Z4770⟩,⟨⟨(R Z984 u81 81),(R (R Z5757 u56 56) u120 120),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u4 Z1834 4),(R (R Z2837 u103 103) u120 120),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5025 u56 56) u120 120),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1028,(R (R Z6934 u16 16) u80 80),Z1028,Z1028⟩,Z1931,Z3018⟩,⟨⟨Z298,(R (R Z5231 u56 56) u120 120),Z298,Z298⟩,⟨Z1200,(R (R Z7417 u16 16) u80 80),Z1200,Z1200⟩,(R u109 Z2121 109),Z3410⟩,⟨⟨Z501,Z5443,Z501,Z501⟩,(R Z1408 u92 92),Z2382,Z3762⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5637,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,Z1606,(R u49 Z2589 49),(R (R Z4824 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1098,(R (R Z7068 u16 16) u80 80),Z1098,Z1098⟩,Z1967,(R u124 Z3083 124)⟩,⟨⟨(R Z349 u103 103),Z5267,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1233,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z1233,Z1233⟩,Z2187,Z3496⟩,⟨⟨Z522,(R (R Z5490 u56 56) u120 120),Z522,Z522⟩,(R (R u28 Z1438 28) u60 60),(R u109 Z2424 109),Z3868⟩,⟨⟨Z920,(R (R Z5678 u62 62) u126 126),Z920,Z920⟩,Z1751,(R u124 Z2662 124),Z4858⟩⟩,⟨⟨⟨(R Z218 u13 13),Z5131,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1143,(R (R Z7152 u44 44) u108 108),Z1143,Z1143⟩,(R u39 Z1993 39),(R Z3258 u125 125)⟩,⟨⟨Z382,(R (R Z5336 u56 56) u120 120),Z382,Z382⟩,⟨(R u93 Z1292 93),(R (R Z7485 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2236 u108 108),Z3596⟩,⟨⟨Z557,Z5533,Z557,Z557⟩,(R u29 Z1503 29),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨(R Z958 u17 17),Z5724,(R Z958 u17 17),(R Z958 u17 17)⟩,(R (R Z1814 u97 97) u103 103),(R (R Z2781 u120 120) u126 126),Z4912⟩⟩,⟨⟨⟨Z282,(R (R Z5179 u56 56) u120 120),Z282,Z282⟩,⟨Z1175,(R (R Z7363 u44 44) u108 108),Z1175,Z1175⟩,Z2048,Z3324⟩,⟨⟨Z469,(R (R Z5401 u62 62) u126 126),Z469,Z469⟩,⟨(R Z1355 u92 92),(R (R Z7645 u44 44) u108 108),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 Z2322 109),Z3684⟩,⟨⟨(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R Z5583 u56 56) u120 120),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z616 u68 68) u80 80) u92 92) u108 108)⟩,(R u29 Z1564 29),(R u113 Z2550 113),(R (R Z4780 u56 56) u120 120)⟩,⟨⟨Z989,(R (R Z5803 u56 56) u120 120),Z989,Z989⟩,Z1850,(R u113 Z2921 113),(R (R Z4964 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4979,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),Z996,Z996⟩,(R (R Z1868 u68 68) u108 108),(R u113 Z2939 113)⟩,⟨⟨Z287,Z5193,Z287,Z287⟩,⟨Z1184,(R (R Z7402 u16 16) u80 80),Z1184,Z1184⟩,(R (R Z2077 u103 103) u120 120),Z3337⟩,⟨⟨Z486,(R (R Z5417 u62 62) u126 126),Z486,Z486⟩,⟨Z1360,(R (R Z7667 u44 44) u108 108),Z1360,Z1360⟩,(R u45 Z2333 45),Z3719⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5597,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u29 Z1569 29),(R u113 Z2555 113),(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5043 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1040 u68 68) u92 92),(R (R Z6952 u44 44) u108 108),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,Z1943,(R u124 Z3031 124)⟩,⟨⟨(R u39 Z310 39),Z5246,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1206,(R (R Z7426 u16 16) u80 80),Z1206,Z1206⟩,(R Z2159 u44 44),Z3456⟩,⟨⟨Z506,Z5453,Z506,Z506⟩,(R u28 Z1414 28),(R u45 (R u39 Z2393 39) 45),Z3793⟩,⟨⟨Z768,(R (R Z5652 u62 62) u126 126),Z768,Z768⟩,(R Z1654 u92 92),(R u113 Z2604 113),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5100 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z7074 u16 16) u80 80),Z1114,Z1114⟩,Z1973,(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩,⟨⟨(R u4 Z354 4),(R (R Z5296 u62 62) u126 126),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1244,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z1244,Z1244⟩,Z2205,Z3536⟩,⟨⟨Z543,(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),Z543,Z543⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z2459 u16 16),Z3883⟩,⟨⟨Z925,Z5692,Z925,Z925⟩,(R Z1759 u97 97),(R Z2677 u120 120),(R (R Z4874 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5142,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1148,(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),Z1148,Z1148⟩,(R u39 Z2002 39),Z3264⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R (R Z5350 u62 62) u126 126),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨(R u28 Z1309 28),(R (R Z7532 u44 44) u108 108),(R u28 Z1309 28),(R u28 Z1309 28)⟩,Z2241,Z3618⟩,⟨⟨Z562,Z5541,Z562,Z562⟩,(R u93 Z1528 93),(R u113 Z2512 113),Z4755⟩,⟨⟨Z969,(R (R Z5739 u56 56) u120 120),Z969,Z969⟩,Z1821,Z2787,(R (R Z4933 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4991,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u4 Z1003 4) 28),(R (R Z5859 u56 56) u120 120),(R u28 (R u4 Z1003 4) 28),(R u28 (R u4 Z1003 4) 28)⟩,(R u45 (R u39 Z1873 39) 45),(R u124 Z2976 124)⟩,⟨⟨Z291,(R (R Z5204 u56 56) u120 120),Z291,Z291⟩,⟨Z1193,(R (R Z7406 u16 16) u80 80),Z1193,Z1193⟩,(R Z2082 u120 120),Z3357⟩,⟨⟨Z492,Z5431,Z492,Z492⟩,⟨Z1376,(R (R Z7748 u44 44) u108 108),Z1376,Z1376⟩,(R u109 Z2356 109),Z3738⟩,⟨⟨Z715,(R (R Z5606 u62 62) u126 126),Z715,Z715⟩,(R u93 Z1583 93),Z2574,Z4801⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5056 u62 62) u126 126),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1076 93),Z6974,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1954,(R u124 Z3035 124)⟩,⟨⟨Z331,(R (R Z5254 u56 56) u120 120),Z331,Z331⟩,⟨Z1213,(R (R Z7430 u16 16) u80 80),Z1213,Z1213⟩,Z2179,Z3463⟩,⟨⟨Z510,(R (R Z5460 u56 56) u120 120),Z510,Z510⟩,(R u28 Z1419 28),(R u45 (R u39 Z2397 39) 45),Z3800⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5659 u56 56) u120 120),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,(R (R Z1658 u80 80) u92 92),(R u113 Z2614 113),Z4840⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5115,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1128,(R (R Z7081 u16 16) u80 80),Z1128,Z1128⟩,(R u39 Z1978 39),(R Z3232 u61 61)⟩,⟨⟨(R u4 Z360 4),(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R Z1252 u120 120),(R (R Z7467 u16 16) u80 80),(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R Z2212 u44 44),Z3566⟩,⟨⟨Z547,(R (R Z5519 u62 62) u126 126),Z547,Z547⟩,(R u93 Z1489 93),Z2475,Z4733⟩,⟨⟨(R Z930 u81 81),(R (R Z5704 u56 56) u120 120),(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1763 u97 97),(R u113 Z2713 113),(R (R Z4890 u56 56) u120 120)⟩⟩,⟨⟨⟨Z262,(R (R Z5153 u56 56) u120 120),Z262,Z262⟩,⟨Z1167,(R (R Z7298 u16 16) u80 80),Z1167,Z1167⟩,(R u39 Z2034 39),Z3300⟩,⟨⟨(R u65 Z434 65),Z5364,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z7570,Z1341,Z1341⟩,(R u45 Z2306 45),Z3639⟩,⟨⟨(R u28 Z568 28),Z5566,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u93 Z1534 93),(R u49 Z2525 49),(R (R Z4766 u62 62) u126 126)⟩,⟨⟨Z980,(R (R (R (R Z5748 u56 56) u62 62) u120 120) u126 126),Z980,Z980⟩,(R u4 Z1828 4),Z2831,Z4941⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5008 u56 56) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1016,Z6897,Z1016,Z1016⟩,(R u109 Z1917 109),Z2992⟩,⟨⟨Z295,(R (R Z5220 u62 62) u126 126),Z295,Z295⟩,⟨Z1197,(R (R Z7414 u16 16) u80 80),Z1197,Z1197⟩,(R u109 Z2110 109),Z3395⟩,⟨⟨Z498,(R (R Z5439 u56 56) u120 120),Z498,Z498⟩,⟨Z1403,(R (R Z7798 u44 44) u108 108),Z1403,Z1403⟩,(R u109 Z2362 109),Z3758⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5621 u56 56) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R u93 Z1593 93),(R u49 Z2578 49),Z4815⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5077,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u93 Z1088 93),(R (R Z7017 u44 44) u108 108),(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1962,Z3051⟩,⟨⟨Z343,Z5262,Z343,Z343⟩,⟨Z1229,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),Z1229,Z1229⟩,(R Z2184 u108 108),Z3488⟩,⟨⟨Z517,(R (R Z5479 u62 62) u126 126),Z517,Z517⟩,(R u28 Z1427 28),(R u109 Z2412 109),Z3854⟩,⟨⟨(R Z905 u17 17),Z5673,(R Z905 u17 17),(R Z905 u17 17)⟩,(R Z1736 u33 33),Z2628,Z4848⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z5125 u62 62) u126 126),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1139,(R (R Z7130 u44 44) u108 108),Z1139,Z1139⟩,(R u39 Z1987 39),Z3242⟩,⟨⟨Z369,Z5318,Z369,Z369⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2231,Z3589⟩,⟨⟨Z554,(R (R Z5528 u56 56) u120 120),Z554,Z554⟩,Z1500,(R Z2485 u80 80),Z4742⟩,⟨⟨(R Z934 u81 81),Z5719,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1800,(R Z2731 u125 125),(R (R Z4903 u62 62) u126 126)⟩⟩,⟨⟨⟨Z276,(R (R Z5174 u56 56) u120 120),Z276,Z276⟩,⟨Z1172,(R (R Z7306 u16 16) u80 80),Z1172,Z1172⟩,Z2041,Z3318⟩,⟨⟨(R u65 Z447 65),(R (R Z5378 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z7606,Z1352,Z1352⟩,(R u109 Z2315 109),Z3679⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z5575 u62 62) u126 126),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,(R u29 Z1555 29),(R u49 Z2531 49),Z4771⟩,⟨⟨(R Z985 u81 81),(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u4 Z1837 4),(R (R Z2838 u103 103) u120 120),Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5027 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1036 u68 68) u92 92),(R (R Z6938 u16 16) u80 80),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,Z1934,(R u124 Z3026 124)⟩,⟨⟨Z299,(R (R Z5233 u62 62) u126 126),Z299,Z299⟩,⟨Z1201,(R (R Z7419 u16 16) u80 80),Z1201,Z1201⟩,(R u109 Z2122 109),Z3451⟩,⟨⟨Z502,Z5445,Z502,Z502⟩,(R Z1409 u92 92),(R u45 Z2383 45),Z3763⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5639 u56 56) u120 120),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R Z1630 u16 16),(R u49 Z2590 49),Z4825⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5084 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z7069 u16 16) u80 80),Z1102,Z1102⟩,Z1968,(R u124 Z3089 124)⟩,⟨⟨(R Z350 u103 103),Z5268,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1235,(R (R Z7455 u16 16) u80 80),Z1235,Z1235⟩,(R Z2188 u108 108),Z3498⟩,⟨⟨Z531,(R (R Z5492 u62 62) u126 126),Z531,Z531⟩,(R u29 Z1468 29),Z2435,Z3875⟩,⟨⟨Z921,Z5679,Z921,Z921⟩,Z1752,(R u124 Z2663 124),(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5132,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1144,(R (R Z7154 u44 44) u108 108),Z1144,Z1144⟩,(R u39 Z1996 39),(R Z3259 u125 125)⟩,⟨⟨Z383,(R (R Z5338 u62 62) u126 126),Z383,Z383⟩,⟨(R u93 Z1293 93),(R (R Z7488 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2237 u108 108),Z3613⟩,⟨⟨Z558,Z5535,Z558,Z558⟩,(R u29 Z1505 29),(R u113 Z2506 113),Z4750⟩,⟨⟨(R Z959 u17 17),Z5732,(R Z959 u17 17),(R Z959 u17 17)⟩,(R Z1815 u97 97),(R (R Z2782 u120 120) u126 126),(R (R Z4917 u56 56) u120 120)⟩⟩,⟨⟨⟨Z283,(R (R Z5181 u62 62) u126 126),Z283,Z283⟩,⟨Z1177,(R (R Z7370 u44 44) u108 108),Z1177,Z1177⟩,Z2067,Z3325⟩,⟨⟨Z471,(R (R Z5404 u56 56) u120 120),Z471,Z471⟩,⟨(R Z1356 u92 92),Z7652,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3688⟩,⟨⟨(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R Z5586 u62 62) u126 126),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108),(R (R (R (R Z617 u68 68) u80 80) u92 92) u108 108)⟩,(R u29 Z1565 29),(R u113 Z2551 113),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨Z990,(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),Z990,Z990⟩,Z1856,(R u113 Z2927 113),Z4965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 (R u4 Z997 4) 28),(R (R Z5849 u56 56) u120 120),(R u28 (R u4 Z997 4) 28),(R u28 (R u4 Z997 4) 28)⟩,(R (R Z1869 u68 68) u108 108),(R Z2942 u125 125)⟩,⟨⟨Z288,Z5194,Z288,Z288⟩,⟨Z1186,(R (R Z7403 u16 16) u80 80),Z1186,Z1186⟩,(R (R Z2079 u103 103) u120 120),Z3339⟩,⟨⟨Z488,Z5420,Z488,Z488⟩,⟨(R u28 Z1362 28),(R (R Z7671 u44 44) u108 108),(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R u45 Z2334 45),Z3722⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5601,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u93 Z1580 93),(R u113 Z2556 113),(R (R Z4797 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5047 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1041 u68 68) u92 92),Z6955,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,Z1946,(R u124 Z3032 124)⟩,⟨⟨(R u39 Z320 39),Z5247,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1207,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),Z1207,Z1207⟩,Z2170,Z3458⟩,⟨⟨Z507,Z5455,Z507,Z507⟩,(R u28 Z1415 28),(R u45 Z2394 45),Z3794⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5653,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,(R (R Z1655 u80 80) u92 92),(R u113 Z2605 113),(R (R Z4836 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5101,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1116,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1116,Z1116⟩,Z1974,(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩,⟨⟨Z356,(R (R Z5299 u56 56) u120 120),Z356,Z356⟩,⟨(R Z1249 u120 120),(R (R Z7462 u16 16) u80 80),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2209,Z3540⟩,⟨⟨Z544,(R (R Z5505 u56 56) u120 120),Z544,Z544⟩,(R u93 Z1484 93),(R (R Z2460 u16 16) u44 44),Z3884⟩,⟨⟨Z926,(R (R Z5694 u56 56) u120 120),Z926,Z926⟩,(R Z1760 u97 97),Z2681,Z4875⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z5144 u56 56) u120 120),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1154,(R (R Z7201 u16 16) u80 80),Z1154,Z1154⟩,Z2030,Z3274⟩,⟨⟨(R (R Z404 u68 68) u80 80),Z5352,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨(R u28 Z1321 28),(R (R Z7546 u44 44) u108 108),(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u45 Z2297 45),Z3619⟩,⟨⟨Z563,(R (R Z5547 u56 56) u120 120),Z563,Z563⟩,(R u93 Z1529 93),(R u113 Z2515 113),Z4756⟩,⟨⟨Z970,(R (R Z5741 u62 62) u126 126),Z970,Z970⟩,(R u4 Z1822 4),(R u39 Z2807 39),Z4938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5000 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z1005 4),(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),(R u4 Z1005 4),(R u4 Z1005 4)⟩,(R u45 (R u39 Z1886 39) 45),(R u124 Z2986 124)⟩,⟨⟨Z292,(R (R Z5206 u62 62) u126 126),Z292,Z292⟩,⟨Z1194,(R (R Z7410 u16 16) u80 80),Z1194,Z1194⟩,Z2083,Z3359⟩,⟨⟨Z495,Z5432,Z495,Z495⟩,⟨Z1386,(R (R Z7749 u44 44) u108 108),Z1386,Z1386⟩,(R u109 Z2357 109),Z3739⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5607,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,(R u93 Z1590 93),Z2575,(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5069 u56 56) u120 120),Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R Z6975 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1957,Z3038⟩,⟨⟨Z332,(R (R Z5256 u62 62) u126 126),Z332,Z332⟩,⟨Z1215,(R (R Z7433 u16 16) u80 80),Z1215,Z1215⟩,Z2180,Z3464⟩,⟨⟨Z511,(R (R Z5462 u62 62) u126 126),Z511,Z511⟩,(R u28 Z1421 28),(R u45 Z2398 45),Z3821⟩,⟨⟨(R Z776 u77 77),(R (R Z5661 u62 62) u126 126),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1712,(R u113 Z2615 113),Z4842⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5120,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1133,Z7095,Z1133,Z1133⟩,(R u39 Z1980 39),(R Z3234 u61 61)⟩,⟨⟨Z363,(R (R Z5309 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1253 u120 120),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2215,Z3575⟩,⟨⟨Z548,Z5521,Z548,Z548⟩,(R u93 Z1490 93),(R Z2482 u108 108),Z4734⟩,⟨⟨(R Z931 u81 81),(R (R Z5707 u62 62) u126 126),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1765,(R u113 Z2714 113),(R (R Z4894 u56 56) u120 120)⟩⟩,⟨⟨⟨Z263,(R (R Z5161 u56 56) u120 120),Z263,Z263⟩,⟨Z1169,(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),Z1169,Z1169⟩,(R u39 Z2035 39),(R u124 Z3309 124)⟩,⟨⟨(R u65 Z440 65),Z5367,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1342,(R (R Z7571 u44 44) u108 108),Z1342,Z1342⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3671⟩,⟨⟨(R u28 (R u4 Z573 4) 28),(R (R Z5568 u56 56) u120 120),(R u28 (R u4 Z573 4) 28),(R u28 (R u4 Z573 4) 28)⟩,(R Z1552 u126 126),(R u49 Z2526 49),Z4768⟩,⟨⟨Z981,(R (R Z5749 u56 56) u120 120),Z981,Z981⟩,Z1830,(R (R Z2834 u103 103) u120 120),Z4943⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5010 u62 62) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1019,(R (R Z6925 u44 44) u108 108),Z1019,Z1019⟩,(R (R Z1920 u97 97) u103 103),(R Z2997 u126 126)⟩,⟨⟨Z296,Z5223,Z296,Z296⟩,⟨Z1198,(R (R Z7415 u16 16) u80 80),Z1198,Z1198⟩,(R u109 Z2115 109),Z3397⟩,⟨⟨Z499,(R (R Z5441 u62 62) u126 126),Z499,Z499⟩,⟨Z1406,(R (R Z7801 u44 44) u108 108),Z1406,Z1406⟩,(R u109 Z2364 109),Z3759⟩,⟨⟨(R Z722 u77 77),(R (R Z5623 u62 62) u126 126),(R Z722 u77 77),(R Z722 u77 77)⟩,(R u93 Z1594 93),(R u49 Z2579 49),Z4817⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5079,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1091 u81 81),(R (R Z7053 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1963,(R u124 Z3079 124)⟩,⟨⟨Z347,(R (R Z5264 u56 56) u120 120),Z347,Z347⟩,⟨Z1230,(R (R Z7447 u16 16) u80 80),Z1230,Z1230⟩,(R Z2185 u108 108),Z3489⟩,⟨⟨Z518,Z5480,Z518,Z518⟩,(R u28 Z1430 28),(R u109 Z2420 109),Z3861⟩,⟨⟨(R Z906 u17 17),Z5674,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1749,(R Z2651 u56 56),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u4 Z165 4),Z5126,(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1140,(R (R Z7138 u44 44) u108 108),Z1140,Z1140⟩,(R u39 Z1989 39),Z3245⟩,⟨⟨(R u4 Z372 4),(R (R Z5323 u56 56) u120 120),(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2232,Z3591⟩,⟨⟨Z555,(R (R Z5530 u62 62) u126 126),Z555,Z555⟩,(R u29 Z1501 29),(R (R Z2486 u80 80) u108 108),Z4744⟩,⟨⟨Z936,(R (R Z5721 u56 56) u120 120),Z936,Z936⟩,(R (R Z1812 u97 97) u103 103),Z2770,Z4905⟩⟩,⟨⟨⟨Z277,(R (R Z5176 u62 62) u126 126),Z277,Z277⟩,⟨Z1173,Z7335,Z1173,Z1173⟩,Z2043,Z3320⟩,⟨⟨(R Z455 u77 77),(R (R Z5386 u56 56) u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1353,(R (R Z7612 u44 44) u108 108),Z1353,Z1353⟩,(R u109 Z2318 109),Z3680⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),(R (R Z5577 u56 56) u120 120),(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,(R u29 Z1556 29),(R u49 Z2532 49),Z4772⟩,⟨⟨(R Z986 u81 81),(R (R Z5798 u56 56) u120 120),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1845,(R u49 Z2895 49),Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5038 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u92 92),(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1936,(R u124 Z3028 124)⟩,⟨⟨Z300,Z5234,Z300,Z300⟩,⟨Z1202,(R (R Z7422 u16 16) u80 80),Z1202,Z1202⟩,(R Z2133 u97 97),Z3452⟩,⟨⟨Z503,Z5447,Z503,Z503⟩,(R Z1410 u92 92),(R u45 (R u39 Z2384 39) 45),Z3764⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5641 u62 62) u126 126),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z1641,(R u49 Z2591 49),Z4826⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5086 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z7070 u16 16) u80 80),Z1107,Z1107⟩,Z1969,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨(R Z351 u103 103),Z5278,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1238,(R (R Z7456 u16 16) u80 80),Z1238,Z1238⟩,Z2189,Z3505⟩,⟨⟨Z539,Z5493,Z539,Z539⟩,(R u29 Z1470 29),(R Z2456 u44 44),Z3880⟩,⟨⟨Z922,Z5687,Z922,Z922⟩,Z1753,(R u124 Z2668 124),(R (R Z4866 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5136 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1145,(R (R Z7156 u44 44) u108 108),Z1145,Z1145⟩,(R u39 Z1998 39),(R Z3260 u125 125)⟩,⟨⟨Z389,Z5340,Z389,Z389⟩,⟨(R u93 Z1299 93),(R (R Z7494 u44 44) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2238 u108 108),Z3614⟩,⟨⟨Z559,Z5536,Z559,Z559⟩,(R u29 Z1506 29),(R u113 Z2507 113),Z4751⟩,⟨⟨(R Z960 u17 17),(R (R Z5734 u56 56) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R Z1817 u97 97) u103 103),(R Z2783 u120 120),(R (R Z4919 u62 62) u126 126)⟩⟩,⟨⟨⟨Z284,(R (R (R (R Z5188 u56 56) u62 62) u120 120) u126 126),Z284,Z284⟩,⟨Z1179,(R (R Z7378 u44 44) u108 108),Z1179,Z1179⟩,Z2069,Z3328⟩,⟨⟨Z472,(R (R Z5406 u62 62) u126 126),Z472,Z472⟩,⟨(R Z1357 u92 92),(R (R Z7653 u44 44) u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,Z2329,Z3708⟩,⟨⟨Z671,Z5587,Z671,Z671⟩,(R u29 Z1566 29),(R u113 Z2552 113),Z4784⟩,⟨⟨(R u4 Z992 4),(R (R Z5813 u56 56) u120 120),(R u4 Z992 4),(R u4 Z992 4)⟩,(R Z1865 u108 108),(R u113 Z2928 113),Z4967⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26932 ok26932)
