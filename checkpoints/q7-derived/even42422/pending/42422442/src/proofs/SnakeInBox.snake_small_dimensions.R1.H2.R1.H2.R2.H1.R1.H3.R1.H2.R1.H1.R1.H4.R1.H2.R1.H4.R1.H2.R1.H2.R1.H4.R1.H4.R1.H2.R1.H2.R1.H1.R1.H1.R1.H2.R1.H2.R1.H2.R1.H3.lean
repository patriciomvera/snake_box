import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34088 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506477) (lf 118757322850326) (lf 155653)) (node (lf 3825524745) (lf 1144014371850010678) (lf 3825524745) (lf 3825524745)) (node (lf 57729259986953) (lf 9298122870339612098590) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1153006726691160084) (lf 16443547813) (lf 16443547813))) (node (node (lf 110510650499207) (lf 3473755) (lf 8707691956389057855526) (lf 110510650499207)) (node (lf 855780147877691534) (lf 16107044899) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 7896125293534955274286) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 16845832248) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731948684) (lf 9664315459) (lf 127555697705016) (lf 9731948684)) (node (lf 100617327796375) (lf 954875280852942924) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348809) (lf 131953610063926) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576213) (lf 7969732104954111623176) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118759605059732) (lf 13087522846) (lf 118759605059732) (lf 118759605059732)) (node (lf 8523341855) (lf 9371864809538799108124) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 138554572243056) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 9076689873965052117004) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3473719) (lf 828752495148138532) (lf 1204363)) (node (lf 11745468587) (lf 1144024269602144328) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 7822230229749414133804) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911047) (lf 90168208261156) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3195245) (lf 9003056034351061729318) (lf 42334217805837)) (node (lf 12148170899) (lf 783712106733486108) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 9371909855430677545006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796782) (lf 1071964473856475204) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10537312403) (lf 878288799225069596) (lf 9076770969544670511172) (lf 10537312403)) (node (lf 499763) (lf 16107307120) (lf 499763) (lf 499763)) (node (lf 761939) (lf 9372081006510169096264) (lf 761939) (lf 761939)) (node (lf 69826975031351) (lf 891787497708060680) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873428) (lf 1080958476085649452) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17181425852) (lf 9371954881531346681884) (lf 17181425852) (lf 17181425852)) (node (lf 6510338137) (lf 882790748243132424) (lf 6510338137) (lf 6510338137)) (node (lf 17249067249) (lf 9445471634152094990350) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 8560181053094384680996) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 117653516173379) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59929625468997) (lf 112161729380396) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 1130511269750145062) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093893) (lf 3309943) (lf 1098986069003108400) (lf 112710479093893)) (node (lf 101716973740197) (lf 10604380190) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406036) (lf 112162266251316) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 111225898279995991999184944) (lf 16846225512) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 30238650327059) (lf 1080971123422527516) (lf 9076870049835984470086) (lf 30238650327059)) (node (lf 1564827) (lf 94568469331996) (lf 1564827) (lf 1564827)) (node (lf 1826971) (lf 1080980466318344270) (lf 1826971) (lf 1826971)) (node (lf 1144050110474928310) (lf 108860778528776) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 352291) (lf 11678277678) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 7527082316872943042590) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 747682759690207244) (lf 942187) (lf 942187)) (node (lf 3383707) (lf 8781623034677966864398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764917767) (lf 3293523) (lf 9445795905419894161444) (lf 4764917767)) (node (lf 26941189316623) (lf 14227767363) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062962225558880396) (lf 131952938975276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 1269808) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365067) (lf 3473791) (lf 1098997064119550000) (lf 87420906365067)) (node (lf 65424767508503) (lf 1080959577745129518) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 9372080995515052818484) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 1153055655428358260) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 900806791725080606) (lf 135256305746036) (lf 100615985488007)) (node (lf 1548469) (lf 9297969746852769595420) (lf 1548469) (lf 1548469)) (node (lf 6241755165) (lf 9371954912317672259668) (lf 6241755165) (lf 6241755165)) (node (lf 141304224719085) (lf 9003083039456151584776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3691372583) (lf 12080144436) (lf 3691372583) (lf 3691372583)) (node (lf 98531217785703672605851654) (lf 7896125284738862252062) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8929278100447367282850) (lf 10403037198) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 129752305074196) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 9003083047152732979222) (lf 155659)) (node (lf 3288637449) (lf 109964249645128) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 131951999451166) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 747682760361295894) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3408225) (lf 8560181054193896308774) (lf 13490004101)) (node (lf 1071961176664227982) (lf 1135039060579942512) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 963865983540903982) (lf 1744981) (lf 1744981)) (node (lf 69826438291503) (lf 1071957876786708536) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 1179683) (lf 108864805060676) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1135019265948090444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 1080973869248528456) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 9076536749378697986056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 1144001175226966046) (lf 253979) (lf 253979)) (node (lf 2089151) (lf 10469621788) (lf 2089151) (lf 2089151)) (node (lf 6376054815) (lf 2056219) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 130851279847436) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597587) (lf 3473723) (lf 1062939679261065252) (lf 1597587)) (node (lf 15772016811) (lf 963882476215304259) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 98967589650476) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15503777959) (lf 11007123492) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 3285391) (lf 9445804913718660546598) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 918820095554846748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771155) (lf 131953073193006) (lf 134704738771155) (lf 134704738771155)) (node (lf 1974385) (lf 13288824902) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 783712101566103580) (lf 9003074065242245660740) (lf 117108525670547)) (node (lf 516147) (lf 17046831230) (lf 516147) (lf 516147)) (node (lf 778315) (lf 9298113888429124780108) (lf 778315) (lf 778315)) (node (lf 13798700558169410289718) (lf 1062924286098276360) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080563215) (lf 13087637548) (lf 2080563215) (lf 2080563215)) (node (lf 581699) (lf 138548935098396) (lf 581699) (lf 581699)) (node (lf 141302345490649) (lf 10402988040) (lf 141302345490649) (lf 141302345490649)) (node (lf 17249050849) (lf 8560036925811680657422) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 129753378816036) (lf 10000375941)) (node (lf 130303739125901) (lf 1335374) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124496039062568972) (lf 1008900880974069804) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943787) (lf 972868789379727398) (lf 16040943787) (lf 16040943787))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 1044943972181000240) (lf 7526974222789667537028)) (node (lf 101716973625493) (lf 819749699845537836) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1080962874132250676) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 16846274670) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10256777044238822162438) (lf 1134996726765027356) (lf 134154915053656) (lf 10256777044238822162438)) (node (lf 2056371) (lf 783712102304301084) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 1080981565829988430) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 127552476479496) (lf 2072827) (lf 2072827))) (node (node (lf 1400995) (lf 1135014320159031342) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 8264952079822667284510) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 10403020812) (lf 1990885) (lf 1990885)) (node (lf 3326217) (lf 90169885884436) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 9445840941416167948324) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 1144030862041055299) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028197556295) (lf 9372080991117006307372) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057627309) (lf 138004279394352) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938927759) (lf 85771571191836) (lf 1071984262045827120) (lf 96217938927759)) (node (lf 93696104730989123407855654) (lf 918833289694380084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 112162400469046) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 76974940848136) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659209) (lf 86866653634590) (lf 9076843038133824847960) (lf 10134659209)) (node (lf 12685058221) (lf 8264961085922410414108) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 123159664394326) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 8559964867118130970636) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 819750800901554310) (lf 1144013269854871604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118210990497927) (lf 9371864810638310735902) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 1071941932995690510) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 9076897043945958047764) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 91270471270436) (lf 1138821)) (node (lf 7046733833) (lf 963880284506996808) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906183) (lf 139648580960286) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927751) (lf 16845553686) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 3162467) (lf 134151559610406) (lf 9597722763)) (node (lf 7583703087) (lf 16913031292) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 8855392014166615818286) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192090799) (lf 1130512371275055172) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 138548129792035) (lf 118760409858116) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 139647641436238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 116561655005256) (lf 15101272279) (lf 15101272279)) (node (lf 1135041812513849524) (lf 91268592222216) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1269907) (lf 918828887084204067) (lf 1269907) (lf 1269907)) (node (lf 12819226783) (lf 9298113862040845713436) (lf 12819226783) (lf 12819226783)) (node (lf 15101321431) (lf 1130485978969063432) (lf 15101321431) (lf 15101321431)) (node (lf 70927023841393) (lf 9076842996352382992396) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 101166076067876) (lf 1409359877)) (node (lf 59926403964941) (lf 13691543628) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 8264961094718503436332) (lf 5167996939) (lf 5167996939)) (node (lf 132506789404873) (lf 1062939682415673380) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 112711552835723) (lf 3457393) (lf 1044936275599491120) (lf 112711552835723)) (node (lf 64325255864357) (lf 1134992877669023772) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 819754093462863924) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084202601) (lf 1044943975603830854) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14295474325) (lf 918820090991370268) (lf 130855172161606) (lf 14295474325)) (node (lf 94905178124558540946620442) (lf 8264852999531353325596) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827037) (lf 123158993305676) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 8560117987306438590472) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 999903581552459926) (lf 810743594935025710) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630403) (lf 7822194193255813709854) (lf 1630403) (lf 1630403)) (node (lf 140752589668572) (lf 1130531058946473992) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 1071934784022118414) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3440973) (lf 140748495257636) (lf 13221666949)) (node (lf 846771849111306380) (lf 138551552344142) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 116559775957036) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 1071947981182058534) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7527046286980976582788) (lf 3441021) (lf 15838576688) (lf 7527046286980976582788)) (node (lf 6936804533563976614036) (lf 1008900884195442732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 117659824472116) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153054011731837160) (lf 16510050422) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546503) (lf 774708756708950046) (lf 135255500439656) (lf 10671546503)) (node (lf 9224227824150015983770) (lf 8855220867485170778140) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 15033172046) (lf 6510321749) (lf 6510321749)) (node (lf 2072701) (lf 135249057988616) (lf 2072701) (lf 2072701))) (node (node (lf 6778363941) (lf 98961281540148) (lf 6778363941) (lf 6778363941)) (node (lf 8412670172896167502018) (lf 9371756724247253647390) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 1071941932861472780) (lf 1990887) (lf 1990887)) (node (lf 3391763) (lf 1044916484390125588) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 1044926379994775590) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 1135024762163740739) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12322920480632667160590) (lf 819750794927980590) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9298240007368016167116) (lf 130850138996784) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 783705509597364358) (lf 94567664214060) (lf 1153051255569743920) (lf 783705509597364358)) (node (lf 101717107957927) (lf 1135006071808557108) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 12214452278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 639585917098639368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563860617) (lf 963857187447791646) (lf 9445804950002544263272) (lf 14563860617)) (node (lf 16980091053) (lf 8855337961075482624028) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 139652339056726) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 8560036924712169029644) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 8486322024707295297670) (lf 100060793167926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 10603839518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 85222083657748) (lf 15906709733) (lf 15906709733)) (node (lf 3244321) (lf 9076545764274534137878) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 8781397866791225835556) (lf 1138823)) (node (lf 7046897673) (lf 13422362691) (lf 7046897673) (lf 7046897673)) (node (lf 119310502109321) (lf 7895990184446622285868) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1153059503383511062) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 8781623047872106397734) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1144052852273938499) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 8265105211006091182126) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 972885279906660420) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 139648916652158) (lf 134153572876356) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 1080987065535823968) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 131954818023496) (lf 14564368585) (lf 14564368585)) (node (lf 69826975260759) (lf 9002758780282980319240) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 85837127663780156267462668) (lf 954857684640227372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248526521) (lf 117658213859356) (lf 17248526521) (lf 17248526521)) (node (lf 14967038111) (lf 85221278351368) (lf 14967038111) (lf 14967038111)) (node (lf 141304359002353) (lf 6125057700878335901710) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 107763145932836) (lf 2483134469)) (node (lf 59926403915789) (lf 1135019269370642508) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 918828887218683948) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 91269867372582) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293082253) (lf 3309941) (lf 891820483057057840) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 810734804009386014) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134705007206597) (lf 109963242962996) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722695729) (lf 1153030366660919366) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339626117) (lf 954848888547205148) (lf 8560262136579375169606) (lf 99516339626117)) (node (lf 1548443) (lf 6420241642551826022428) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 9372026965513663807564) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 107761266884616) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 19328139294) (lf 954858784151855150) (lf 19328139294) (lf 19328139294)) (node (lf 46734412161093) (lf 783713201815928862) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 1130538755527983112) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 108861181181966) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 8707908128071660404772) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 963886881576763476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8855446056262632734764) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 101165472088112) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750407) (lf 3359103) (lf 17180917808) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 1144008873016803372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 131953475846196) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753663541480) (lf 1153059507812696152) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429642887) (lf 810737553727979550) (lf 135255768875116) (lf 14429642887)) (node (lf 8389107765) (lf 7896017197248293535772) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 17046683726) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658419772) (lf 8781695088973470040072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1026915284114751620) (lf 963869282075697204) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 100066161770526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 85221681004558) (lf 1925315) (lf 1925315)) (node (lf 3326231) (lf 8560172037099036901396) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7305658333200028598407) (lf 3293529) (lf 1107976775717486630) (lf 7305658333200028598407)) (node (lf 131403384971407) (lf 15033172035) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 9297978763947629002798) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 1130511270958104632) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724190736521) (lf 109964250185800) (lf 1108019656671526960) (lf 79724190736521)) (node (lf 135802505339063) (lf 1135007171320184886) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 117659958689846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 64328208916533) (lf 6125057697579801018376) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 14564139157) (lf 1080950779504255006) (lf 9445804952201567518828) (lf 14564139157)) (node (lf 4228309023) (lf 7896125283639350624284) (lf 4228309023) (lf 4228309023)) (node (lf 9298167940976408625308) (lf 9372026976508780085344) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747966) (lf 1098955282677366796) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7046750245) (lf 12215148598) (lf 7046750245) (lf 7046750245)) (node (lf 57729259987013) (lf 8855392005370522796062) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 10403086356) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 107762206408726) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 127553416003606) (lf 286725)) (node (lf 7046897703) (lf 1144014369366499382) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 9371909846634584522782) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 1153002877058244628) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3490139) (lf 9445561719338782097446) (lf 13490004103)) (node (lf 1071961176664260774) (lf 16107462768) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 8265060175009817395246) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 1130522266074546232) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9731948680) (lf 116557896908867) (lf 129754720993336) (lf 9731948680)) (node (lf 135801968418983) (lf 1008918476381487180) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332425) (lf 138550679928886) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 8560027915313891016712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118759605059720) (lf 1134996726899245086) (lf 118759605059720) (lf 118759605059720)) (node (lf 1564855) (lf 954848888547295260) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 139654083887216) (lf 6510338079) (lf 6510338079)) (node (lf 141304358887647) (lf 118756651761676) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335435) (lf 3359035) (lf 11006246948) (lf 1335435)) (node (lf 11611234443) (lf 112155421147203) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 7896017206044386557996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911015) (lf 137999715532836) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 3309933) (lf 9445777892120896274470) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 810733704497758236) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 8855446057362144362542) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144046262788374702) (lf 1098986069003108379) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12147925139) (lf 774708756574732316) (lf 8781695121958818873412) (lf 12147925139)) (node (lf 499755) (lf 1135039057157390448) (lf 499755) (lf 499755)) (node (lf 761931) (lf 963882476215320652) (lf 761931) (lf 761931)) (node (lf 65427854778423) (lf 9127198728) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 990895282651873420) (lf 1080971124496269356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17181425848) (lf 131951865233436) (lf 17181425848) (lf 17181425848)) (node (lf 8657838175) (lf 1130511267736879112) (lf 8657838175) (lf 8657838175)) (node (lf 17249067233) (lf 747675606690611214) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 9076689887159191650340) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 131952334995534) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 9371864818334892130348) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 891803996086911014) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3342711) (lf 1153029265336860720) (lf 112711552835717)) (node (lf 99517816152213) (lf 1134993977180651550) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 9298077846437966217268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577380161132323242032) (lf 15838961772) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 47832447049751) (lf 10940022812) (lf 9076897071433748742214) (lf 47832447049751)) (node (lf 2056383) (lf 6715398554930970476572) (lf 2056383) (lf 2056383)) (node (lf 1728715) (lf 14227767374) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 7969885227341442498568) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 11677491246) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 810734799580200990) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 85221546786828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 9076870019049658892302) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 9076870031144286797860) (lf 4765048839)) (node (lf 61026184060967) (lf 14228676692) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472097464460) (lf 9372026947921477763116) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823917) (lf 2056240) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96216999387275) (lf 3506559) (lf 1108004263508508720) (lf 96216999387275)) (node (lf 30239992635415) (lf 11678122030) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 109963377180726) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 1153059509691744372) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 900827138461597726) (lf 8707908156658962727000) (lf 118208171532423)) (node (lf 1548461) (lf 9371756723147742019612) (lf 1548461) (lf 1548461)) (node (lf 8389369885) (lf 131955623329876) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653533) (lf 9076870015751124008968) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120685952352403462) (lf 13087703092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855355976573503766558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 16845488142) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 8560262109091584475156) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3244337) (lf 9076870023447705403414) (lf 286739)) (node (lf 7046832165) (lf 954873085252239432) (lf 7046832165) (lf 7046832165)) (node (lf 12101460469257547055112) (lf 9298239963929923944478) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047274567) (lf 85222217875478) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490069641) (lf 3473761) (lf 118758396592166) (lf 13490069641)) (node (lf 8781505959233624260750) (lf 1144046257687216240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369477) (lf 1008901980485697582) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826438094895) (lf 1153059505665212472) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82814444134824463330082835) (lf 1335440) (lf 7969885260326791331908) (lf 82814444134824463330082835)) (node (lf 9076653869361651925158) (lf 131951059927118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 13422411848) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664330421) (lf 9445471630853560107016) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 221203) (lf 819749701120606252) (lf 221203) (lf 221203)) (node (lf 12819292335) (lf 1144000075715428380) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 698134917183275016) (lf 8523604047) (lf 8523604047)) (node (lf 9445881521099197104318) (lf 134149814779916) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 1071946878650023972) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 1008918473160097859) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 9297969755648862617644) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 16845668388) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3309935) (lf 9076897053841562697766) (lf 112709673787531)) (node (lf 1482805) (lf 85771571281948) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 138550143057966) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 16845946950) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 878297595318222876) (lf 118760544075846) (lf 117110136283283)) (node (lf 516139) (lf 1144052853481914492) (lf 516139) (lf 516139)) (node (lf 680011) (lf 117661435084876) (lf 680011) (lf 680011)) (node (lf 13798732086115580952630) (lf 1098953083654111240) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 86441664369572064459407374) (lf 1135014320024813612) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 139648446742556) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 16845438984) (lf 141302345474265) (lf 141302345474265)) (node (lf 17248952545) (lf 9529851918) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074117765) (lf 3375433) (lf 130852890460196) (lf 11074117765)) (node (lf 103915460010125) (lf 639043) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153036) (lf 11543363628) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9224444023324234301610) (lf 1044926383417786406) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 1153030364848504880) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 918828891647868972) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 12080234548) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303419363565) (lf 16375832692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546515) (lf 1134992876326379548) (lf 129757942218856) (lf 10671546515)) (node (lf 1400987) (lf 7822203199355556839452) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 14362001486) (lf 1663131) (lf 1663131)) (node (lf 2089211) (lf 129751499767816) (lf 2089211) (lf 2089211))) (node (node (lf 1466531) (lf 1144009973803499566) (lf 1466531) (lf 1466531)) (node (lf 125907571875973) (lf 8855247890182446678046) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876163) (lf 16845471756) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 747678905225494548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 828753594659766310) (lf 13355786375)) (node (lf 91277957943850287122169894) (lf 14362632278) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197523471) (lf 8264952088618760306734) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 129752774836272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911371) (lf 107212853870620) (lf 1099005860212703280) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 98965710815284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 963870381587415094) (lf 135804116164759) (lf 135804116164759)) (node (lf 16309182643) (lf 8559919828922833928200) (lf 16309182643) (lf 16309182643))) (node (node (lf 12416376981) (lf 107212987547678) (lf 8781713147352444665944) (lf 12416376981)) (node (lf 12685058205) (lf 100066027552796) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 131955757547606) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 90169349013516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1035927981531652258) (lf 900819985864613942) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 963857187447881758) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 1130534357884059662) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 738672805482364950) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 7969741127546529169444) (lf 1204357)) (node (lf 3825606665) (lf 1080973874818842696) (lf 3825606665) (lf 3825606665)) (node (lf 119310502125705) (lf 9372080983420424912926) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 972862741730230294) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3195235) (lf 135251071254566) (lf 11476770955)) (node (lf 7583703085) (lf 17046986878) (lf 7583703085) (lf 7583703085)) (node (lf 64327403610181) (lf 116559910174766) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735783) (lf 13154607172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 138549405024380) (lf 127556503011396) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 14228258900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 117661166649416) (lf 14564384969) (lf 14564384969)) (node (lf 1103514964915290292) (lf 7969741112153366380552) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1269899) (lf 1269899)) (node (lf 17114325167) (lf 9371900838335818137628) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 738675560167014408) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841377) (lf 9076870017950147264524) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 26941055082509) (lf 13690830915) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181295691) (lf 100067101294636) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 1071946881670430756) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720901) (lf 3482023) (lf 1062950674377408560) (lf 86321394720901)) (node (lf 64325255864341) (lf 1144000076923781148) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 8264961099116549947444) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856913457) (lf 1130531063107223622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12147925125) (lf 918841536836894748) (lf 134153707094086) (lf 12147925125)) (node (lf 1564861) (lf 8855148809891132719132) (lf 1564861) (lf 1564861)) (node (lf 1810643) (lf 9298167931624653324364) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 8707691939896383438856) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 999903581552459918) (lf 819750800632234030) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1663171) (lf 94568603549726) (lf 1663171) (lf 1663171)) (node (lf 140752589668568) (lf 1130533257969762312) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293443) (lf 1152999578522746894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 1062952877763674276) (lf 139648916504654) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 8265105209906579554348) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 1098969578946330662) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3473789) (lf 15972810800) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1080958478233501740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 123157382692916) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153054011731837160) (lf 16846340214) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282224791) (lf 774706001822973982) (lf 140753058660456) (lf 12282224791)) (node (lf 1548349) (lf 95667980976156) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 1144037459110920270) (lf 6510321741) (lf 6510321741)) (node (lf 70926889558125) (lf 140746616209416) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 99517413499013) (lf 954862087988478004) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 7527091324072197799966) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 698140415144149006) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1098959680723877908) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 1062940778772693030) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 1144031961552699459) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879339945998) (lf 7896026214343152943150) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167084) (lf 135250333057072) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783713206245908618) (lf 107213927612460) (lf 1099009158747635760) (lf 783713206245908618)) (node (lf 101717107957911) (lf 954863186225037366) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 8855392018564662329398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 64329148440629) (lf 8559928836122088685576) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14564139159) (lf 963877533244899358) (lf 9076897090125446414440) (lf 14564139159)) (node (lf 16980091037) (lf 109961632350236) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 9372081014206750490710) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 891789696731316236) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288653861) (lf 954863182198366262) (lf 3288653861) (lf 3288653861)) (node (lf 1035945575395639430) (lf 1134993975838097438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443580645) (lf 882786895388696596) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 972859988790083606) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 9002758795676143108132) (lf 1204359)) (node (lf 1400875) (lf 13423370312) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 95669054717996) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 747687708499165220) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3211625) (lf 9002983976757023670310) (lf 1155085)) (node (lf 3691405331) (lf 1144052856904466556) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 8855401021365870575662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773452463) (lf 1130522266879852612) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 139647641436227) (lf 135253084520516) (lf 1220629)) (node (lf 12416639157) (lf 15033565280) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 9372026963314640552008) (lf 15101272265) (lf 15101272265)) (node (lf 69826975260727) (lf 9445480638052814864392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 103914386137229) (lf 963864889196724268) (lf 103914386137229) (lf 103914386137229)) (node (lf 12752224440) (lf 9298122869240100470812) (lf 12752224440) (lf 12752224440)) (node (lf 17114587295) (lf 137997836484616) (lf 17114587295) (lf 17114587295)) (node (lf 141304359002337) (lf 738668407435853838) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 90673421238059478307651620) (lf 1144026463994478659) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 7822338316140471222316) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 137999849750566) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479126669) (lf 3162487) (lf 13153894448) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 819742003264143390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 918833285265195060) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186161) (lf 1153059506604736582) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525670533) (lf 954870333855924252) (lf 8781695123058330501190) (lf 117108525670533)) (node (lf 2056381) (lf 7527046286976412385308) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 138552156323916) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 7969876220142187741192) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 19328139292) (lf 954870335063883822) (lf 19328139292) (lf 19328139292)) (node (lf 55531042086981) (lf 8264925058224903012382) (lf 55531042086981) (lf 55531042086981)) (node (lf 942181) (lf 1153006725885853704) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 118756785979406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 9003056033251550101540) (lf 2617319431)) (node (lf 1062952877763625100) (lf 1008922871206674499) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130306960629901) (lf 123156845821996) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 138001057775664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863667727) (lf 3383707) (lf 1044953867785797680) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 819750799357165614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 9298239976024551850036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663525096) (lf 1071984265065775208) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14429905047) (lf 810734798842003486) (lf 140753327095916) (lf 14429905047)) (node (lf 4094009373) (lf 8264952078723155656732) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 8855401042256591503444) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 9003056017858387312648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1026919682161262724) (lf 1008905279020490804) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630279) (lf 9297978755151535980574) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 828747553117241358) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 108861583835156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1153012772662280230) (lf 1122313)) (node (lf 131404458746023) (lf 15033983072) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 7822320302841473335342) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 891813891691561016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 79724123619464) (lf 112159850332227) (lf 1153055653616320560) (lf 79724123619464)) (node (lf 101717107859607) (lf 954873081829687368) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 9371909859828724056118) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781667380) (lf 738665108900970504) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14564139145) (lf 1080971123556745246) (lf 14564139145) (lf 14564139145)) (node (lf 8523341879) (lf 8265060165114212745244) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 138553498501216) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 101164465455116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3825606695) (lf 12214362166) (lf 3825606695) (lf 3825606695)) (node (lf 40136939708425) (lf 116558836432926) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 16845537300) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 108861718052886) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 8560262110191096102934) (lf 90119)) (node (lf 7046750217) (lf 918844280247222339) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 123155906297886) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1153059503249293332) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3318163) (lf 9002893904764476096550) (lf 9731907717)) (node (lf 1071952929991475342) (lf 16107044931) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 112161863598126) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 1044936279022436408) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731932296) (lf 116561319952468) (lf 135252279214136) (lf 9731932296)) (node (lf 135801968418967) (lf 1080976070419546188) (lf 135801968418967) (lf 135801968418967)) (node (lf 12691792317210438565960) (lf 139650191573046) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134706483601589) (lf 8707601867903835865096) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118759605043336) (lf 1134993975838007326) (lf 118759605043336) (lf 118759605043336)) (node (lf 1564847) (lf 963856087936253980) (lf 1564847) (lf 1564847)) (node (lf 6376054863) (lf 9372081028500401651824) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099734106334) (lf 127552744914956) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597579) (lf 3391803) (lf 972867685371478052) (lf 1597579)) (node (lf 15772000427) (lf 112163272900684) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 8264952087519248678956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 828752501791981604) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 3342701) (lf 9003083055948826001446) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 819740903752515612) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 123156980039726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144046262788341934) (lf 1153029267149291588) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14295408787) (lf 774704902311346204) (lf 9003056050843736145988) (lf 14295408787)) (node (lf 499739) (lf 1144046256412147824) (lf 499739) (lf 499739)) (node (lf 761883) (lf 13690847308) (lf 761883) (lf 761883)) (node (lf 13798732086116386390070) (lf 972852292208689160) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 8117414155484147122316) (lf 11544059948) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17181409464) (lf 9298239962830412316700) (lf 17181409464) (lf 17181409464)) (node (lf 8657838169) (lf 891797947497889800) (lf 8657838169) (lf 8657838169)) (node (lf 141304224686305) (lf 91268994875406) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 118758262374436) (lf 11074084997)) (node (lf 95119232770189) (lf 131948912164931) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 954857684640317484) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 11141341222) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 3449251) (lf 13288128560) (lf 112711552966797)) (node (lf 134702322573461) (lf 1144001176435408926) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 963869282075787316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13577380161132323209264) (lf 16846258284) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 47832446984199) (lf 10469531676) (lf 127557845188696) (lf 47832446984199)) (node (lf 1466539) (lf 7379481341585722294300) (lf 1466539) (lf 1466539)) (node (lf 2056403) (lf 1135023662652096590) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 8781541966586139164680) (lf 1024123) (lf 1024123))) (node (node (lf 1351843) (lf 13087653934) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 7822230222052832739358) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 828747552983023628) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 9002686729286012026900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9076897052742051069988) (lf 9597689991)) (node (lf 61026184060943) (lf 1135023662652096579) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 138550008840236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 118757658394672) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 87420906365063) (lf 3539327) (lf 1153040260453302320) (lf 87420906365063)) (node (lf 65424633159703) (lf 1135002773273673774) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 7896125297933001785398) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662515) (lf 1153059509825962102) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 918821190502998046) (lf 8781695132953935151192) (lf 118209782210711)) (node (lf 1548445) (lf 7822239228152575868956) (lf 1548445) (lf 1548445)) (node (lf 15101305045) (lf 138552693194836) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513900345131228) (lf 9076897037348888281096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100617059360903) (lf 1135006073083625524) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 112160789856286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315726437) (lf 972862741193359374) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 9003056024455457079316) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 747687701318516772) (lf 77978150488493595035746308)) (node (lf 3825508361) (lf 963880282359513160) (lf 3825508361) (lf 3825508361)) (node (lf 128106595147973) (lf 9372026940224896368670) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 891797948437413910) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3490145) (lf 127554489745446) (lf 900799099506311300)) (node (lf 3288719405) (lf 16912769148) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610195) (lf 11677581358) (lf 64327403610195) (lf 64327403610195)) (node (lf 110621361578709332567834670) (lf 891820488761327684) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10134659219) (lf 1179715) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 1179726) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1144024264971239496) (lf 14564384981) (lf 14564384981)) (node (lf 1135041812513980628) (lf 747672308155727880) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1286299) (lf 819749694678155308) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 7896161312436369653788) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 698136016694919176) (lf 6375989279) (lf 6375989279)) (node (lf 9408965512754617893054) (lf 140746884644876) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1098968476816900132) (lf 1089541)) (node (lf 1417261) (lf 1080976068271767619) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 9371756731943835041836) (lf 5302231115) (lf 5302231115)) (node (lf 7584161865) (lf 1044925283906158628) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049483) (lf 3375473) (lf 9445831935316424818726) (lf 95118293049483)) (node (lf 29140480991253) (lf 1080949682140479516) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 139649654702126) (lf 134704470319301) (lf 134704470319301)) (node (lf 70926084202605) (lf 972886381565771846) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10537312389) (lf 810733699330375708) (lf 127556637229126) (lf 10537312389)) (node (lf 516123) (lf 7822131141761518780444) (lf 516123) (lf 516123)) (node (lf 614427) (lf 9371909871923351961676) (lf 614427) (lf 614427)) (node (lf 113039213249465437307715638) (lf 1152996279987863560) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 855771350710796430) (lf 1144008871808360492) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 680003) (lf 6641602572536254922782) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 1130522262853320712) (lf 123709958095064) (lf 123709958095064)) (node (lf 1157564759124345056) (lf 972855590743572494) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 13221601413) (lf 3375437) (lf 134151425392676) (lf 13221601413)) (node (lf 130304812884133) (lf 1597518) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 7896161321232462676012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1130531060959739942) (lf 1941613) (lf 1941613))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 14496235568) (lf 7527046286980976582794)) (node (lf 134702591025301) (lf 94567664304172) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 1135006070466002996) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 16846323828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 130857453863016) (lf 12282159251)) (node (lf 2056363) (lf 7895990175650529263644) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 1144031961552699470) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056435) (lf 130851011411976) (lf 2056435) (lf 2056435))) (node (node (lf 1351717) (lf 819754099167117364) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 98966650126366) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1044920335097200652) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 9002758786880050085908) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 11140464678) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 14362001475) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12322920488879339946054) (lf 98967723868206) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127590573) (lf 130849266073627) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911367) (lf 86871082819614) (lf 1153049056546455600) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 1080962876280012852) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804116066455) (lf 1008906378532208694) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 6051171642093026263048) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563860629) (lf 954849988058832926) (lf 8781713156148537688168) (lf 14563860629)) (node (lf 16980091061) (lf 9297978754052024352796) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 9372026971011221946454) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 9002749775282748817420) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1035923583015338118) (lf 900827140072210486) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 1008893184392675358) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1107970730014720014) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 90170020102166) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 8560036937906308562980) (lf 1335429)) (node (lf 7046897713) (lf 13422362659) (lf 7046897713) (lf 7046897713)) (node (lf 128106595147913) (lf 7527055302971760164908) (lf 128106595147913) (lf 128106595147913)) (node (lf 6912794663) (lf 1071941933532561430) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3309923) (lf 140748629475366) (lf 11476787339)) (node (lf 1369155862660497452) (lf 17046683715) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48933972254741) (lf 9298113871936450363438) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 16845930564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 138548129792067) (lf 129755526299716) (lf 14161207443)) (node (lf 1515577) (lf 1135023663994601556) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 8855446071655795523656) (lf 123709622493385) (lf 123709622493385)) (node (lf 1135041811574325428) (lf 8560036922513145774088) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1286173) (lf 918841537910636588) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8265105201110486532124) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 747682759421771784) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743073) (lf 9076473702282449567758) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8707691955289546227748) (lf 4630585349)) (node (lf 59926672416805) (lf 13691805772) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 9371765739143089799212) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 1107975678689460260) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 3195253) (lf 1098979471933243440) (lf 95117487743109)) (node (lf 64324987297813) (lf 774706006990356510) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 100067638165556) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084202545) (lf 1071965573368102982) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14295408773) (lf 85767142006812) (lf 135253218738246) (lf 14295408773)) (node (lf 1548467) (lf 86871887822876) (lf 1548467) (lf 1548467)) (node (lf 1810635) (lf 9371954907919625748556) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 9445561702846107680776) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8191210140077751713934) (lf 900827139535339566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1728707) (lf 9297933719155262193694) (lf 1728707) (lf 1728707)) (node (lf 140752589652184) (lf 1130534357481406472) (lf 140752589652184) (lf 140752589652184)) (node (lf 3318163) (lf 8781478919489890746382) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3490125) (lf 9002983975657512042532) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 139646433083459) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 117659287601196) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1107976778201088038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603750411) (lf 3506557) (lf 16375513136) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 11543904300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 9298167918430513791028) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 17181925504) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14429708439) (lf 878296495940796446) (lf 130857722298476) (lf 14429708439)) (node (lf 4094074925) (lf 6715425576528734748700) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 16107044942) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366077) (lf 8560262102494514708488) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 810742502000967812) (lf 954870335466537012) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412634141899923931268) (lf 7896026205547059920926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 747682759824424974) (lf 1892515) (lf 1892515)) (node (lf 3162391) (lf 1153002877057630228) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 1071947978161651750) (lf 13355901063)) (node (lf 96218744414351) (lf 15033172003) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879339913230) (lf 8264961095818015064110) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8855504637150434525356) (lf 140754333728816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206245908614) (lf 95668451541038) (lf 1108016358136594480) (lf 783713206245908614)) (node (lf 135802102669491) (lf 1080963975791640630) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 116560447045686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329300533) (lf 8781289765007005958152) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12416360585) (lf 1008895937332641822) (lf 9445831971600308535400) (lf 12416360585)) (node (lf 1564735) (lf 918820091125661724) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 131956428636256) (lf 14832738461) (lf 14832738461)) (node (lf 69826975227967) (lf 9395634188) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3825524773) (lf 1008906378532118582) (lf 3825524773) (lf 3825524773)) (node (lf 1646665) (lf 1144001175227056158) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 882790749048438804) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1107967979624464406) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 9076545771971115532324) (lf 1335431)) (node (lf 3154485291) (lf 1135017065582231619) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 7527082324569524437036) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 747687706351681572) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3309929) (lf 9445705834526858215462) (lf 42333143932939)) (node (lf 7717969971) (lf 711654512695427100) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 117659421818926) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788374758) (lf 1044942876092203076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 46732801187861) (lf 139651064135806) (lf 140750642741316) (lf 46732801187861)) (node (lf 1515703) (lf 1135030261064368224) (lf 1515703) (lf 1515703)) (node (lf 1008925627905638600) (lf 138551887888456) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 69826975162455) (lf 828737101985349640) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 846763051944411276) (lf 963864884029186092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750240579768) (lf 9371909845535072895004) (lf 140750240579768) (lf 140750240579768)) (node (lf 1144037465621446814) (lf 828747552714588168) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249067261) (lf 90169483231246) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 9002893903664964468772) (lf 4630683653)) (node (lf 90673421184014633310388236) (lf 1144026468625399884) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551710789) (lf 7896125292435443646508) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582792) (lf 828753601303609382) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 112711552868493) (lf 3211639) (lf 972885277557686320) (lf 112711552868493)) (node (lf 93091568025196665124454420) (lf 954849992085504030) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 8265060178308352278580) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 70926084153393) (lf 16846094424) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7822230220957683957892) (lf 963856087936163868) (lf 9003056051943247773766) (lf 7822230220957683957892)) (node (lf 1564851) (lf 7822194192156302082076) (lf 1564851) (lf 1564851)) (node (lf 1827019) (lf 139651667968076) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 8560172030501967134728) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 303139) (lf 963865983540813870) (lf 303139) (lf 303139)) (node (lf 46734412128261) (lf 95668115193886) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 1153059502443986952) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 127552879132686) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 9445777891021384646692) (lf 4764803079)) (node (lf 1433647) (lf 1080980466318344259) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 9298167914032467279916) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873069) (lf 107762541953072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 1062968266563715120) (lf 9961448981879698046982)) (node (lf 1499191) (lf 95667175931950) (lf 1499191) (lf 1499191)) (node (lf 103367511405016791359471638) (lf 138550545711156) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1990771) (lf 1153059508886437992) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488019) (lf 878300893987373086) (lf 135255903092846) (lf 100615985488019)) (node (lf 8389107757) (lf 8855247889082935050268) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 117661971955796) (lf 6241820701) (lf 6241820701)) (node (lf 114852675792889672121417788) (lf 9445777875628221857800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8412526040113556504708) (lf 1080962877555081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 109961766567966) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 882783600545136654) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 118757188632596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989884648439812) (lf 3391835) (lf 101166210285606) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 1135030259721961539) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 8265042160611307880494) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 1130512370469748792) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 112163273441356) (lf 107764488110136) (lf 79724123619464)) (node (lf 135802102669479) (lf 1080973871396290632) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 123157516910646) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 6789140484234552836104) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 101165137297544) (lf 10940039198) (lf 101165137297544) (lf 101165137297544)) (node (lf 4228243487) (lf 112160655638556) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 139653010145376) (lf 6510338135) (lf 6510338135)) (node (lf 115457138711704186097745982) (lf 107761535320076) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3288653833) (lf 13087719478) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745223) (lf 9298113863140357341214) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1044920335634071572) (lf 15906676901) (lf 15906676901)) (node (lf 3440941) (lf 8560181045397803286550) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548871) (lf 3457327) (lf 9076843001849941131286) (lf 548871)) (node (lf 3825606693) (lf 918844288233209928) (lf 3825606693) (lf 3825606693)) (node (lf 57729259970569) (lf 9371954882630858309662) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 738675561106538518) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 3375457) (lf 7969885243834116915238) (lf 110510650499205)) (node (lf 1071961176664260750) (lf 16107724912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 954858784151945262) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826438291535) (lf 1130531062167699512) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1204243) (lf 131951059927107) (lf 8707908139066776682552) (lf 1204243)) (node (lf 135801968320663) (lf 13691387980) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549287205854937160) (lf 112163608428616) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 139104664461525) (lf 9002749773083725561864) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 237595) (lf 1135014319085289502) (lf 237595) (lf 237595)) (node (lf 1564831) (lf 1080949679992717340) (lf 1564831) (lf 1564831)) (node (lf 8523604055) (lf 139654889193596) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 129751768203276) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1335443) (lf 3440955) (lf 1044925280483147812) (lf 1335443)) (node (lf 11745452171) (lf 954875276826345539) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 8855247897879028072492) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577781927) (lf 882795697320525860) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3244399) (lf 9076870032243798425638) (lf 86321394720907)) (node (lf 16308920467) (lf 900805697045331996) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530437) (lf 9371954891426951331886) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144045712696983726) (lf 1153059506470518852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 878296495806578716) (lf 9076843027138708570180) (lf 99516339626131)) (node (lf 1007677) (lf 16912613500) (lf 1007677) (lf 1007677)) (node (lf 778323) (lf 116561923440716) (lf 778323) (lf 778323)) (node (lf 13798732086116386258998) (lf 1044909887320358920) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1302559) (lf 11543273516) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 9372026939125384740892) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 1130512367248523272) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050865) (lf 7969741115451901263886) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 127554355527716) (lf 13221568645)) (node (lf 130303739125925) (lf 131954482479182) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 963864884029276204) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943819) (lf 16845684774) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 972886377069330480) (lf 6346382602072256233604)) (node (lf 103916265447589) (lf 810742500590780460) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1008905279020580916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13577380161132188991536) (lf 15973179502) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10256777031044682629126) (lf 13087506460) (lf 130856380121176) (lf 10256777031044682629126)) (node (lf 1466523) (lf 7527055294175667142684) (lf 1466523) (lf 1466523)) (node (lf 1728667) (lf 1008923970718318670) (lf 1728667) (lf 1728667)) (node (lf 1040507) (lf 118756383326216) (lf 1040507) (lf 1040507))) (node (node (lf 1368227) (lf 1135002771931029550) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 7896017198347805163550) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 882790748511567884) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 738671705970737172) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 9445831934216913190948) (lf 10134560903)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097415308) (lf 139649520484396) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091565) (lf 127553751547952) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96216999387271) (lf 89620667826204) (lf 1062977062656868400) (lf 96216999387271)) (node (lf 93694038668630720082395158) (lf 1144009972528431150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 8265060179407863906358) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 6124949611188743929864) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 918841536971112478) (lf 9003056061838852423768) (lf 7896026205551422750854)) (node (lf 2072765) (lf 7896026204447548293148) (lf 2072765) (lf 2072765)) (node (lf 15101305037) (lf 139652204838996) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 9445831918823750402056) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005875364007) (lf 1135006070465912884) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9298077834343338311710) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 1044920335231418382) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 9076870022348193775636) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 6789149506826970382372) (lf 1106053)) (node (lf 7046897701) (lf 963880277192015939) (lf 7046897701) (lf 7046897701)) (node (lf 110514274869385) (lf 138549069316126) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 10403102742) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 3514795) (lf 130853024677926) (lf 1006739467)) (node (lf 62125695688749) (lf 16912449603) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972369429) (lf 1135002771931119662) (lf 48933972369429) (lf 48933972369429)) (node (lf 140203907735787) (lf 891820486613844036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 1597584) (lf 8781541999571487998020) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 138548129792078) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 7896161336625625464904) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135041812513980596) (lf 6789149491433807593480) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302683) (lf 900827139401121836) (lf 1302683) (lf 1302683)) (node (lf 17114325175) (lf 116558702215196) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 1130481580922486792) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 8560262104693537964044) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1153011673150652452) (lf 872488965)) (node (lf 59926672416811) (lf 1080976073842098252) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181279307) (lf 7896026213243641315372) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 1130531060825522212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093899) (lf 3408241) (lf 12348489776) (lf 112710479093899)) (node (lf 64324987412517) (lf 10470162460) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007239381) (lf 7527091336166825705524) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856946225) (lf 1130522267014070342) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12147990677) (lf 900805692213452828) (lf 129755660517446) (lf 12147990677)) (node (lf 417835) (lf 7895918118056491204636) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 8855446073854818779212) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421719) (lf 101164197019656) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 999886538786652302) (lf 1144021519279570988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1614019) (lf 7527046288075924013086) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 1044920334828765192) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 1044913185855242254) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 135250937036836) (lf 11074183301)) (node (lf 130303739076749) (lf 138546787237955) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124504285601103884) (lf 8855392013067104190508) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 1062940781927301158) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 15570108464) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 954857688666898476) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 116560312827956) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 16509747227) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642899) (lf 1144000075715338268) (lf 134155988795496) (lf 14429642899)) (node (lf 2056347) (lf 8264925057125391384604) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 1080987063388209230) (lf 1810525) (lf 1810525)) (node (lf 2056427) (lf 134149546344456) (lf 2056427) (lf 2056427))) (node (node (lf 3557138469) (lf 900827139937992756) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289221) (lf 9297969747952281223198) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 1062934733606715404) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 891794094777827348) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 972868784883105830) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 14362894422) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322848423038629232654) (lf 7379517380278345973806) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127393965) (lf 130852286480432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 711647915559436422) (lf 107212988088350) (lf 1071986461069115440) (lf 711647915559436422)) (node (lf 93696104730989123407757334) (lf 12080775220) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 1080963973643878454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 6124958618387998687240) (lf 2007157) (lf 2007157))) (node (node (lf 12416376969) (lf 954870333990141982) (lf 9445795942803289505896) (lf 12416376969)) (node (lf 12684992669) (lf 9371765730346996776988) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 138552827412566) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 747674507178983436) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981061849222) (lf 918834384642531382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 1080950779504345118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6778560549) (lf 747682760227078164) (lf 6778560549) (lf 6778560549)) (node (lf 3178785) (lf 747680004737122326) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 8707610890496253411364) (lf 1597573)) (node (lf 7046832137) (lf 13423108168) (lf 7046832137) (lf 7046832137)) (node (lf 128107668906181) (lf 7822203208151649861676) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1107970730551590934) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3342691) (lf 8560262118987189125158) (lf 13624270987)) (node (lf 1466419) (lf 17047249022) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 9371900848231422787630) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 972885282054144068) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161436819) (lf 138551552508028) (lf 130855037943876) (lf 14161436819)) (node (lf 3825655861) (lf 14362476630) (lf 3825655861) (lf 3825655861)) (node (lf 15101272277) (lf 123158724870216) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 8707610875103090622472) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 107213927071788) (lf 1946329101) (lf 1946329101)) (node (lf 17248542905) (lf 8855401011470265925660) (lf 17248542905) (lf 17248542905)) (node (lf 17114587351) (lf 1130494775062216712) (lf 17114587351) (lf 17114587351)) (node (lf 70926889525345) (lf 9445408583757311688718) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 9445561718239270469668) (lf 1409392645)) (node (lf 59926672416781) (lf 1135019264605519939) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 109962706092076) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582820) (lf 1153059504323035172) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112709673787525) (lf 3277173) (lf 1153022668266995760) (lf 112709673787525)) (node (lf 93089501971846011145191444) (lf 783713206245113886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704738771093) (lf 9297978767246163886132) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084186217) (lf 1107994370387132486) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14295670933) (lf 107212853329948) (lf 140750776959046) (lf 14295670933)) (node (lf 1548459) (lf 9297870667660967264284) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 131955086458956) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6509813789) (lf 918829986596020270) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 9371720695450234617886) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 1130537656016338952) (lf 843877) (lf 843877)) (node (lf 3416479) (lf 8781532962685419290638) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3359055) (lf 9445705833427346587684) (lf 1105927)) (node (lf 1062952877763674252) (lf 139651063988302) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 9371909854331165917228) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 1153059504457252902) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 43432789794827) (lf 3539325) (lf 16509747248) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 1135001673762045996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 9371954894725486215220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663541484) (lf 1044953871208480856) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159239) (lf 878297595452440606) (lf 134156257230956) (lf 12282159239)) (node (lf 4094074909) (lf 7822230220953321111580) (lf 4094074909) (lf 4094074909)) (node (lf 6510321693) (lf 16912449614) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 9445705818034183798792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1026919682631049378) (lf 963869287243235380) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 747675611723776014) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 107762072190996) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 1098969576328527910) (lf 13356032135)) (node (lf 131403384971431) (lf 15033720928) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644899552838074382) (lf 100067235512366) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368015970476) (lf 882806692436803640) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206178758790) (lf 98965710725172) (lf 1153052355081388080) (lf 783713206178758790)) (node (lf 105015777091751) (lf 12214992950) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 8855401025763917086774) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 82472499068936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14563844233) (lf 1008893184392585246) (lf 9445840978799563292776) (lf 14563844233)) (node (lf 4228309039) (lf 7822338307344378200092) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 9298240000213807661152) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186634747998) (lf 1044912086343614476) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 2617548809) (lf 1080963977066709046) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964805) (lf 7896161313535881281566) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 882786899080019988) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 1153003976569258006) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 9445480653445977653284) (lf 1597575)) (node (lf 7181033515) (lf 1135017070347386952) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874296258756) (lf 810742496161595436) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577847527) (lf 90170355744804) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888517) (lf 3178861) (lf 8707908129171172032550) (lf 24740957888517)) (node (lf 12282405043) (lf 774704907478728732) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 9298122879135705120814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372026984762366017710) (lf 1130531062973005892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981046450943836164) (lf 711654507528044572) (lf 8560262135479863541828) (lf 10182981046450943836164)) (node (lf 1515701) (lf 1144037460319125600) (lf 1515701) (lf 1515701)) (node (lf 778333) (lf 139651399532616) (lf 778333) (lf 778333)) (node (lf 69826975162423) (lf 882780298319101960) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 990878240020267148) (lf 1008900885470511148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750240579768) (lf 123155772080156) (lf 140750240579768) (lf 140750240579768)) (node (lf 1843297) (lf 1130504670667014152) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 8560027918612425900046) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 108862657576996) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 116553870327875) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 8265060173910305767468) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033566408) (lf 882796796832153638) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 95118293049477) (lf 3252619) (lf 1044942872669356080) (lf 95118293049477)) (node (lf 93091568025198314593222676) (lf 1080950781652107294) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117540287063797563540) (lf 8855355988668131672116) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13577380161132323242088) (lf 15570526312) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237015) (lf 1080949679992627228) (lf 9076843028238220197958) (lf 1237015)) (node (lf 1564843) (lf 7895981168451274506268) (lf 1564843) (lf 1564843)) (node (lf 2056415) (lf 9372081008709192351820) (lf 2056415) (lf 2056415)) (node (lf 1112522164304265398) (lf 8781532959386884407304) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 9297942726354516951070) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 738675560435449868) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 130851414065166) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3539279) (lf 9003074047650059616292) (lf 4764852231)) (node (lf 26941189349391) (lf 14228414548) (lf 26941189349391) (lf 26941189349391)) (node (lf 990904631520952460) (lf 9371954890327439704108) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639725) (lf 108862053597232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105863866925062) (lf 3441023) (lf 1071975465952673840) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 954858788178526254) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038389123694614) (lf 139650057355316) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 1108016360619688046) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 819741998096760862) (lf 140753461313646) (lf 118208171532435)) (node (lf 8389107741) (lf 98966515908636) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 123159530176596) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 9003074032256896827400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1368103) (lf 12080930868) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 7822338308443889827870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990819) (lf 891797947900542990) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 127553281785876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9731907719) (lf 3440987) (lf 8560118003799113007142) (lf 9731907719)) (node (lf 131404458745999) (lf 1144037459110920259) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 109962840309806) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 12349300792) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79724123619464) (lf 10939924558) (lf 108863999754296) (lf 79724123619464)) (node (lf 135802102669463) (lf 13422952520) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106603593) (lf 9371954895824997842998) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101521842143284) (lf 90169080578056) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118757323341960) (lf 10603749406) (lf 118757323341960) (lf 118757323341960)) (node (lf 8523341871) (lf 9298077833243826683932) (lf 8523341871) (lf 8523341871)) (node (lf 6510338127) (lf 9372081019704308629600) (lf 6510338127) (lf 6510338127)) (node (lf 115457101795695841518534718) (lf 108861046964236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7046832167) (lf 1135007169977540662) (lf 7046832167) (lf 7046832167)) (node (lf 48933166964745) (lf 117658348077086) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1071941933398343700) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 9002902903167637831702) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p34088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac2de87268e8300d41e092b3091241342f98740a58b186c1d8841107dd4b0e2f98712a57f014495f52c18c3a4882018c02d006a00c47e49039096a0ebc2fa92bf882e0f5a95ec3a90c2613341f152bb872a166c0d852b98e7a1cfc30f844e8feb22143fa52b782f605d48228fc9099e0424952489d908e227431752b58a7a117244ec88511394ace1d385ed09260f02925cb0d164219fc59444f78762103c92544f589ea14ec27b52b180a205f2957c07724114ab628692ab88fe13ca954c6e10bfe1782951c31125460522953c5ff09661062351c3af0d454a961d483e3028e4a8e94d88448623184c26a83e2861f0c3c19e8310a507010407c9282a54317cc31d529f8712461a94ec8bf0f9d0fae1d883eaa53722a43eb529980e20fba16dc2db066a0b5a94bc565252b16442d651df80ee477a949c1550b3213ca948c4e707d51c9630485e70dbe18bc44c88c711761c92947c1c50096075238ac6f7171d1c462b285150b5919ee38a85c90e2119de33d85c70ced4a3646987ff91661ffa945c21d04dd4a2630181dc919b09bc46688cf10094a1e04880c6a50b1b8438742f98dc217fc38742f585f20bd41a841f1871a0e440f8527387160c228d0c26f0e8e46823fdd2730ff54a0e04880ca8e831b84389473d8e7a17443a05281a1a2434c35590cea48b0cc492288caa4e7233c46e51b3831e46cc2a64129825249ca93fc38523f949f60788223012209622dac3af0aca159c1ec45b38b6a14c42d9527b91ca20b61988831105949e6175927791be207e462881ea4eb187c3c0873aa4e715c48be41a3831a068a938c5950b5949be04880c8a4db064c0c680c8a4d712043765269908222d646488b4a4cf024407752658392088c0155263870a0e6a930c01d0bc10f861d483e0a4bf0ea403183e2916f22a445b525d853e0d4292dc1c70c461782271c11509c6121a92cc62300d207b292bc8c90f89202e45f880aa4ab20fc46387c2a4a7006c01080eea4a30884140524f893649364688867918a219a8c9c745232510661d784192497011c1eb52498bc21d34373854ca48f185c31b524591b6208a921c5550ead49061d383bea47f231c41f47598e8a1d623abc7450ead1b8e3a686e2a47b1a8411083508dc71b8c2a6523b885a154c22340d18b360e543c540cd819a00440684809871a202291cc56d0786117a91bc74b0b2e1cdc3c452318e0e1c042f0452386ba19543ae41b1831e06c2227c593246111262248523089d48d62a885030b4d48ce2af864f232548c63a587a3245f0e243c5522d8f2235f23b5c5730ed548ae3a487690ed61b842fc85e0874b071402286010596076a1d1c3a506660e8a914c05107a5489e010801b0b3203ba1f9c07507e548968c6888687e70ec4276862507e5488e2fa83d0a443071c17d81ee89730c34279829f08fe04f2256c4ad0972153290fc5f30c6d48762b684628f1b1d2c3c64deb875e0714029802a9173103490a47b58f6a22e26f4cdeb1bd2153290dc60300a60f5290cc8851075485e370873ea42b186c9085213821e0d4204cc19301310fb61d883eca4230ec41f7520f8c4218a41415209876248228cfc337050d216e8cf885aa41b190c34e520b8e9607c431186270f19482631483eea40f189c0f75205838e07c2901c36f0341215e42b88db110d04ee09d8129005548060928135005547fe2eb870ea3fb088414341a18ae206828fdc56d097d47e61d883f2a3ef0ec431483f2a3af06348eb51f5838e18a40f851f386ca0e828f8c7a11a6d47be41b87cb917e1f2a8f6c367074147ae2b88131098d47a63ce8d3aa3ab06348ea51e78ff2479646d8856a3c71d243b551e1919220d28efc62903dd21ae46d886aa3bb1f7444447bb8f76216a8edc8cf0ff547668c8888890e7223c439486f8f421e746c047b98f7221ba8e6c18d2399475e2ba91d586ca068a8e9c57308c947461b191b8818b15d406251cd8aee47323c3c74b0f0d473e0c7819301dd47361b981a2a397073c81351c98c8619ca456c8ad0d85471e40a88c511a1471611082828c7f171439d463d8c7a171431f51c38ba2175c34e48d98b8a171c34e48af8f7a23523dbc64d23711b1e46686510f6e22bc36348ad91b2236c45648b18f7622c28d5c35b235547068c688caa37f1d1c2c5867f0eed46f61b1839aa30f0c7c8c351bb8392072c1a851b98442095a8dbc4370a9946d63a483710cde1db28d1c74523451f7646787dc836703b40d951b3822a06c2409c8cf102546c61d983b50a9946be23d84daa35b194411f51ab8ac619443ae51a984420da41a851a786d64696097917ca347158c3ad4891826e0612404c18f02a606c2352c5f30c691a8e2ff83d681eb1a8c2e786a481e703cc00c80f48f7f1efc40447af8f5e22442e151a1a3361df28cfc8b311c14676137919b91c2201e45988069007236c4015199821a00aa8cbc18f0365465623f84c0a3271b0c3ae88af2323233c46647e791b61f9a8c7c8e30fdb223c3f6518d91b623628c5c39b066a0c2a3e0c8d911c21f043dd88cb10b61d748c4c52308e5461e1b0839a818b0634062836f034546162bf858317e11ef63de87e2a3072b540508b06a303175c2e383730aee45f40d0876d025e1c4a0d0c18d026206828bfc5d70b9e063c0d8815502a61cfa8bec18d034145ee325834b0a99) (ReplayFast.packedGroup 6 0xdc827861309aa0b8431d81ed2542178c2f8827d209a412482586df0c821ca445e88c3119220bc44987d90b86002c0a44037a046411c30e81c7206200041fa803725a618ec0f681ef254240e42f88275060641348248059008601047e482db1ed6095400482b3088608dc60e8c210ada119a02cd0470be2412482685cb204640c400083f51c52023407c80e302ee3dac12a802b1f920b6c11b811900120acc2418c20806f40c41098efe800300dc000806b1dfe01dc96b4001806e40fc02c800100d24044032806700ae3e747f686150e4d016e1c487a1074100068238001006d00c637087388003000480892d51dfd00262fa85f300b640e2000c05900ae0074039806f207e3fb477f8f9d0062411430e810300020b740f5825d00121844825827b060100067f68f9d035238a4000904f05fa07ac55d8391035900c630e803102f23f24084807d0f92051c41784c909aa212482783df05fa412c39f873d03d6172434b863680b3016403482d687bf184423583e0828f1f0c46387d50f9220bc42487c511921ec41d483e3028e0f7c2df80d700191cb62eb86a080b340c49678efe806f016477f9047006e14161d8861b082a0fba263c1c723bd130e2618533098d0efe24a803d0a0e21dc43c88c9110a20d446083c10b761ca2088c36304a100de82380591dfe044481f8037083a106c81c816f208a016477f903f1fda0efc30a811f899e0ea403083e3107e231c43a884111921f4c0ba92b71f92042401e8495023e06dc28243bfa07e41147f684cf00c2411c02c8eff075240440e3861d03de05d416e82fd1f92413c08492a28013017c1d484cf03520f8c9528843001222fc3e780dc806f38a401b808d008e010c020817b20723f247b59045092a065c57d92e3154d00de01b816f1fd900de1df90110c2a018c3968f6b075205ec0ba8085208a3f242678109006e065c1f1884111921f4c08f8489092e125482690390be6489e1d783d68e5b03e47ce872783524ada1dfc3a9038e187491081ef25423fb416e82fd209a018482786df0c2613543968310822340c408885e3077e106c81c85eb20921c9c91340df81be4a7694e88428e4f187431b86cf07450efe818863b0c3a489a088d031207e38a40888f6b0e4e3fb41df841d0836411481c92e102d23f240cb8495155e2c4c971c571033d4b8681f808b077d20ee31b880d8b8e1a82398c6190c6d0efe91383bf1ed51c9e39382d7a0220b5c8184727a07e04447b581c70c3a4b4c0f781ed077e1074045903f208a133c7b5903900760e2c030813f07522c5c18084f50e6209f48c3904b0e4e1844419923f07c51a4631b85e104521a4414343bfa5a640e401d861d038e07b412e83a90c7a18ec35485f12092110c1df883b110a20348118237052904468188111244f404416bc1fb2045044681f81c70c3a07bc16b841d208a04447f68307209e1334045815b162d044681f82d7083a411430e81c703da07bc1c582dd25a640e402083a9027e018426788471f92022c4878b17060202440159227022213c2180c13f1c523e740d681a915810b5e30e81c703da07bc1c58041206238a4046863b01f217cc7ce904d25c23fb418081691f920b5c1598cb8a5c304fc0d481ad17b94b7e19b8280a5b70e0c184833507354b4e30e92c3883638aa423c03d092a04241e081491066231c3ea4457875e013422b472d908e1cb439452b3859a12dc38950518c82196245dc6e906a1229e2fa84208feb04240a44727874e4acc1e0904d09124b0a346c5d30baa00aa2dcc2f306a116de3fa884688af11641ea445388ae114c2a6405b8932413202cd04700b64b5c2f185b70b72071c30e81ed03de18dc31d825d05ba1aa4393904f259e40c49108fed00b222ec81c85eb006a412436486cf209641443b8868d114e01f445f87c69177105c2069045000240fa393c61d25b5170602e92bc80b7016c82340018c26000202dc05b0be222ec82785c10c364b7431b863b20721b243678411006a412c8289023208a1dc410981fd2062404491081c703de3fb416e805909a201f439387c9105e230a2e0c05b207e1704962c61d25ad495e46488930b8522ae3418d828e5b221446045c19176413c309805d075217c431b86a90d921b3c825905120461dc410981fd2062404491081c703de07b47f682dd04ba0c4426a8847110a22ac460868d0b821cb245dc6192046084c0fe903120220bf43dac1c703dd1d063da883a820f231c45d405ba5ae4b4c962805b209e4b7481c90450c360ec482481c703de07b496782dd071640c491082f11fda1344083405ba5ba40e401a904525be404402d82012062495c3a052df8c364b6e0e392db03dd4b7630d840d1c5717d431d410780b238ac71483a7006a01f43e287c31192231c41a87d525660efc1e08149209a110c2448495020e3dac7e48049059a00ac09e809303360d4296dc2fd25b34b3c8185257a4ae01f2962d2c525a740fc967903125a64b5e80892d583fa408a000c05d0752133c00083e2a5a701741d481c70c3a48840f78fed05ba0bf4827831109aa000641f8845118e22a43e187d700fa00040a452d18042033a967c21320454b3617e81eea597190c35052bf875e4afa964c26320451d061d3803507824acc24a8741209a0b347e452c784520d4292bd25710691cae0cd813c8e4f)) (q (ReplayFast.packedGroup 6 0x16b2808c4bb0d453fb603583ec9f93344c0a18ce29f3b01ac44741b58b3606d27b5c43701313bfe5ec8317179938ae31083f09c5345f40674c218be218d25e2c5fb07a92bee467863c954f029c01548dba3861ce2467c7ab0745231646e9191106122fe2ca9196916722cc81381fb202922ce10182152019225e31181ec912b18a41f8488f8c360fc23e0c7450f811f4e8d887d2911b1d1491941f1831e07c2442c1c72415220e3a7917a91031d3c8c0487f86ba46b2393c6af0e4d21f61d792a886230ea418845238e8a148a3afc7450ebd06660c38198835706240d541e3837e078a1f1c3a907c506ce1c881b28ef31d1c3bc477f8e8e1dfa3bdc7470ef51dde3a3877690631d148d5475b8e8a1d6a3aec7450eb91df63a3877c8fcb20c43f24827911e209a42ec88f11192156447885c905f223c42a480f905e203a3e4c82f0f9111f6442847c801b221400648539166214a40ac8c51029209646788248f67233c3d9410b919e042a427c8cf109d20a646d88289037236c40d47f1917e1fc22e1c8970b8521ee44a85c28a5f21fc2974861910214ba414c87b0a5d209e441852e904b21f4297447d90c211f2198c82706611f4641483308f672094198410b8fa2042a006c7b3001923262eb8672918f063497148c38c420faa1efc05f07bd230628492968b830ffc2e048bd87624a62454c1c5251122860e3925891271d3493544e3876a138a3b5c7490ed521e61d7922890ef0e148de48758e9648ba423c3af244504660c881188ddb1d34376422b839208aa3c2c74b0f091e263a587888f171d2c3c541ed838e07b20f5c1c703d510e61d98438833b06340ce419f831a067a0d2c18d034907760e281dc83b707140ed41d7838a075a0ecc1c503b107a60e381e887a70ebc1e943d9875e0f62325c74f0c951da63a487688ecf1d243b347658e921d921f8c3b107e10aa60e582a8890f0ed424341d5838a07520d7c18f035d06d60c781b4835b063c0d6476d8e921db2421c35f23450f561d783d487a30ebc1e8484180e6210a1f7c62507dd20fe03992c0906b0e3c91b40d18e9603423f1c07723e90efe1d7921a84b715cc8da4009832e2aba003c02b0ba607b2000c009000e00040b7883484ab052c0154007800e210208fc255066e096a003c3bf0012001c822883f00d23fb4030811f207d0efe00480070fc6411208fc62908264842003c83f0012071c7f6811f00c240fc8ef82dd00d218a40038507209e13440ba8fc924220004304800907ea103c1df9038823f20fc00481c7023e477c16e80690c52141c8278fed09a200040ba8fc9108e40e4432c40f242120fe41f901090931aac31742778a5e0cc413b8882908f0e9c2f48403108d20fe41f80008fc7047c00087e3202220fe0ff9022905701ac3fbc62124211f8e209806b24111f5e321867088af17ec22b427b8fc60cc413bc88f105507be03481c724b2188c13b827b03dd141e034830287af20bc3fb411f8012047c0008175106907be0f782f185e20d4208fc001207e21241fe83d7202221047e4860b075200240b78fed023e133c81c83e3107e211446388a910ea1f5c28387f50912125c172904d209e17fc370831f0e25028e0cb80a290930024424904487af21047e48001207e00240348303209e219482283fd099a4af441f88c710ea141c2448497092a413481c85ff075e011c1eb816f011613d458b4865801221260bd8840906b20d48184843838e0c1c9034841a062000441ac215204507c60e381f10359208e0e382fd0c4e07aa181c1c706051fce31292908fb322243eac8cf10c91f361d487cc8fa71b8c2a68115090d1f3e03b91f68013002481143c1874e0f023e1c1c70f851f3626783e28f8b4abc18747c385f6477a2dbc07123f10c0e31392cc8013002477f41098ea63602004c2170003411c004861b076200041fa810906063bfa084d2d5021112ae255854c87df0ec403a84ed07e1042682380090c360ec400083f5021240421f2c56d09810f861d8830380d60fba084c07707dd00260048057207e0ea482383031dfe019c03480651fda40447ce81bf0c2a0f8430b86192096413c133846b09aa0b9408443e186063bfc1f09047000240fc961903907ee05ec82243e186063bfc8189023001201a40fd90108607411c9628001060640fa0a4c8c9114104260f185b707c9002e2f684990df9002681f8001208e00241f0904507fe0fdc0058eff2072404496181bf00c6185430b861902de05d4825904f1fda3f24266810905ca05243eb88a90fe64b240f147b1918e1f321f0c17b07c11c9e11b85eb088641421f0d023208e3bfc1f0861d03fa40421f0c3e11dfd16fe01080f687c30004181c3fb2072411c1fa8e2a8013002481f43018bea0c0216bc79f028f164c2d8400985ae002c822800900ba018477f81711fd9002e000904707fe0fdc77f92d3207100260009047028e002c823861d038e00041fa80090c7a07b40f7838b061a0cd41a282870d9a0e72004c00b208e18740e3800107ea4b6477f863b0c7a07b40f792a1071641342e48fed1f3a40c47148177035a3f2416d81a900120acc5e283a30f42143439c400ba08e00040058147828e17d481c83fb02e23bfa180c4b5257d051e823800107ea016630e863a806f236c41183308017411c30e81c720620ea400083f51fda) (q (ReplayFast.packedGroup 6 0x4f26340877ca78f02a4015533d81364cf29e2c5fb244d4f0e9a28444a7830bac93b877aa77f02f408253bd885a11129b5c35926d61d6a3f5c81f0fd51e962b487a4a777188c0f54fc5823a3f129dcc69707260a0c9dbc06f050d4ebe1b793aea76b02f423153b3890604629c1c1f720e11e963d29382a76319fc3be53af8ad64cea57ec36315fe2bf41c4936507360e848c3831d0f1e1e746718d17275e4e8c9d2c0b927494ebe10d8cb906f20a6468e81890e8a15541ac803711961d6c37b93a3034234429d6c2e7035209a29d2c19d04ae094409693a4a75309449d2c5fd03b54e7e1b1936495fb2bf468f539d87120d8c9bdc79d07412bf61b1939d26f62bf4354876f07464e943d6539da6f64ea49ce831f063a0d8c1d0833f273d4eae1b1935ca7530d8c9d253a788fe13c257ed37b06c62bf499283a107460cfc18f939f274b2bfc9d1857726754e7e9cf8d1c85d349dc174539fa73e1e4c68b539fa73e4e8a57ed37b15fa4e769bd8363273a4e8c57f80b9033a2dc60ba810495fb1e9c57e8d15036e2dc49d0c0b923994e763c78d1d273a4e849d1cd17036e2dca9d0c36307360e0c19f939f8342345c6718aff197234442aa80b905320d6437b819d04a21d6c08d81cd11a2205415e539d86c6345c57f81b716e604bc9c4539b8dde0b529c8c1e105d14e2605c819ca6f74e249c8937b27360d8c99283a107460cfc18f85b3062a145c5b98ce31a3a32e468888198ac620629cdc3630ad2478c3338d18a6f70d8c9c893250ede0e8c671935d18fe0a442d9851102e61cf46898fc926f54e662c885110b5d4e469c49390a72f01fc07b5395885a11ca9c9d02308c54e463d587a90f1e163c1c083631a322dcc68e835f0ac62bfc9c8839b10ee0cfc63f868127254e4657f87a91a3a158c1af87ab1a321e3c2c7838106c60c5418e831f19c632e414c939118fe0884685867f27271df446e91910eba19343278257017a341a9c8c58f07021a0414881e10efa237c470881f100e0b9c0d48270a71f01bc015538d8d0222b29c5c35105524cce2e49332a7134cac05c8afea70f019407b5385900e20829c1c66723c54e0646a885d0b4d4dfe334937d817a095a9bdc7211fe922b6456877ca6f316544045377a51a08ea9afc7470e420a649af537586ce4d729a7c391269d4dce31283ea90b7216c23653718f5236029b7c58b085a4da240cc29906b21bdc08e82bb103220543de88d103321d7c04d864d04ad4db6345877ca0171c846b545bf8d16036c80585bf1f854dae8e382baa6d31df442d8472a6cf0b641a28252a6cb0e243d183a08e5b4ae430f872ca6c7209c471536190ce126a9afd27b0efd4d761c283a0a6b70e1414344a9895215329acc56b20914d5e390877aa6ab14ec25e53498b224d223f0c4bd09820edc08d87e108914d4e1aa855901424d4608e8198a69f03a445f534d8f464d2e1c491f28fc31f840cc53498a1216ba42fc0e9050d1efe3df885e8fc3214c3f0487390e6238a9a3c62507c14d1641788d4a68718040eb53418872153299fc8d3267b214c225533b8172068a99cc251044a19c299bc05117894cd62fc870f2667175c3385331809e0752997c38103561dec09f871706194cb62fb81d6a65715ac8ea53298ad6068a993c07507d94c961c1831d073d4c8e2fb9321808a07627cec4151f394666036919884ef11ec13b531f8122041298ec10f0551225e03788968b7f01b42df8166a63709bc40387d0a63301c43fb45ed893217b298bc7bb10c112c603784b0a62b00dc40882baa6270124395813d23762a9a988c5d70e254c3e1b2839aa61b00dc3fc823ea6171744396530980960762272c60309c94bd602792f4a60f003c0ed53058dca0aa2395c0490e5548860399220a607013c30082cf03b54c0643684d6a5ff01341e952fd8c06014c1ec52fb8706461a324c64904551396029922689c31394270854ca5f312d443c501180a2404297bc44b10a6218297ac5f725e70b240ed52f180ea4852977c5ef24814bb614f830ca5d717d420b863a8823186c208863aa5d318a40f652e787ea18ea92ad25500f94afe16392bea5cb219c29752e38c02076a970c61d25414b6629884f2a5af171490852d586d246e2969c13723294b3e0a78118a59b17dc0ec52c98a7616b2962c49507814b06033808ca57f092c0ea52b78c06076a954c36307364a9619f8256a547180c0ec5299808a0752282c06b0a09119e097836b0aea45f2230c4610a6a119a94bcb1716364a4627e8b12a51319a436a489784fa188c90244b184fa225a255c4b109551f3603087cca4d70c741cd522384ba2282322c2490c8a488a1efc2410ffe1f4206fc05f07be099406f5259853e0b4291bc62703d908a611485e0a467226c317522f835213545f544bb89760f62914c5cf0ce1488e049822aa4370e241d051ef870e0e8246dc61f11b502962f5808f007608dc05291ef2481482e46c9246a413185c2f886c90c6d481e2f88636a3eb0e3c1a851df866e068a8dac5fb07b146b631091f8a357159425f51a3872a46062cd9196a2f7159c22e45ed8bda0f02828c047209f17d41ea504d8a7a16c2825c6190c7541261b2917ca08f414c80981ff20494116644814318e140fe30c92c2a0430e1c0d648b3916640cc80781ff204140e62a1845ea063159c22f90238a7a) (ReplayFast.packedGroup 6 0x152c29c945108ca514c4c9545583b207142e5802a932706440c98993132a00aaa29d4531b91514619c834b04ae51440c881931bd65154a2b841b28b351640f982091b29516670d81fd1b25515ea2b820b03fe386aa2bce2d03e6392aa2ac19303220ebc01585cd0a9614e4a2c499f836e267a727c3390696095ca2881910326393ca2a802b038a515aa2cc46307a9515619c834b04ae5144727945528af07cc71854558b960762a28c1910326071c0158ec30a72152c1d7846528a214e42a583af08ca08d44ca8dc9075e514aa28c5cb075e514411b899528a7110c749545183b236faa27c2351b7d513616581d6a89717ec2fc84bca893191c2a65447a39a0124344544582be058c01554438b021d1c0c385571049510623f850b097d50fe1138286a87b0ebc1d9845c8e13154c9ee47038e061c242f04165871a16640b281b0a87717442e28712a87310a4210861b23f150d61c68153035950ce2cc8155035d50c623788718f7621c2191c59902aa06c2121c38d02c206b211ec243064608f2a16d1131e920fec89653e786e61da28c7c381231d2bf62bb93e68d1315dc34442bfa38e0afa15ec57715f90a2619782bc850b0a2419f828488f304c4463436b86d611e2291c5532702148aa12c28d043a08faa09c09b01f94ffe332845ca7af11ec4144fc98d2e3f229bdc73726f5122e2458828a74706ac06980fca33b05640c14fc987261e2a7e2c56b234d348646f877a95fb04bc3444a15817647323cdc5690b261e6c2d8468986e645f2342c0db0d1609ba0e8c0bb033d06ee2c885110b5900e65ee8afd037600e40e8836506ce0d8468c87ab0d0a0c7465c8d1d16e616cc28b851102f205cc33d8d111f923f12342cafd17ba06eca16803883a32bf45ee81bb0072074418f942c853b0e243d1941684d315a4a0941d195fa2f740dd81d104d10a6e345919d0efd09a601c936524d62dcc68c8c371a3e32e4671835b0f564d743a3831705324ffc63f41d195fa2f740dd80390ad645f4a1681791a3203663d585b2807350949d18c3724d650c401c83a3062a0c7c68f8d171a3a32e43c994328073348493581890f1e50d41ba83851a2e06dc68f8b7315fe285450c8d1d19c631fc9f7835d0aaa087414681e11a0e148c32a88cb11a6463440180370ffe3f44134829b053a08ec11f86850d12035406c803903a24f5aa1bc62703d550d6935839b230e0c5465c8d1728670d540db8b731a3a338c0d085550532073c68893d10dee4ff2a18c05b1a314e8e61b8d1927461e9c1d1831f06ce4d749358577239a45f4a0e809b0236193465c8c7f19c61ff614687fca85f225c081542d919e3462a15c78f074550a61c4839aa84f121408c542586ca4e8aa11c36524d550861b387a92649507e0bc85b2837706ec57f541d86ce478aa0dc3670f520e82a0cc5910a2213cc29985aca817163c1c087212815505e1b0831f073d505603781e8a7d308740f0826aa7b34f64468539b8d023f429bdc15b06193f461c0858f0ef93dde7bb81971fa14c4640a82b8a3970e243ce839ea2530c749314a178b2e21d23e0c293239506ee5ee8afd037630dc9d1836503424fbc6888d070ca61f042bb91cd22fa026c08d812f197249ac67182930ff921e61c4937a8f83345c6838c370ca6154468e835d0f2e1d7446888d3102a1ffc3e083890736461c18a8cb90dee4fe23e0cd171a3a1e5c2c186a91a3e1eb41c0938d26ba31fa2dfc67f0f824ec223cc12f033906ee5ee8afd037611e41b387a926ba31fc23c83670f524d742b493250d5250242d980f50a223f24689873d19c6342c68f87210b7d1f8606d87bf84de1efc2394479986e2dcc68e847901421f8223cc4790fc3341c2b394091a3e1e44a0a883088f319442b1874506b6062443c8cb90f8e344428b85651a161634216844b109a214c41488d308f24fa437787e090f319442b1874506b606241b0831f0fe231fc1be821d051e4fb498688010ffe0a5c3de88d303324fa408d939a8fe30e148c347c786b64d4c37b87e511ae4fa20ddc59f0d5206541b281a127de15ac99581bb22fa029c05987f1024204bc43c87c71a0e44a461b86530cee285a894c7a90ed2478c7afc5f9262219d250bca1b142e3444683867b1972347401586f700ae01fc8948f5f077a01f2a0ac8cb231a4f2c68554138f52478aa08c55f0eb94e36147938ca81f1ba498e540d86c24d72a05c1430efe463e8c781aaa8131e8c0a35407853249eaa02c0370ff208eaa01c07303d11ff61aa8299062e073c15b87fd048550062fe81d69f8b1bdc7e253ff843a0a349d6c1e10fa134863a387451a411f461bc818906621f4440f880727590ab61568198a7fb471c15c42d78ace0b5a9a4c56526914fee22585290b4d4fe614981cf04760cbc15c53f7823606729fac365073d1b060fc86c0a7e7075c9f8c6010bfa1db29f7c0bb23ad4fb610e828f047d4fae14c81cf05714fa632a855f0ebd4f9e1b991e2a7cb46349d853e38abe148a9f0c37303411ff640a87fca7bf1bdc9b553dd885a112a9edc64d0ed94f66433849ea4e7079493953d7801a21ea9eac6630cbb19742f053d3810a04129d8c58b276149ae1c1926aa7a30d6437b875a95fb2bf45ee53cf86de02e40ce8121025a01fc93293a48f4b0dc43d253cd8ace16b29e3c0b5278d4f2e2c683812761)))) (q (q (ReplayFast.packedGroup 6 0x37f60bd82d49bf31464213405d8322064c02e4df580e60bec0f44df1859213026f7c51b0a220faa6f0c00f01ed374603780f69b9f158c1af875c9b9b39bc0fe8e509b9304140794dc780ee4ba26e2d183155d370e1098e3c9b8320f46d7495788d63222495c92b036e255a6dfc6b31425368601c802f9b4200bc1fc84031d5936867468e9d07fa3a5a017c02f1d6130f62e585cd005500ce2498a62805f0fdc76b4005800a30f401792091d7d00be0178033038e223c7498c3d0c46398400281910a8214e42a381931b4217f402281db00560ec475482151cfe0c0c91083a505923b4470784f91d9637e426284d5093235726d0cda51cc130f661e802f0066071c730819103263afc6d083b1005601146d2c20b0001368661e8ebf1d8e00bc01981c7111e3a4c6e48e610326063c75483f9011e378440780ee9b17022c31d4c3d86960d04019861d005e07b41438193031e03bc0458c3c989b1b3c31b4c3d8066187400285f10c75223e0c88193075e011c015480f811600e236ec41d0c7501760e28045005500ce7228dc9005e39840c8818d0a72151c0c981ff03e607ec75f80011cfe07146f5804525ea0e940158e931bf23b2c2628499032e24ea017ce6106960d040c9818f111e3aa40198ec7005e0a0c72280f704c603fc6f0846b15b900be6d4888f1d5200bc730880f1d7e01740c881930412084c0008e7f1bd620fc1818e931c1e3b441fd86dc806736a40028e61101e3afc2f886c903fa264c722402f8322064c0198deb005d30561098e7a91730824716488f901e3afc00285f1182a15042a388b9187a1f0c208830309e650e44474c3d9cc236a41098e7e9877084c7444c398d9e0e72611d04b09e530566d48b3b9cc207f47224035901e39846d781fd1c9500be01780351b8d264e30e8636932347fc3394033806600bc6df488394f6251c0db8980907b36941fc8da0901f398410b8da88f97108c01c408f811e037e23580de8f930ebc1d884248dbb4954188469189f21354537468d9c3e07e471c40a58d9e0e82051d2c300fb06440c9868c805b099c71c400586960ce412b8993014a39ac6e180051cba014c0238e1f1b3200b410881f71cce38e42fa841700b100b60238d9900a237c473280531c3e08e40c685410a8e084410681f7005a399c72c8e39060620fc30e8e7309e6382c3da84d1167e313408e831b184500b60238d9900a6387c02885390a8e0f24260821103ee399c9708e38800b02946e18e6b132617ac22186dd0472387c0278df1008a3664016800507ea101c1fd86911ccd00169208837107a1f2c3e4807d000a028a36ec5390a960edc23280a51b8639ac22183390696095c6204691a42a397a052cec306720d2c12b8993014a36a43488237031a011c02186dd1bea065c0428a9e8dbb14e42a5804708ca08dc44146918a9614e46c58047008a11946e7880e814b029436e8b3b042e373430b8dcd1326005400b83390696095c1a081fd0412084c6e08dbf132207b42fb86909677064c0c780f704fa07f46e040a5814a229610b8ebe814b0824052488388863102407d45318810296052807b28b208dc4c983390696095c2a581910a72151c0c98deb009e17dc2328213101e513426281fd1c7e37bc7298443093230ea407c1fd1c79029610986dd0c2e264c00a801706720d2c12b8341096207b400085f7014a1a462eb8690814b12c430b80170322064c6f585f724b6203c6ed8e7708864b9c052480f868e151c1818dd08dbb264c00a801706720d2c12b854b0a820d0429c83470a8e220c60a8283114a082410b821313221b747198edb101e3a224c8c3470a8e36fc6e68dc5101f17dc30e83031bfd1b7629c854b132615042a3888306960d0460a8283114a082410b8213187211940168015002e0ce412b82370dba26442a08547101e389c73b8e8d0bee1f0c18191f7082213ca407c2370d5e203a4c8c18d1c5a3a740278443167637f236ec6dd1d3a17ac393844307f6228e451921924811b7630883a9046e190430e8c3d1c4a39dc2fb85eb0e4e110c2f0889f13221b743d74c3d8c3a0d1c2a3883f060630f42fb8dff8bc23746a2686ec987b15041ed854709f2389c7038e350886135461e4c3980a60002452cc391b51203e39388a5101e097612e82949873264c0428193031e0d2c1a08c1501de0a1a60acdd1182a30e46c99459042e07b430e8e2c987330546e894590412082c0f6861d1b5d30566e88c151b7e082c0f98dcd28aa370260ac5390a96264c023846506720d2c12b8dd11bfe373c0238ea11c4e110c60a82631872386a750c047041607cc75084431d3a515471f4ea1810a2b2a6ffce33041607cca2d4dd193260ce41a582570a9606440c68539032637ac0278465289e3a846e88dff088608dc59dc1971675516e7288edb28ab18740f6544f8a72152c0c981911bd611944c9804506720d2c12b944f1b1607f46e081ed0c3a085c6e6544f8326063c11b944f0886305461c80f728a130e660a8541068207b4313878d18861a2c61c544f9b4207f471f81ed0c3a085c74e4e3189ce0c32003c1c7000d373e718944f1b9d38c611982371c615146a28826504c23942a28c54b0a8214e42a38dd504c637a24c9c9931cc1393e0f980009327393c19c834b04ae06440c98993046a08dca2a8dbe9327393c19c834b04ae) (ReplayFast.packedGroup 6 0x436c35590dca42b161c6c951ffa86e1f8c0f4807309e922162cd8395110947de334811e8ed719943b551cf8cfa1c5c72451cb8b164db28d7c04d097d46a6032806d02fd46960b981b0a30705641f484f4a3030ee422450518a66150c232504583963a12778c69701a106ce1b4839106d6469405680bf0a6214dc0d98ef100553ebe22190fc84ab054412a4fa38ca2087411d4f9d82964eca7cdc18525820602778c191054246a2749c513030503b60768e929dbf078483a4edb8f1e4f8a76bc1cd05a13b4636f800a9d97465c0488e609d8f01cc0f64ebf8b36202275bc5790a993ad604a8e609d631c3416a4127824e04e40154e558ada3952756c3c308c13aa6a2281b09d43190c1294e9d886e3982442c88500de4602406c5c510193a5e10d835084530d1419b834b04513a4e075802a8017002c2f64e8d8ca230fa744c55f0ac62dea742c2a1005539162b683c31c8a12f273fc2831ce60a1a737d17d1cde068a114d1bb04520d4273dc04b259939de03783029ce701bc3da4e6f8092032a151c2a306a139ae1d783b1083d39962e485c50e7d392e1b48e4a9cc306c48cb806d01e1397e02683d89cbb1b9c2f04e5980d207a272ac3c308b9394e04a822a9ca30f0c28c84c29c97094c160c2c106a139262cd83950f1939162a1845c9c87193ca084e3f86fe4e32709cde9279d374e7078e129b270dfc9e446078afa374a2f2c6070bc9305660a8ebe862701bc189483d871e4dea23ecd93107900f601e92c483170eb423e410b8316042a6f6c58f1bd937ae1bd8dea9c7b00fc9774e398c025132716c55b27a1389e1b391ca8bdb00f42f64e2586de4cea70fc04b257d1fce1d887f28623018418848bf870e22fa0d9c18f03650ca61b281a0858b17f4194410f858a043a25dc5ff0975386e02992a284d30d9c1344e178aee4f9a70ac41b20a1225603b88949153014c4544e138b3603446e688090c3e1cfa707c387064538362ca85170b5d38261df845704a1381e0d19447019537b61c0877a9bd7161c9ab4de981720daa6f2c7a110e9377e19f833304a5376e3d391ec9bab16543d585b09ba713f48d74dcd8b360e543c44dc982a60e341844dc3a32e00e26d7c283050e02449c74da98cd2095a6d0c57503452126337876a88ab0e4c34b8786836b0e540da43298096093c0ee42ef88a211542a642ed85de0ca41764327864e0c94430472b8b0a11eca1884d8833701240cd92d10e55043e08793048977014425d45e58bca21226cecd9d1b42085c1028fa29b433ebc0fe8fa89b3b3bbc77881ff1de5366677781f31dd936567cd8fa303ee3bc2452c191032622926c9c401080e3a32675c00f242130ee03680f6987302f43384c159d520fe47494b3b8cd2032245cc01f24c122960e2804b00551bb600791ce8cbb47643ae405d9d8600b6016805d114a398207fc0ff1cce084470f40ff842e22e202ec05d1b5100b6904805d1b5200b407f8c3b1cdd03fe02e8d93051636a40168005187201dc376806f0cba11ac07f46ed982a397a32ecddb0426376207fcd930516001402e8da9005a30e403780ff161900b6016805d1b5248246758b3a805b197402e8d93051636a4002807300ea01b49048dcd0dda00b472f81fd1c851bb66ec81fd1ba900b6002806d068201cc1a5828108d61bb4a28802c8ddb03ec56e465d9b260a2c002805d06960d040c7865d0c36187430b80790506372232ecd930516001400792cd0be2076c00f81c5068e151c32e86ec987330e46e18e38987307f41008e588ddb0d042f88339187218da32ec2cb0dda197431b428b80960a2a6c9c05d1b52364c0004c4d8be231326c9c2091cc133ae1a5834110464edc1814bd5a8b238e470f81f71b31255e5ea89571b252f566ce8bd51b5d31ce6b38d430cfe358a3a0cceb18e636ba005c7410015364e74282111c49255e10c895699d733ac72581f71c5933ae10282111c3531ce6ca81f91b25308e75883fb1d392f5610782191b25255e6d7820d1c591a360ad8180851717f412781d880bb0d0402e80a386720e6a02ec5410a8e063c0bd816f051601740e38303111e13cc34680a3112a3682051c08900fa028a346c61d01470c743da405d82de05ec2a08547014601742f8841518463e7202ec28b01460ec402e868c81470a2c0518313a39e03e400240a3851631cc051808b011201f42f8818d0326383c00240a38be205bc2a0854702f613c41a58341068e063c825831319d6021403e80a318421b24140895717aa390c7248e071c7d33ae713808c98e70a2c0bd8ceb0322064c639841e99d705ec14581910326063c01c802f18e737ac346428b831e020c01c817b02de020c032806900d60a2c00781750a72151c017868d278a0e94260428b8a82151c278834b06820d1c0c785f12412412c145831312ae2f5472a8dd51c863944235922e97ab2f546ef8eb71d6a3ab413382e509a231ca5eac3410a821e342a585390a8e063c6758edf1bd20b9426a81a917a933ae0c78bb91bca37b426782e518e633ac3458cfa9773099c23590451771255e2a0834b06820a2c2a384f11c26374c7048e0d1c2a385c266826712ad38d624c8c869c67003c713c041000930f60c881931879383e31b926d0cd2031a346d4570d1a399a705c61f0d41381e1fb80389bff0d2c19c818d03260324066804b04a5)) (q (ReplayFast.packedGroup 6 0x359a792d02520de07dc7924f0fa71a3cc40ff82151e1d3cc69c68f1503f63cc2789c57308b93c068098f1303e63c02809c20903fa404aa93c57508b954961ea80150bc1548e05b802aaa4317342ed8678a64317f499052cf85424b3a167c3bf059d2dfe2aa85570aa62dfa449c33d112512be2aa855316110b3e25f82cf097912a625784a887df39241ca83ef03611c1638284c0a20715542ab855117213ebe7d79102a823033c0825367a25645142008f46a3eb0a3477d503386d24d9a807c5fb07a1397e2fd8e5e858f01ac022808c85830b1c1604efd8e960a7c8fa4219a066086477e81f90422504210cd0330432080ca084efd9dfa08148075033a06654840fa820d2821548683f81f71e6140ce819901504023c0aa8fd51f2a4207e41088f12aa433c041029012aa3f414c7aa81f7212d3c7678e906b20e208647864f1daa3e3c9c1018f1caa3f081410090b0aa3b0fc42e884869d0b46ec7428350aa3701ac08152978b3e4a5a84cc26504c2426286fc26721bd54662e885c50e19368605d8da0aa2f160c291539186ee4e42694c5550aa6154469455158a660462986c2d50dc23ac69868eb0aa2715f429155118afa135aa87c5dd0ba61cfaa86c5711c49542e00d800f027954262c481430355541e2ee85cb0e251fee9f687fb1b2509ae146826aa7d30a4c34093e884d708741355505832e3dba7e3c1cf05263f1aa81c6512809540670d9401251e1182918c56f24621da2a7fcd932382390aa7ed1c10eb953ee14c8e8c83cb055c0f2830ea9f34a3c998819ca9e7180438752a386ca4a8a182c30529e553de97181db0bfa1d9aa2ec01128b953d60b781b081df004400780ee9cbb46c472e854ca9e7044c374c6e9055151a61bd872128d249dc9c8535186ae4d42a6dc6890242536ca1a53518aba4d42a78c1e91cb201cc0be4b31830e062459854dd8aea04b4a6e54efa33609b2a76c31d074553ae0a19278a9d30a6418b858f06fe1c840a193910fd71fac0d54ea98b323aa2a73c20520f553960fc8f48a9c70deca3454e1a686500494788a9266251f2a6fd34328021d9aa6ec0c1033d536ea2380eca49318949244e9d8a7a3a726bcc5c51af147be1bc838119fd3a3610e83550f651d661ac875e855f46443ac91db0f660abc11d4d778a4a1d72699c8d90fad34be1b291ee98b331646998c5d0ca635da62ccc590c9e3a3262ccd2f18b121261b88848a9b30dc41a854d7879e0152a6ac38926211b96372870ea9a71bac24282a8a9a30dc4337948d04b5533e14c82b8a99b0c8c39e46ff8dfe33f2153c74d054e0d42a65c5d50bb61a726a3c5870b16351aa64c7ad275551a62c39468a98f143426054c586b2390a457c8af1c5935e62e386a69a9f353c6bc8ca69a9f353c65194c38cfe322a6a7c6811a9d530602080c89d2f3a5c01b54bf854a0c32a5ec38726230d8c1d04331a6220cc2a5dc6e10e7552e630d85e09af34b046bc54b7866a0c32a5ac3871bb552ce0ef80d3050152c63d083a28c93120c24082a884f309e432454af866e0e6aa56c15325b552ae0688dcd22fe382aa54c1df05cd49e61bd872124f237aa970c7a11de126462fc89909b9350d40a992e11b91529e2fe8270a94b08848dc94a384a65286025949f8bee076a138c04503b509b6138832b04d952762f986370ba21c3aa4dc5f7023d526630e8e72a92f158c08e93dea92b1714387549382960aa2a48c37b27614ade02992b68fbf1f7c40a82b6a91f086c01b548d84ae094ca45c04b25c50db61b69027073d52263cc8ef0a90f33f46be86ff8e4235a237dc3851bb516ee37f85bb0df5521632186230d39499e143828300de499aa41c019001e032aa40c025002e031aa3fc36d0e1615bc3b6547d8ada11942a184c4a8f751b402282d0a61304bc984836aa8f30d849314d2f8caa34ba7b5c227015e3daaa3bc5d70b9e1cfaa3ac3c323f551ce0e481c7050549ce0f2927300da0a12a38c5970f1951be3f582e6a8db0b4498681d8a8d74a3412054698e421dfa963c74f258d142e23f850b28cf15b41e184bca8cb173c339416182c205740155463a8c201cc14042a38e9a0a8aa30c2870502517e31187b4a8bb003c0785027a04e385a324c0950c91516e370863f0e194c26986930905a14c36168860105a914b6946875e8537162c14d423f847e4c34400852d105e112aa2cc3890f42505a137c37f0d0209baa29c387232d51462b6845ca89f0ddc1bf8cfea89b0e1c8c35445841e41c2970d2e1061950c61be837f180d50467878ef9041e3c529f3c531097d4e0e2a28537097d4ba630b92e8a04f0b343444efb9df6409c9c18f269df73bec102821120194da62c59368a7cb01940348280a7a3055c9394f2d9e5a41ec0fb902e9df73bec0fc8f0ca79f0f6497e804d04a14f262e985d90d394ede1c3839ea58b1864962873aa71f14f40568098a71b084c10b81fd20fd4dee3d683a2a6db0dec9f2535787f23d027aecf1b1e5a07fc7ae4b3b9676094299dc1b100da465a982c8cb231a37aa6cfce5b1b3e08546d84e5b9b36396c10c8e68a5df491c31b92e98c321e32973c34504a14b86313806f03d94b4630c873f258b172431b4d4f8d16353a960c6831aa54afe8418f1b041a407a951c389073d49b69dd94370f0d49860349236a4ab0a1c1408623245f01a43da50dda1be) (q (ReplayFast.packedGroup 6 0x1d3c1a6874d068614dc2a281c51d8a1a7476486110c82299c2f086190c3a3b4c723803b1b965284731828304c607f40fd8dab1d0236a41d292f51bc63b346fd84c508d638d201dc1bf0bd60ea43a58443007620cc91f87af21021c6469e4a67802e4b3434e8e951b460d3419d85370a8a095c5338e8125ea522c6fd84c51d9a36c624c8a6294cf398c2fb801703b6007c1a68343042607ec6d58e471b520a1ca2a469d9d8a17dc3a7834d0e9a0cec1a181c50c2e178400b92cd0d3a1b3412b8ed5073a3a5429b87490a8a4bd4a458dfb098a3b3424c875314cd1a763a786170e961a726d6c74f0e921b243384da9808a14dc07c91a724dd366e1558ed09a371d3c3a68749038a17dc2f086190c6219c48ac403b807655e2234c469105122763a6874b0c4e0bf439d4311913a0c42686c7490e961eb2684c04f25e52a0644d8a8124ad078e0f186830d16346a0f1cd0d0d02342202bc3f503c6015c1df8d9b1b4f36ac1fd8e9480af015c0f18da32ad618746d58e4703fa398a6d1c5490a6e117c145845c869f152429b834f1c36117a1a7c34d067636a202bcec103c6015c1a74d979d22369c1fc8da2869f36ac2008eaa83c7078c95b8045293e015c7578ec083c7015c0f1834e89ef05ec1cd41e39cc6078c0348e4700ca378c6cd81e32ad601fc1db8343069a0194034828104c22b742358ec90c2e13dc1018d969b37015c7554d9786760d246cb817b02ee39e495382d49b2f015c1fa85370a8a3a6c73e84e5074a37c227bce69063e39340fd8e8683c70cec1a48d9709ee078c95b4d9780ae0d3eac1834e9b1f07ec72344f787ea01140468057069a0cec1a78e1b077e4dfc31e8ebd1d560ff4760434f9d2a3af41fb8eaa85bf0d3419d81d503b617f412b405787ea015c6cb8d8f2b0a0d0c1a482df1d0605c40bd8e311cf2080c72042df9b2e363c1d8874f0a920d3c19d853f0a6e0d242a281c50c064adcab584f70c524924310813703c613041d282de83c74a9c0f14d9780ae52e46cb8e9f2972071430186291c9a07f47344d9780ae0fd410b82051b2e4abc7204d97838a180c3148e3a9b231acc73146598c821aac32c4d8f838a015c6d186030c52365ca5c8d911b61015eac280571b1d36460ff8d9a9b1f0714306c6290b87398c1ebc1ff1c8d078e0bb8dfc80af5614201840707ea18042fe85c50bd20e9c45e92d700ae01d403b806b1b22365c6d68db31b6e363c306957d1b6a190413381e32afe36e20f1c1bf0dbe0b942e183d703c55616a5c8ec0ab0705ecab854b9838a17dca5c4e31898e38c444a46298e9e1d341d88628aaff1d343a5957eab030b14082557f8c4a139c39c54f38e9a1d2416594f2aafb1d3c1a683430e96188498c82810d4d463e2c7918ea9731d3c3a683b1297155ee3a687490e1955de301874d0e9255daa9ed53d09c955e62219240aaef12cc3864e918802101c7484e83aaee3af273ece8307fa39f2abbc4031d2955d6274932685bf0d341a1828306920c2c7698e631c8e3a0476482df04c631daab9c0f301313abe75583f91d293a6e75783f907fa3a6a757ceaf08063a42ab8c33b06860e6aab7ce4700c63aaaab6c5c50e7155ae3a7874d038a0ebc30185e09d673acc74f83fb1b61555e1b39556aad3505c09e5567aace2c8c32a8b04aacf194c3288b08aacb0d940ce42c385864c7281cc56d20721312ab1c1b1007155862ca83870361522e165948aa57f4afc10081f51e15497e0fa907aa103185492f48a3888600ec45187269e6707d47884f17a1023c1479981f51e2d4206840820d0402405a840d03503ee4202aafc56d0979557603481ecaab702f408f555986ce1d9a754c3871d51555e3d48768a32b15942849194aaab0c7c8c383a32aa70e243d6555186c649aaaa7c3910b36468c0d8814b01d955362ab8aaeaa9719943cc8764aa930d9c3d3876aaa8f0e4c3c355458c360faaa84c66b0e0e1db2a56c79d106949ee3a3821d24f6364a9ecce2d0dee4f62a39c38103553c9e7938407080242e2983c1eb03d2171498353f983aa075c00785c50f694e9618e94aca6bf0de4a844d478b02351a997c365276d3e760928f9c9d13155474451cb86fe472a706c5651c19437e1a5805d0c9a0ce412b45bf8f2216fa84cc58f265d36bea398daea0df0dec9af501186aa4fe27d6c36f27493c9610581f321190a9e0c882a69e033c047924fa789d254e252cc2d320220b42508ca111f4e3f041318fac9423426486f906e9417296450884fd1415550e00c800f019d2966280850314b155065b9850117314b3e09192ceaa7f3c8c0fb906ca23f17d488f4c038b02160c2be8c02aa7b12cc16a553b823605f2a9cc07507e13d5600c800f018d18a631485e09cbf116472f4f43908213ba79dc21103ee4232793d0bf07f64322790d10b1e763d0c7aa4f1f9e4e3c7c1fc8f20aa6f07cc1048f109fbf0714a9b4e5b8aee1db26cfcd9f1cb50a867ef81971f0904ae00982a1025651b278ec4072221367e6cf8213042e3a1a787cf0f1e39447e0269226a217442c88f83fb227154de0e482529e870fe47a1510b8802101c88555358bfa19e2a99c4e508c14b3e24292ceaa63154c2a88b00aa5f08d41198f86aa5b15dc8e680911c0d54ae791820120d954a62f985f705a54e362ab85530aa22dda809cbfb09fa2ffa798cd7109fa) (ReplayFast.packedGroup 6 0x25ae2bf858312d5368e0c685752361367e3d094ec9b3715b4262438f871e166c0d88dcd05fe0e8a4f6ca1b0f42007c2ee8025087a022c08185131ba6543c22a80f6939f47cc00b802501164c44a0849638f4e385c3778afd0cce55242bb83730b96177401286890592381c08d8ddb074634bc02d837507060c5481392b30c0a10f44c789b5144227b44e7896306aa08743a3829903124c526c8c42d267d363e05c81008ecf0dc433387668ee715cc3b94d8985223bea68dc5cb0bba1c3c389856f192f1e9c333941c834b0dcc0d242b186c20ac263dc5d30bba31ce39f873b15030e541914a6782e613e24eac08b084507462ba81d0937715bc26248b9a05a406c0fe8f06916f0ecc1d7866f017a474a45ac31f0745179e0458184873f0ebc1da856f097d0d1e88e84431f190ac614f831905a900ce3b8803323620ce41a082b1068e05e41cf434786720d1c18f82d4856300cc8d883af1d4a0ed41588e01098a36c2158c3af1d4a0ec475c818d068200a400b817702da04f46dd851907f6558a019c3490676000c01988990562000c71b83af1d4e0ed470284c50bcd0ac60018e3702f23a2c15889e291330b640bc82d280670ebc75383b5097a00cc76c483987660ed47708ee30a991f0e8c88e2c8eeb48942d3477387660ebc9ff4771921e1a7421ec3b1075e10f213bc27700711d560c6856b073916f62de87438b96174c31b47298b2213ba392c791152d1c6638c8a2f0caa268a38cc64f0ca226522dec6050b790bde17b90c68dfb1644278469d8c0a286a348c38524a11826aa892048c0b18241d886050d220fdc201912c8d230ec41d7910907fa444a32cc3910645183611c860c8caf14c48be462988d6291a311c0f9023d18261d8912b07ea174c2e5863b0c1118461b1805a8c130ebc304460d88862652304d11107f24512302c3f50c03174c2e5863a8bdb442c1ff8409080a44322f4c3f707fa3cf22f3c499056a27522f2c391232d170e2b3943c8b7b39ac50d45bb8ba6172c31a44b5880e4d5a244c3f71e8111062b193c31b9d10f60458420883316ac2d491b0878315fc526439d8e96164c8d8434f917203c2188c54328a10bde87184d51fe50bc617b82f085fb17142e7867485bf11fc9f393a685930d949ae42778b2a16ba101cf271e3d070e1ae86510aaa1d720e0d3792999023e105808e837f18b46044149829206a47de8fbb07fa3ee20a4d0031ff60ff48004109a3ba169a083c5650b5902c61d1839b06ce1eb2047c059041e42ba02cd101040e433a02bcd750c5a345a01fc03f078100ee2b49556800700ec7408e630006085476040038006398c01d8e812ad618746c7403b80763af400192b7055655ac3018e1b00ae14dc2a282cb1a123b342608dfb25fa125c0478ec10bce016494480b11cc5016631086230c3e3aacab780591da502c66b186b303fe3b243118e46811f00ec75e8003256e0b2c76686031a1237ec24b85370a8a1304272956b0e96185c3188c731d9101de35b8108807700ec03b8ec0807700ec00192b706760d2420b83012a7901de04780771d99023eabb800280ef18ac01d8003256e180c19d83490dde0b5425a84191b3d00ee001956b0c0a4adc30183af00ae1d3c3a682cb0076496c03b8ecd1d92179c0478d910c5d023e00192b705963b3403b956b0076189c76985e70dbe180c155889b116a1bf424484191b56085c7314077800655ac01d861d1d8100ee001956b1c36015c1a6833b0a7e0d0c2e18ec10c2e105c14183bf0c7a0d3c9bf803a80b31b7c95e92690df900ee0588e610071000e01d81c51d5652e476080031d8a17f4306400380763aaca5c8ec105be00ec75594b91d82023c7668059045a3a542f48d8900ae1d0c0df8e47098e01dc3e182dd05fa384476986df0c12000c7648e630d7218bc44c81070e5213242688e2b1d7a104c10b8daa8007182436f85e9074e190435585e50e4a226c44c87750ee605248f09257020e196432b81c10006070c394843d08821d5413b83c0837f00ec75594b91d8207fc731408f80763aaca5c8ec1038a180431494f31c8e080c74040599b4601646e581bf011e3b120dfc74f0e9254d2047ce950886310411b8e6280b300ec75594b91d823a546d180570516012c9478ec503b20aac3008ecd011e0b246fd84990bda016441c88b70b76193c3288c40811f00ec75594b905be3b0202cc5e90bda002c8f085bd246500ee74a803b1d82016476681bf011d0b7e74082151cc506fe02b828b0bfa398c10b821503fe36ac7408e47008a141c68482df1da6366c6fd408f9d8a00ec760808f1d921aac3208e9500b23b342f4860b0752015c73186d5042e08540ff8dab1d02391c2838ed30dbe2a042f2408f9d8a3a5401d8ec10bd2182c02b8e63042e08540ff86b91b563a0472385070c463b4c91083111c2101667318217042a36ac1d28e80807717dc731803b260655ec9c194f31d02084c0fd8dab1c8e107402c403b80ae368c2fb803b1b5a3b24731828b1b96023c6f1874f0e9219c436783db0e9a14fc2a281c5037e18742f0839d1cee20fc76986911c210e7619d8343073906fe7668da30bee00ec6d68ec90e9e1d2433886cf1daa398c3268e9500ae0d341a185370e961514723828304c607ec74092f51bf6131424c8c9718f626ec3b88d1a807717dc74a8da300ae))))) (q (q (q (ReplayFast.packedGroup 6 0xcc9d594bd01ee0e8c0bd8102806700cc2b485cb0496159c22785d90cf21b5c3928966806700cc01d8771116a145ca834033949a16c42c880330ee2092c22785d30bba146c39c89d5095625ba4eac31d119d25be1d88a1b14de0f7489a40338496113c3b885d30b96177428b851b0e1a18d439280330b2a308a41cc0bd08bd1c963928a868eab05e41d147258e4a2a42255c9fd152e1c84537439d80020976a9b953e849717642e984ab049629ec1ce87550f56097236ed1c127c500ce0198838873b12ac36e824b14f6170c33486cb075e0ecc2b3845f2902193402e839d074625bc36487710a3605ec6da80388dbb12ac1258a7b0f5617642e986dd2756535435349cf841207cc1058f148dbb273c2ec85cb002e00940678679121e12ac1258a7b0f561dc42e985cb020a1b7436d49cf8956092c53d87ab0bb2174c1b3935d00b61a9a4b7c24b14f617642e9934f0d4d257600f800523620cec1a6800304a1251e28d8770927741ac0fc90b0914305ec07b81028497092c48741ef86c607ba125c5d30bb212ac04786a7114203a412587f1115f00e430285d30b96005c0ed863b000236d413fc17b00b1092e2e985d90956023c35388a104fe092c1d883af0116108c36689ce914312ac2e985d9011e1a9c1c2824b0ba61764255808f0d4e040408188a10116005c012893b115e033a49dc01f04425184477c31d10ed22be01c860502f64c3a450c01f002e00941c88973286a06b4298946102d20cdc1108e2891370cf48c34837a23a44dc1fd8f529017440487e83f921fd1dce86790bb07f24312317c57f14ad182e817905d03fe407a125c93b04950a5650f87931441097616486a6849712ac1d983af049636cc2ba952708be1b2c86c915304160a2c000424b89561dcc255894712ba25bc00f8017075e50f4230824b0d9a0a541fa825d1b690a56255824b0d9a25741d784610876172c00b8295000207640ed80bd289a23ba14ac3af052a444c10590ba852b12ac35483b10bde38f441b91e11016226c14a820b0c5e182c8624295a296433c11a820903e60a547a492232119092e1d89137128e25741d7911d08c250f44b7824b07ea0fec7a9801f002e0976457808c84974364255895d22b60ebc88e846108761aa42e5801704ba00040ec81db017a092c477831f276d097611a82091c7a07cc7a98837212a202c12e88a092bb12ac2e5801712b926ae0ec800092df12ac2e5801712de257633486cb0d9243644ae915292df0ecc1d7945092bb07646d248af8956023c29881b7013617642e988af0d4d179607485e4915f0e143f88973130e25bc4ae88af26a125ce0749196927724ec255496ba9fa3f424aac33705f60a0249dc773011e16f654b8793152112de4ea803889574f244aa838923da12ac25b897314f624ec4d58df11c0e16f427d89bb12f625ac2d38889152246440e189a892e7255425584b727920e2470385d90b9600a400b80252ad22a243398da30ace033c4b94da38bb24f242c9874b1c552a262ec85d326ea1a824d5d3c91c0e12dc2558955135628e61b3921a935717642e5867329020e243a58029002e0ecc1d795691c8229ec2c989ab2362119438c8ec2935717642e586732902159c38c8f871fc2065c47549738e323e1c7f08197128d259e2ec85cb0ce6159c38c915a92ab243c2e585d307620ebc71884ab27921e8c3c187810b7a174c2e583b1076a18d428e84f902e236d450d44ab896e4f24703874b0b7a17642e583b3075e368c255878f0f461e74339890f1be225548d88ec308ba1c624aaca7b09f615b44aa8927124224cca8b894c92ab15b453d8955036e261a4aaca7b09f606dc286895512ce544c4b947198e322a244d58653147112ae6d193c90e9616f471a84ab0ade39de016941c9c6b12dc9e485bd1c6a390428b8a7a9c8317746e988ee9c6b172c2de85d31be238d42b28a7b1376146431a8c23984600e271acda327921d2c2ec8e2b8ba646c4350833926b9368e9e485bd0bb2174c2e585dd075e0ed429887830d4237ec3f883a30e1e299e0bc84c4896f4f24703874b0b7a17642e583b3075e299ca938da30ce61e0c70b84b708ce541a533d3c90eaa16f471583290a3a0d942ec85d30d424f242cb85bd07620ed49ae92630f02299a715ce2b0ba6172c1d883af1c63022c31b84229c57381c2de8017004a032c1b285d30b960ec41d78637084605dc0ce49bb93762a243cb8a86896f12dc3444e07921e37c47034e1181a6504a703d3c91c220e4c2de85d30b960ec41d7836310ee05ec31b84231c0d38462ec85d30d41381e01c839b02f636d26f8d3c90bb2174c6f849bb8f2e2a4223ec47d13753806001825298470ec41d7911d226e0fe48a941ef8d2207bc43b49bb98463702255c3b3075e0ed425584a91375365e6cb8eb29bfb000c1a6833b04a523be47581b711dd37ee1c4879d23d937c63508dbb81d2468a505d51f0f92282a6dcc29f28d925ee4bd81b7128124ee2ab8551127536d61d883af1b6a50b41fc8db788023ce26dac3b1075e442425a912c9b670ecc1d786c92a4d36c60e780009b530f74236485790ae169a63dc80918f527b60458102811f243c3d0801f0bba0094a768da90746374c34b80f7020605ec30289ec80b3023c02c4dad93c6073c4d446658cca2bf26d4c7a1071237943c385972a1d) (ReplayFast.packedGroup 6 0x16f64878007006629ec2a785550aae154c7128933116e2532235cd9308d516ee2cd845a88d7472c523441f8706107a21ec5811b250f06003824b0ba60f041c2822111de39fa1e0c0070ba6007c30443b58ba6177470782750e710ebe1c291c4811f023c4874295800e0d8c12585d3003e0e148e2926b0f69023e00383630496174c935808f070a088473f408f806629ec04785d30bba001c1b1926b0e7611ac2e5801f002e0ebc1da9205052a0e1c707839b230e12ac0ed8d1b087a14c42dd83c114ce12f22ddd0ab20ca07cc87c443d8ba6172c1d781b129ea46940b5843d098618ec5054295800e007c012829501ee363a25bc92101b624da235c0070496199c3d386d688b71e7443a44438f264f8a20fc31925d910661c2930e876722cc1d8c3b1040e082c0f9907e876324ec0fa944484ff298c27e8a6e84eb092c724859b18f5032e1bf927a814b0e243c34029a702070a003c5d30b960ec4014801f002e17741d780250196029448793ef01161084289851904fe5524047870d0e720764189829504ea001c9d284ab07660f0654889e30dee298a1d9d0f920ca08247b2431386c2226c44c42958066220a13fc0a5075e0ec4487808b0e86108a13ac3870496174c074828720420a1419b860c814b286c05282750b7636d213ac0a50c0a174c2e5801703b218e413f40a5819600cc53d9549011e16f412580a50c021b5212ec38303e352dc93540a5852a193402e82751436181427d803314f6023c0659549014a09741d9845b01f246c42bd81f10aaa4e0418941f189f6092c2e9801f1536253452885570b4e221c8c691cb139206dc142898702e207c21d9c29504ea286c30284fb006629ec04780cb2a920ecc1d7845f0a62153c1a785a7110e22248c6919106262a6c52891cb13920e143f88973115d0d3e2c0862e86271d746e7835d124d0a5613a8a1b006629ec04780cb2a92005c1d983af004a031c22f84610ada193414a891d122e23ac48285811b9e476491a427584ea0a560198a7b011e032caa485bc84eb032c50d83b3075e549c1b285750c0a45f40bb825d87620ebc6da86cf106d032e06585d30b9618ec2ec85cb04ba0a5433a425d84ba032c12583b1075e44bc8aa911522960fe414a8dbf21a1097613a80cb04961934189834f04ba36d430285cb002e076413fc27f00010d3e3d386d0862709d414a871884eb1934065803314f6092c13a86d70f1e1e9c235860509f60d3a13ac0cb0b7509764c78a070ca6284a065c5cb002e26ac13a85d90b96032c33a824b002e009412e83c115fa0c4c067841922aa452c7c386b1145e268c050894088330f0412e85d90b96032c33a831304ea106435b8a868833092c8a6841f0d5a268a1e0c25d04ea032c125879d078210648a6841f134626bc33f8996883f08d486744198782032c125841921a608d435c89a288330f041d883af04ea108c06586ab134608e411a8f75218a4a0c3148faa878309743ce85d90b96032c33a824b22aa2a1c54b867f149909761d783b104ea107c27d80cb006629ec12e878f069f2a4451a89a90782148a1a3c23904664342189c017075e009457e915b019e0d1c2218f8c84bb17642e5867504ba29ea178c6531c7d09d6065874284bb1c644dd915a8197005c01280cb019e243c14a83130879032e1fa824b0bb2172c00b83af004a258c33c825d019609d40ec800105e23d347918ee91e723d2c2f588a285e317642e58679041212dc8684275802e009412e80cb052a4c8c000836b1b5909761b2818d0116005c2e581d9000202942e9801f020609740f687b524c609d41784313883a041214ac24b0bb2172c36c86d50f4e19e2052c419006629ec189834f0c0a0cec29f83430a6e1d243a583b3075e117432680a5131e287c510829514120d742aa875d119646348e589b50cba25cc01c465d86260d3c3028343067614dc1d783b308ba23e4052c0a51cd50c4e29b87490bb2172c339943d062518d63d683a0896f23f448b865511e511ae503898f0caa287a1a7c4fb0a6e1d243a5803314f6092c1d883b3075e106422e864d1d923aac1a78de308d6295c52889970b021e4c2aa835d0cba169a1a7c3b11d561d242ec85cb0a6e0ebc1d9841908ba19cc22f834f01f2369c25b434f875e000c00087490bb2172c29b83b308ba19cc19d85d30bba00941a7935d0d9e398c1058ec08c1b48841cd44b7875e0ecc29b845d06760d0c1d883af07360e8436784b70a7e0d0c8d244198e9217642e5867908323b1400b80250196000c1d780011d2a18346e544438472265220cc5d90e92172c33c8ec50832110c4ca85c38006000411a8e628887000c12583b1075e00047648e951d56398c23584431bc6372c07c82091b5510665288a250caa265a189c5d90e92172c33c87191d8900ce2ec85cb0ee200cc3d587a90b5616a418986730b861c647618ec523610c4e18983630ee200cc2d485ab0f561064326805d23620d0cab891a50ee2251c0bd85d30b960ec41d786351b2e00e220cc95d0b8637fc39291b086270d8c3b880330b5216ac3d487ab0bb2172c4ae80bd0ce21c9420c818f06820c4c1cd4725869a3802189c033072e1eac3d485d90b961dc42d585a912ba02f4338824b07620ebc3928dfd238a49fc20c8993062630543e547258ee2007c01288a080671dc400f8025121e)) (q (ReplayFast.packedGroup 6 0xa0c4938f051df21b240ff8f02924f071c0e281fd042e40543649016917322e4493907703ee3caa4a4c0e9050125062ea85cd1216362c02e91bb12820e644a4895d1349258e7e68fd303fe3f924aec17b038e07140e7860b0b6629dc2d29046929b071c0e289472059182e0e381c50c1525261b089de928f416c0ff901a9283242c0e381c5076617542e68d8a92770a0c4e049378dee297a499c015003a008c0c680c7000900b60e481cb06c63f7c016835092570e1c1b391ba924f08240f98f1892430d8c00a81c9038a008c59d8fde923b073c83049178ace4e4a487c5db0b9a03141b786711fbd24164a48651124523f627784f10e2e04fc9e048f9831a1d241b991ba91e7160c2c7858d1aa523ae524867f150522de19983088c97196c45b878b0a6214f48f183370c9522de199833f23c614d432548b38d2e1e32385c70b25a522be30d85b6914b559c5658ad30c9e2b5a451c66f0f5917b626383ae8bd337e41ec44898bda3c8424485e91e6d1c96001834d0e4a0944450c6cb0c81032600c800f0191227e1c3941a90cb00640078864913b1d142ad88248a57111c295849c913316542d8447587ba11d2441c39101d206b2432c59504aa03940d745e38bc61e22422c3650ad64ca4422917c90bf1ccc39785e0908b55843d788be906f164c3d183890f1109362cb8784848f091c12683508feb164c07a47cb9336073c4eb47c98112020c01547af812201240034787a32e190e19981a28bdf386c99084608bc7187c8f186430bc500fe2f78495007d1dc603883ec8e9f190c31085e08e9b0e043c893b08e8711ec2be84d88b63159c2d84157829a055c1cf47278e7e3bf439c4719809a397c1ec85ff0ed9001e00391988e1b001caa74703800e3aa236fc0072a491b4600390448d3b001c7424679800e48c2093c007024d0586003816084ab001c12a465d800e536a076c00701d908a600382288367001c0d94641800e36ba31cc00727a918be00392008c53001c381413b800e04ea307c0072625183600393c68c13001c7094605800e49922f5c00724b5178e003922a8bc3001c2f0402b800e00aa2ecc06b10c9174e9a780388b9711ec2e1c55b27b1170602383d28b7b48dc18681e88a93232c283d18d239512de8e08dec89574d1c27844998cf60be425f446b88d6126460e864f184d126632a8651197d11ae6618c2b0ca6336a01ec03d2ae10d262f882d885cb187491742d98d9e19ca0f1ce2303f238ea01ec03d1cc501861058060837b170c762406183e6393201ec03d1d82000c6d2403d800e00f4001874f069a1d3419d8061038e18742f0863d189a4a842fa86cd04a6078c7318e95000e14dc2a4845d0e9a1d3c0e385e10bc622747628ecd1da61b7c7648003000206f41d386410c1e1ebc44f87271b9608249418daa83c7018430e803d0c7a0d343668343050e07ac19d926a80c7018c0f18c9b0cfe32820f1c68b0d0635b2031cd4d19121a046a440619cc601840f98e4680c3000c000403d800638dc16c8ebb06923b742358e0500c23a9c2f782e51db20fdc01e8833247e078c72b806321024af426485cb1dc9078e25582d91d760d2476e82e51db211ac70280031c6e018475385ef07ee00f4419923f093236f424a85450a6e12fc41f85bd0a0e38640f18d0e8933000c71b81f70b82395c44e8ee485cb000c71b84991b7a082473a406186923b740018e3700c24bac30e85d280c3001c16c8ebb06923b7425585f520963b94309846b1c0a000c71b874f0e9a14fc2a28ed909de133425b8061141a21142f0929b0c3a395c0fb80631b7a05bc70c82e50fe912de76c82d91d76000c71b84b70ba7395c0f98e748b971d343a586190e7116f629f85450b79018684083e31cae018441f8e188b7b20fc44e84f8893305ec2554349800638dc1058e7485b3000c71b82d91dba07e42de42d988d638140018e37067614dc1a485450c364a8477182d9056a172c75384c50932333a2e5c0071c0a000c71b8ee3056a0d2419d82d90e9e1d3429b85450bea4bac2f08ed90982125c4e945bda55e395a255ce8b000612ac71b44b7800e071c3a7874d07fa0fdc76e8ea70c3a17d42f0446b800638dc2358e8b0957081c73a446b9cea000c71b820902ea36f2234c47f0a1212f21e0c38928e10ed60e7823c873f001c0559522869f001c0598aa6852b001c452800484ff03a4a1a427590ce2142125c5870e8e11ec2a885a7110e4634435877b0eee135c196846883c71354772408f8722217a019c581004b1dd46c9401f8b32179200bc5370a7e16c2003c01f04ea007c003890f06c60e241cd803314f60a5404785d30b96005c1e085d9230e24ac4bd81db0c6e0a4477d808b02f61a7200fc295006629ec1a7803314f6176404781e312f6271425b824b003e009407b827f05223ec213fc6810d06295a0f1c9c5000e0d8c93585bd011e00cc53d824b0ba6172c1c394bd1c1e0ed41cd878f09561eb431b846b110e169c27d827f0c0a0e7c0ba87c903c64572235c90f011e00cc00394bd0f5a22dc3c789c5096e46348f2846b150e28f452b85dd8d064e5225bc03314f627142f581a7036e12dc2ecc90f011e001c2ec85cb0bb917ae06985eb130118061af81988bd7001c1b1890f070e40841cd816f0205177605c93ef274219c400385cb002e4aa408f831f03b5) (q (ReplayFast.packedGroup 6 0x195e32b81b08ceb175c33a495d8aba047424f495986e6396a4a8c31d0e79190e0d781ad0a62190a4a0c2cb25c524de0c8860d21bd24ae95b8460924f046c0cc4347868e3dd2491cde91f59243e013890e8e8713f43a142478006091a385c50d0e151e261478788887b1e5421e464b8f32192a459c393116511a62b28468923315cca8449138be64a12485c58f28e508a619f822884e317dc13841c38f2e070a2dfc58b0b7d23fe2c3906e91eb0ddc9f4478986ba3e8a14dc37f05350fbe2cd83ee8583000c1604229869a08a2392c59710be1e222f1c59706ce0e2422dc79d0bc6116a030c3710cde4df200ac9a5002a009e473869e802b01844d288f506c6005401389c126ba0e14392892691eb01844d28363126e23d4487894080c301844d248e786e224aa0e5c0bd23ed01861b18fdf0c9a017447388ff0d9e071c0e481cb038a0184491835091ff0d8c48583a1070627e42ea85cd038e07140f0860b203e18ec104808b1e35239e1b18fdf0c9a01744a6869f126e243c48988e71b9e232c8c68919239623fa4a6c1c903961d2c1c4835092871d24a6c4941838e0ebc49389210e96532a49dc39306a124de2ed85cd039207141288c391fbd24ce14c94ea91d7146c2d9460b838e182c475907b03f243b2475c1f30416428a34fc5d50b9a071c0e2869f0c6e23ac491c397076523ae3a4802d805a007234fc3670742248c9ba85db0baa0e2434f838311d6071c49989cb14020784854868314a524ce1c483830bb6175434f89f9038e270434081e12151248e9ba85db0baa0e2434f8383137e2a2c4fb81e111d6071c854868b148523ae54188eb0f1e1e5451c8a9291d729dc475892312f923ae3cd89330ad21e3c9cc88ea926715a43c78e7691d71e3c3a48a93149229ac1b3937511d646ec4e0838301b6502c4fc492b8cce3f7a493c3850059248e0c78749125524160b7817b09e5031e7ef8c4d018d23e63c98dea8f97087434188cd10611cee2b2851724e11b7e0f9820b21411a9628785b28a97041c2b2935488bb04fc26c43438ae6552a133c26704ca41b211cc5810ef9069672486cd1b99008e2bb81a4803b007418f85df00460e241c185d50e7608e400e83850666072c0e282d10686071c0e289c103c2403483c906b05c208347f781691e190d0e0118385068627020f1ca8d03c629da11cc23900450d260e381c5205e497c85b4239870627e200ec023070a0e0c2e685df038a007411c87510e1e0d244c589cd13660f5e14681cf20590d2611c8023003a0e144e085cd0bbe1d4438781c703c241dc1a1c28d13490d063c88d928473008c11c838712f908e611c890a85ef1a2c06d940a8473008c19982390bbe1734546803b0f521c4c16cc5170b6508e653b81b70b9a177c54689430aee0ca438982390ed909ee14c80ca846f087492241bd84f64d4a00ec6ef003a00ec0118387066606f43b68577046d06f6377801d0076008c1c3897d14ee242c0de82398bb6173470b93ef0f4e19d200ec023134a0b64a908a8d05b20e241c18385070e25f40c489f906ba1d1436485df0baa1cec3778375038e007401389df1526270414c821d1d1a08e43f481e314ee0bdc0b38a6b02861c849af8ff104c23fd217bc56d06860d0423f84690b220bba16cc38907060e141c382d915062a341ae897d13f206244ef8a9313820a643c8858f01950b661c3838907060e14546897d05ee29dc4fc82d915250bde2ed85d50f561a9c36b42d98712078c1ae83850312277c4e0821d04731d141ba8299105a23948e58a48846f29dc4be81bd836e250a011c0230e920cec1d085db037a0d2406341bd804606f44d241e38f262a4a063c1c7038a01840f18e6880c3071c0e283d700c238ba011c0c706ce008c18f839a8047031c47c8015004600740e481cb06ce0d4400280cf2a9214e402e864d0eda152c2ea85cd0bbe1c4c11b86a507863c4a11bc0c711f20054011801d0392072c1b38351000a033c02e864d04d224cc0c782371246267c4a84237838e07145ea81c500ba0d9c1cd85390c9a1db42e685df0e260074002854b0a82063c2ea80f91e260f0c9538dc3242205bc0a48001039e2562063c927047211741b2836102ea0e644d282d90bb617542e685df02f61c3c06386c909860bdc3e586de818f17342ef870f0c9a175400a81c5004608dc063808b0c761b6c49b8651120a277249bc9e5120b073c4a642f788ba0d8411c8399124e0d944d282d90baa17642ea92c30b9a05ec32680150db616cc17b856d244e1f2e045890a85ef17342ef870f063a05ec0b781750c9a0bdc2318a8314ee14f44828651036e53d44c142f78baa4b0c2e680150bbe071401180c701f2022c8109227098214ec23f873f000208d43e582f71b860524280897488bb08e449382d90c9a173400a81c9003a177c0e5802306a2151c29c818d0a96001449980cf08ba0c7c0ba870f02f6022c1f2922684732694493839b06ca0b645468655038a071c1d985d52586173431d864d002a008c04580c708c228c211bc937047208dc81649379eda08d47bc4927838a071c1ce46c9951a24dc4ef42d980ba46ec4a086c90732176c2e681c7038a0ecc16c8f168d930d844ef83a3063a26942ed85cd038e07240e281cf13f2249c8148efb201a19cc36481e11275249e0e381c9038a0a4c1468a831382) (ReplayFast.packedGroup 6 0x164420a844090b70e9c1d5855f27864f8a220c441134a2a52220c4410b661eac54244418b22277c4d4885b126a1aa43b7874713be16441d383ad0756288c4f18445109a20a42c784410b5f15a43d485ae93c719343278269149d24d60c3893490b726a44f1818710b61e3c3c885af0ad2252a4d4c54f135216ba42dc32d10b5278e33f858b0e8e0ea41d5890f10b211b24d4c7a91352252c2b08a3693bf16449e649a3875a0ea44d143efa3464c641f749dd90e211da284c5910a11275e0e28027079e12fa4e9c3eb07da171400783d4939b0f5423449c9a8660554956847f138f13c431288bc93771d1c1d683ab137527061d383ad1c5a1bdc92749bf89fe29b24dac90f260126ce3448a8e9357162c52049a1a5ca127242dc3a90756162c42d93b092531d1c1d683ab0b0e4d8c6f549038e8e0eb41d5858b136923a6341888c907b0a7c18d883c8d4b24344d089c111d224a444f88bf01a616542f289a10d4a13ec9e685b30f1e1eac4d5835f0e2226cc48149ab8756271a352c9a1125216542f288bf01a6558409f889f11d20eac4d586a50f1e26fc4e3c9c7149e1a2c1bf9368937f23a4494889f2ac204fc4d089ab137e27062c58a4a937f23a41af86a50f561e3c49485950a1e4f3444f871113662684481c747032a061c1d683ab1052240c46589c89377472c2c593629367158c2ae8a6493571d1c0c383ad07522a3c5258a6d0ac6162c4d1c90f10da13624d0c9ab152924e64698853089924b63ea849c91d323a44bf8629128911061d383ab149e29545118a4512d21e443278629088224d2494c97f11d323a43d488ea90b719fc42d4901875a0ea439084de91d3146c06c8a8f139a146c48085b3279a14f42bd8593125223a49ac8131136523a63a28189075a0eac54288e9125a158c41488cb127123a63a2818911ba243c2b188e892532a3c480851b279a15ec29e853b139a1d140c483ad07564fbc4948829104a232c46e8a850a364f342c9853d0b6624b449ccdcf0c9a39544d9492d929e1d3449a49298876158c2ad89c1127251d472a9239026e02f44c84901939a24044d189ab125214c43a28189075a0eac4d0892d0ac60d7c4df49a1a3aa4ebc04d8a330e8a0e9c1d683ab0abe20a442688cb089a4f8c32789a0925b1d140c483ad075624c449f894f126a157c4dd4929939a268c4d587450a3606241d683ab0b5a1c442a7856b1052209448188cb11ba27241ac835f125a24fc4a787f11b2624a24e4c9c91c8629724d5c51b134b1e8c2d949a38a36268c2d94903944e24c41af89c8920324040c483ad0756269451189ab120e240c44e88589203163448049cd8a361e3c2d949a58e8a06241d383ad0756157c414884d088e026c99589a49397022c08249c98e8a0eb41d5855b137f20a446589be938b022c0bf49c19262519c49c49bf950a390c51949bb870226d69b193b093671e3c0c483ad0756298452587ab0f4616345428a95113a23749e549af886e07124d5c329134b26944d4c5630abe24c24d2c74503120eb41d588610f762404483c3a9075611b433e844f120e19fc48d49a38b1a163c3d18a54929b193c6e749418f4616ba49bc3a700761bbc250811b26b224c4aa4893e8a434d8429744a58dde00ea250c4a10a421292490c2450581243e1d583ad1049239e68985031ab9223e1a791df01310d1ea97834690fb04841a7486599a6357c37b8d7a90bf16042c18c10908b054ca1a817d01c203940e248338cd247423e6c3732a59116e1c483670ae6116a3e4c1fd041240723d7c36f03451d3e2ad83170e4b0a649ef470da742285417e8afc802b005449b445b802a116a2f1c0150bc51c0e00a87248d3f00543d74679802a219232ec0150f91055e00a81568c7300543a7462f802a217a314c01510890d3e00a834e873f00541cf4007802a001a306c0150e19178600a87028bb7005472e45d5802a19e2093c015024d058600a816084ab005412a45cd802a1972076c01501d906ce00a81b28677005431c41c7802a223a0e2c0150c5d04ee00a86288223005409d40c7802a1832016c01510f900ae00a85e0804f0054015401d80a6250200ac1c7038a031c1d980150bb617342ea802d003a04447ef80bd004e1b3c338402d86660cec01645d58baa071c0e280c70766005400e8363121e1b3c7ef45d5818e00740e381c5076617542e689210c6d031e00a85d5003a0d8c063869e8d9340b483b81f921d51a7e00a83970059185672a854328e9182e0ce819f0666177e29881b0882b15ac2d64015882a1a7c00a4415802a239c00e42d984123c6a0f1c1fd1e1500562e681c70bbe071400e83631fbe193402e894d002a0e8c18f81e30e1e00fc45c82d90d910d266cc81fd04123e6201fc17b0b65005600e822d038e071400a83491e5a05d47ea81c7038a3cb41a4860b20f640bc2ea85cd0c764b0c1fa841d082a430c87290cb007e1854419923f0f9a05bc7fb499f86fe46824cdc0bb020907262b581ba820f145c083411183920714088801c932f122401c49958ca215548c9426f843a09ba4c7d2bf210640dc0fb8f349317427482b81f71ead261e8c6843c930715549c08e2c93030a643d9450988fe1424279497d81b62c324bdce1b009e130a4bac4c71e8525ce2b9876c8f0b4eeca1b878492df143c94a46d183a61b424b3c07523f1)))) (q (q (ReplayFast.packedGroup 6 0x1e3c9974643824204b41d48743027e25fc2aec79b0c85137603d8a5b12da1e6c3ec91a313e6137453487210ab92146ab280b3014e25fc12a849a8a431e1c2908901151e219c46383a7075a473434484a1023621f424e885110c524063c38867118e14841d383ab14ca24d48e686890942026c43e8851109a111a428c58903120eb41d483ab10d620a442884d8918f15442a98a2690a30e9c1d4885090cf14842c4818900f60e9c1d683a9075629f452d8a2b239a1a24250855910fa046c24e886310d620a426c88519d1e06a40388ddc8a4316240c483ad07561d1429091a71bd2153c41489b51346232c38b813f0286107c45a89ef1db62632290c7510e8a16240c4884b1a52268c0a188510a422782428d42313e5212e03d8a5b0a42276a3c3d3ef121912960d183330f3606b43c38151094a09523cdc0e50f351f66a1a82430f370384013476b872203b40d6472b8ab62702290c745074e0eb41d5855b0dee1482352c3a7075a0eac2a889a08bbf095495d424381ca090a2aec57d075a0ea4a8889b50f720cb469044dd94ca1e4c53444bb952a1e4c547444d8caa1132088c111118d129629e888e89430dcc2bb87190046014425d83d90bf6256224dc3870bbe4122238c551074e0eb48e69565130a046c3c9849d08bb1f642d3444180f629e214ec13f257509de0f082ec828f4aec8e686890d3e468a03dc44100f609dc0a38a73269a24f20a3c9ab04ee01ec0a3829d129e15ac995904906ca026c08d840b1476368448d440b874e0eb41d589a8853b26ac5004277828e11043528277141e26fc13b807b088229cc14e81470aba0e9c1d6892d08150a760a38441023a0a744ec440b881609dc220807b14e6113c33e885914820ea41d584710b1a034c8d18970881709dc220807b14e61e6c538844f0cfa061c0a383ad07520eac44e885908da290213bc07b04ee102c22e85890936050c5018383027e051c2ae818713f20c749929421066a2a64505830c8937051c2ae8187074e0eb41d484d9134621b43a287d51532129424d445d8b12051c2ae8187074e0eb41d4879b106e1c5c26b89b510da1d143ea849d053a04744f3440b828e1a9427f8a1884ef1a9450c814700f613fc13b807b028e0ea41d588bf2ac2034c09f872b14aa22fc069814707520eacab0813f0e5615741d383ad106e1c5c26e886d0faa127408e829d13a109de4c4844f106e19f438b89fd12d101ee0a383a7075a1d1c3b5858704ee061c2ae890310c601ec20584ff13c626d424e849b027e1c8408d811d0dde55844af82b112b5102e2c38747121e21b435289612ac204fc480937913d501ee35281a7007209dc3b581470aba061c481886310960e9c1d683a909fe102c4f1849d00f604fc08d811d02fa0c7c4f04277928a11742b384a10ed6161c4fc81470d4a18a413b896109fe283213bc45d0ace412408d89f909421dac0a386a5074e0eb40c4890310c609dc24e445d89421dac2c389f9028e1a94483893708ba281449884ff0ad618a4506445d89421dac2c381470d4a0e9c1d6893f03122494426885110d6219c22e856b0c5241244b0811b09fe127222ec1470d4a0eb41d4892f123e13fc22e9560924b27e41d383ab088a111c32a809b26562494a5e891e927f12843b589f9074e0eac481884d088a111c326865501364cac4928363254a4c4249bc3a7075628dc4a5932b0c52026c4c284470312240c42649078ed627e40a386a50ad2241c13bc4fb09fe09da483c03b0dde09a43268587028e0e9c1d683a90756126c431886910d6240c42984d90312111409f956112c912863b589ab028e156c2ac858713f20ea41d584a10d52241c49f8931146e18a4164893712ca26dc43180db0d16479423b493f828e156c250954912964fbc48a4907949e552451144a19496051c2ac876b0b0e0ea41d584a110c64794237846d01a619fc45f893f12f228b49f78906894312844d5c9f9137912860a3855b0a9e0e9c547803b0dde128408d904912891dae3a389f9028e11041d389ab127a27942b5862920920d944b8811b141215642ad8a2914e228543b5803b148216cc48386ef09f621643ea84a0941311043148971031215ac824811b13f2051c1d383ad075614bc433849d137b13ec2d949ab8e8e27e40a3844107520eac0c3855d1356243c42c8a4108de11b4069867d0d1626f41c2919f26b926ae22089aa93f311045368a09128a27e42c387470f561ea43c78147030e15744948903121e27ec46588dd151e2a141a08831138623bc4d34a098f4606542b586292092046c54a8a0913ca051c509855b0e8a1a941d383ad075628644bf84ff03122682509c7a9151d28360a383a7075a0ea4824836502364c9424e886310d6240c26b81890e42257a505c7450e2e26d2504c44114d9281e33e871713f9240e1d683ab0e8e161c41441479206298454a87a30aca051a500c8370e2e113c33e8a4b13fb0eb41d483ab0b0a11b443884d6936b0eb41d489b493f31e8c54a4903920627de1948a609207240c4a249e58882161c2c7893d0c5225c2481c9e514c225fc28b83810b66061c3c787a90f562a3c54285631206292a4f2c4412ac24de409f8a6114da27ec706858712021e3c3dc88df1bd5278e3a38587134526a62ac8275888e09d424e49078b1a241a220c511088124d61948a268883) (ReplayFast.packedGroup 6 0x376a09dca950c861102088c3a708e21e3c088868f10ea02942cb94ed28ed04461d38389149604ec3c7844100f61c0c0db85a5022229c44c28dcd140e0342088c3a70882292c2bf874514da04444bf43a78976110209dc4410b4a1e3c03d84410aae061c1d683a9075604ec525857f151e1d143c98861152a1eec23681b70cfa03444bf413b874e171c2e285c90f1e0d9c22685d502761e3c220807b030e29844f0811d036e168c352897f0e8e374c54a43a78b8e17143c7844100f6061c1d3847106ce17545428a610f2a2a542059559027617fc4f0811d0b461a946fb84a31c4d102e2e384710f1e17141b385d514c201ec33685fd0cd617e44d38a330142102c08d811d13c20c7c16d44a382f23a62238c441151e1e5c542444d8cc25562088c07b030e11042ab890f10da1e3c6e68717075a0ea40884327a3f20fcc0dac07103690a762c283ad07520eac6e680d10e2e19f44ee84de824f0d9c3ce876882230a7426f40c18d1e192a03dc07b018229e2078c53b090604d407691968183251406085810e8e049c0788111075a0eac1938a65122a154428184fd143a29c40af808b130a0624487882910b22134527844d27de28da226c3a72476384426e4327824e04441938a60836706cc31b43278bc215dc8ea904909f6140c50c890d01164fbc43e84a1064b0fa421040c1952a0444078812701822a3a0b1c62f0e0609341c986210d4103060b185e0815f02bc060802683a30d3c8e641b38be617c44ac412781e24f8454740f1822203c419485070b4a16842aa8745074e0eb41d5812708e2193c29281b310522134223809b094506ce0d985a10b4a14942aa84710c9a049c21d818903a20c9c54a818903a24bf42d28571009a02b419285df12d90c962aa85a5064a1d6c3778e2d13c204bc8194327933226b44a984fd150226720d9c5a10b4a14942aa81270e8a13ec1d383ad0756178c04d8447109a214c41483270eb61bbc8f58a95074e0624226812f234e37cc2988497133225b40568de9072a06cc730444d889a29822f1c5a10b4a14942aa84710c9e049c251c47906d6128c22684791332184452e45258aaa11c4326812708761d141d383ad0756232c469882910a60624223809b08f20dac25185710a4a178c4b64525874e1d44292457188f24bf42b844a394d227a425189ac8ae30dac23c81890aaa15c42f1895312b6128e1b793f70945178e1ca83230bc115c623c899912da0dbc12c92bb033a088c096825489470e9c1d686f71c5a493425145078bc22a5454085070b0625fa283ca8114c215543a283a7075a0eac4bf8a33031215d4233882920922784431850681e3044407885708bc329b427e8a608ae329b427e89f683a3480c0d0847911e207444a944a5834211e40e8c335066602cc05384d68177074405d85750949141e08d86f709451296a6e8121094911c61d383ad0756111442988d3064e1d72078c3290f26160408884fb14c2140c2388155064650cc0af833306ea0e4428385e100e203c404881a30a6615c494945e18f26160427a85718e2e1dec46e91911c5a23da283d43302aa04bc1b592cf02fe024432e8a1888e316042aa8745074e0eb41d5850708e2119c1b5809b11da0624414884d088e23ea283c4fb0ae211c628387930b0215543a283ad075620a42384571825e4b3c1b5834f02b201fc0bf4507831225fa238c8cb089b38b44f0415f82be50cc09681210f35049e32a885a822311344a281110882178c5368127121905961b79388824f1e4c093855507560eb42c08747031220a444385a682bf055419194330c160cf419980e522fa54541a741278aaa0e9c1d593ef024e559404d80b90166057a093d3ef0aaa0e9c1d581270136012405c815f814e17844b289530caa24e42214127a3aa15c42c0812708e225b2093c5710a62046c3c983ab02ca0e1ca19801f2676034c070812702be27cc51f89b906f61a2c9b4415f8e56057c4e889b10a0e218a321c7951509178e4a289b3089a29b408887470882160408d89450262383c530897f03121a922acc13f1215057e1d383ad0ab61272088c44d128a04440af8a8f152a058e2bb85e282bf11345364111822229b209cc57f0a45044654a84410aaa1d1408881890b06243c44485a70f2e14845424111888225fc48687510e8a0e9c95d816302be468c1a780e10f3604445308a4b0afe559408d805102721a94292c9e10cf61bdc751452187121e848f9451f87520eac2bf846c89bb0ea41d5857f08dd11364a2890d0652113226bcf9d0f3609540d6444d8f0e148422691cd0d12511c053812109ba135c28f874312d9147e34491cd0236026c1d383ad07521274431886910d6214ca88851f12ca48ec4b4451f8d1204848e6809b288e0e9c0a387d90a3e1c844f7923b13e1147e1d38a55247628ea26bc6890242046ca23807b074e0eb41d48a5b12ee12740a387d910c629fc4fa886b0b0e1c8426b44dd80f6231c52d85591455113603d844d0a9e147c2928d29234e212c53e444d80f60e9c1d683a910a2046c0968121089a261453e8a650f361f6424e91a313fe218c54c886b0e425442226c851024204b408d83a7075a0eac3a284dd093a218c434886b10a6190c04d80b910ce2594226895290cf029c3a1c79b04aa4082321c12f024204b403d864312ee276c2ae872b02d6)) (q (ReplayFast.packedGroup 6 0x1e162cb88350f09208e6e3882305f613d24d3cb290f2a2c824c4c9890001261e1bf8ada91ef2b9c1488b248dd31ba447b46a1930e1a824d1c3bf1c12094a4d0c21703fa428a4cec4c70c3a108a1e6c56d079a12fa4ccc6b922b526566aa8ca90d16360a4c6ccad0f2632aa1f3c3e70c6d2626792906d03f2433a4c3c2251d4124b60ed86cb04a5247e009891e8ec708841b1892c8cbf1d8c32f9340914719a445142c1858209424c2c5f129350f9e1f3861909e925fe29892b492f735e40ed4979868a04643024977884e10842fa92468c7f172431f4971863e52824b6c6252975019e033806b274d25a62aa8557175125969579347061d24e62558914925b474449c82528bfb528c12b4213925a54ac10985fc841b00041068f2f03ee41f2106c20d1e6525861108363275247421e5c3cb12a5151e2e29228849b151c12645eda63217b24afd28112be452c359915492bf1abc35c914c92b706449094953a672047a431ceeb03fe3b9a2fec1fb1e2117ae1c2836324fe1a442fe91c311b24b1c2f545fd870a0884a30927f0036218a2a2c2570bfa0942126c54529a60d42056c027015a0262015c0c10c5e00ac349824c8eb34ff43ac494f8812100c79c470b8ade1c2a4a5c47f09de01d4955494596e6140c5c7446f8afe10b4237493f9c5a2ea249ec551171d1da63b48c0e89e713cc27781590fed24ee0aa8599138e4a4a49cc04b24dd24de1e48424926b011c5e24931808e01440bf492f8e96088449d492d9e5e41f40fe90ae92530efc2fa8218924b17142e485c7055248f21b7c36f22f9191e32380970871247e15485d10f69246e04d923a922b14cc96c490f96262c9c37b8aee921b527c47dd2b7084912d6a1684b51b6e4422459d2b725c612f2336d2af2632471205fc1590cd902b605680be904f15442a98d268e5f144c8c144f9958206dc557433b8e5e06dc19d8aae89174eeca1b83c0867713e419d878f27550cee1b781a109f20884062818d1c1e167c19d9531070a4eac43b87f111660c543d6874b06a20a5c56081890b062c9c2458b12891f4ba4626448b960e2bbc3a286f71c5a260c9b588d5091e2c342168826888b10b42458444916723bc3f883850c6a08840c68689239a4e744a1812110fd1da65fd86f717990cee2208b2709f20dbc707833b165213e43f8836f0342383c5898ac10ed2232c7168aee8ed323bc1b787f1070a18d4110918d1fa219f473f85c503b6499c128472f9c1e2b0219dc2210b2e0e4c34b88b30e5e1ccc19d466d829e009a27cc4f90b4a1e3c1b783290c6a4c9447d89070aee1a2415e876915fa53dca1d83a30cda07ac0bc81750c6e547a483cb270f2e2c82481cc0f0f2e3022480c901181a1e5c60949018f261e5460548fb88821844478cb290f262c9a3d7cc110f26303a27cc36f065218d427c8ae30f5e4e745948e0f15820314583889b16191ebe571832916262c9c57788f112022ca471688d51196206c1ac8e0f1582160c0628983160e2c8427d82910f5e223418a831d0cfa2bdc47d83c092032bbc5938e2d1196261c59048f186522c4c571861116522bbc5938b0d0a931524716489b86fa036c22647af913618d4707885d246a00e43d780ad11e1226e0a7812103011ebe31a95650f5e048429a88f1044655ca27cd1a7057a04bc18f92cf06d614cc29880ad004e05640be806b09f2226c98648f18a2623c247dc7170ba923de302835091e3009c32e919c91db15fc4c148c991922cac3cb8b2491931e4c3ca8b2285b30b6480f48c783c20a4434094ef087922ee07a90a88eab1d542d94675821e4c744ac85c90ce921fe32091c3263921ee6b587951ae121d633f93688dcf0f0c28a84208c2b3ab472a86151eaa26ba05fc0bf004d121e341928a822b1b9c08a848690d3236c1414863a3860aa242dcd6d201633da428c39104420dbc31a86570ed603b412a938f232d195e0a581210cad212ea3b8e0a8fb31724464478780ce059a3b2c22106c6474412885fd1a124adc2614743a66a5232395c51b27991c9e8e58d4a8cd719ac668433b8676499c8dc4707878a1182352d28d10fd02be05791d68d0f4704716466b8dee3572325c7a11f9115c62c18570801b003403d4643969a07845b345d78ba2175c3508e488c6b04b405f95648c270464013460b973a472c5c2407b80f621ea006c07b001916e61c28363044216e443b45f38d0e1ddc309846c8bc703b47b545e18afe2e122eac299272116ee1ae899485470a8c39345a38f2635c22d0c57f1a9915c62bf8bea8a4b0d9428fc3850c69141e3cb8d6a89bf1e4c6b744dd872a1d240c783670b761e746e982791176373225dd41503d201cc81044a38caa4f8c238d3450e111136345936e888315dc64b440b8ace37521d6c7a11a5d0eae0ea934312f50ea63d582c8864f0f3ca3e429d878a50e209dc625064d04462cb847f0ade1d243b291e30e0e0ccc19c870328921e2a03dc07b088206dc2ab8187075a0eac4bf890d1c1e29b4525857d02222a546dd92bb2346270c09f80d3053a1e843ce8a85151e1a0c3a293170a3d0446088807b0882155c0c38929137627ec13f89c28223110403d83ad075604ec33e8111152a510c42c851f149504461c4811106ce1e3c1d0413b82220ea409d85bb088201ec0db897e8753044403d8441036e52d44bf43a7867e) (q (ReplayFast.packedGroup 6 0x46ba342c0e3287d0e3619a88b6854b0a9409293b2837b08f41c687a706ce0e8caa48ddb26ba37ec935831506ea334c5cf8685194a1d1c10e8cfd1abe06f4698468586aa33fc6b08d350532073c3ef438d847a15dc1b98689239a046c04d87a7074650749ae926b062a19346698ca506aa33f414c897b102e1ffca1240d7873e035a15cc38d04861fec0d6423f86fe1a1211ecd7518b608fc9ba878f06ce498c18a926b0fe20a4c5468cd319fa0d540e782991aa2524446e91db10260ae415b86ef02361a245cf8a61032e15bc9ed823c951b37ec6be4973a51e4a6407d423f98b6329411f831f07461e3c1b3839b070e4bec7138d7d19fa301447a919b273508fe62d823f19491b0e70780f515061cf487a423f9bf60d9c669823f29be03d45418a6e847f1e3c361831d1bf60d9c07a8a8314de008c9a1940112e608fa361c3671c4e49ac1cd83a3070e1e3c62d8ca5043a35f43408cd306aa1b0a545c08b0a320612544c2fd240d1fee0ae839f02011b0e3a38c0519fa06247e88381280d08fe147821d289e39c4736823f0ff61b0ca488d508d87237447089db116232f43618cc68ff732cc5b48ce719da0d5405086530ff508fe66b8cff174234d41aa82990ac20284329823e950f276c46e47fb8b161fea542c35b0ca602842ee91e727d929be1498a6e950729ec9608ca694ff329c0f08cfe94fb13748d148818a323912115c22b0c8a220253dc681298522a6454940108c929e628c83c32871035e2308463079e10dc01340d581ae0354645497b839e0ada011c3730aee4fc4011493b81163a4a47fc93b2865224e4bd86d48fbf4d4c08e87de8e031a2c47f462f838a05fa088d53b033103061c68dc8805703043cc811100561c0c3178701112529ae06087490ade39942ed42a3831e468c1ca8dcd01a2394c15149b58442248a2bdc809286a15ec4da455d8a1a05fa05cc22114d502b605c879b0aba05440564a77825a067a304c0b90c120412539c22123720944a5380fa94e302a406380bf00fe060a537c1cf20550f9e1f3863c94db50ec90f4a6b84fe0e445174a6980fe009a533c09b06d529962cd83952955048e0918133004d298e2bb91a727c22bf47af8e168223143423f811094c3334c08e8d5e8c3f0414aa1809101ed0e3e9a7844f106e1e8c30f930b071e1cfa4cfc58f133d297e98293e294bb0d7c2c389b894b710b443a4a578b0a4f5a52ac68112d52946340842d14a1267e34580db133d0b8e171890a84cb0a64a74826528d1294e2c2842d1b51294606d93688fc316343f0436d8f3a0db2527c7ab2979291652283ea949b403c42386da94970dc43b6947f291929268899145080a3d22523d211117a546a522c7710c424abc1424a438852186c21041ef83de49fa4c0c359130129069c289f6947f19440e1928d076928f6113802694772acc3ca8aac93e727cc5d54a37946e2e8a1b6c38906da029251cc78f269528de3cb8ba893ff089c4ff45a397521e4c5d544df8b46137c6b9470d8b360e5475a91a285eb0c6492c40a58a420d941c4818d0e961e7457e8689239a4dd4713870d25961914052835105ea503a104c20920ad01160228104946b173c73f4a339b9a212e42580d08547187c1514a0f844e283a085cd01087a2b6a006c10b00190ed614983b4865b1d1c216867f237e4ec423684d3065a2092518c721049528be0749463110528b66f58b4323962e22515c8830bca14fc0748391031e1a448fe85b900e61a543da4a299bd62f62513d1cb19e116862be85a0944b2ef43458bf09447073c1498651205128863ca8d36943f073c11d41118ade512c0884a1d86ce1e749ae4a1b8526073c81449f593ea304250cd37513b92786633879518c127764ee89e09427319c3c98c64941f0e2c92e4a0d81c6039c0134a0b87724ef2504ccdd27c630a2503c13917e128160e78bb282530d9423c8129069d280e3c7940c9403165c32549ff8202040c02080ce8b771a0c14785ba93fb0edc21247bf86ee15fc21686830f7d27ee148919293f320bc40093ec93ef0ddc0f0826a8fc30a3c10e837d085a1a0c3f0482f8aa6217441793fa93eb1e5460449f38f2a2e8a4f8c9dd175527be3d694bc93d707840e7901e8ecf140c4c146678f4e0d9c3b3866704ae522c1294471a7c61954050847093d3169c443918d239630424f3c5810eea1dda4f2d3a116f9278e32a8d8493c3360c3cb8d8693bb1e543c98d8093b70dfc3a394fa93b3486403d49d18f4220d24e3ccab27c6306a133cb2b27c62b62131c57f0b022fd2130c26104ce3eac1318fa49387433c4e0d08d03f644024dfc62d18fd26f6aa180fa9377193c3298bb484c3434c84782611f7d26e63c894fe815b1814056491f801e247a226c37f089916ee3cb85ba86930d246ca4823904647fa015c799005509be147826e858321dc110838521be0d8c16048fd86f623f23e5c28f0f95092e27e824a936f37f472549b581a6267a1dec33b15950eee3a389b4801b0ef41dd800c844b088c1128438936b08740de49b396fe543469449b18b023562361c6830ca61b0a0dec35b030e0a640de49af8eea472a361c28f0d851efe10e828f0f7d26b6631864f18d107765858add0d022c42011c1dd009e012c011492d844224b473f49ab95ce2b1406d8b10935325f4560498786f6261a4bec97d15c5) (ReplayFast.packedGroup 6 0x31b247ac7970a451efe0568bbd036e2d4c5718de90d851b862aa80288d87461c19e831f06c24c22347c78f116916f6a3d88908af7144c2f344dda4d64e9419a85bc8793215446a40ad815a513463640ada89a322c05683950b36468c95d933b01c2052c12a8085079215ec532879d167613721e5c053079513768d180d31d7e336466584dd198632dc3df8c2a890f0a3c243457b99162c2c05644dd8b7630a21e4cc8b015a4aec8d180e104aa021475f88851502166c3a5944d031e167c585861109ba14843d08de51b9a374c1d186930d1e191c73286e102e605ac0eb85db0af2130c1e4904b23ea30a2137c5d1292905963cb8cdc815b513466f8e0f19160e1c4d9944d190609bc0b280ad06c649ac1cd8b5f062a155c64441658d86336461491cb11c2201c345837f043a22b4147857b02c91b0e1bf8cc9183e22b465d426fa89a26cc6418c8b070e167c13794bd06c602f41cd87ad1146096c361955a84df513464589b311ea472c470880719b230a41c3859f04de034c810814b02a20e7c058816f01f523d66648c1f0f2a1a0421e828f043a23842bd880711ea32c264cc2911dbd26cea2689b3296a31ea4d9cc8b289a326449583871c1e52d41b189b324d60e6c66f831519133344665868b0b020dfc644877b11c21eec46f881f198232d42168277135e133c23644cb91ba238426594429933513464c8cdf296a332c8e588dd232228265048cc08dbb1b748e54c99a89a337ca268c29289a322c9f78b5f1996472c46e818706fe1d1c1c3821d06b61ecc14b8c99063a372264cd1cb11c2201c34589f71969325e03f80e50205132e3dd84ca991751345774c898e4232d2375c6eb0551320e66f879519b131ee66f879319b931a61ae8c2898c7046c8fd4c3987664a64787413b827646b47244c27a346166c1ca8e5304f245fc7244c23872a461a60ecba317122d042dd8ba89077166c1ca92d11076392260ac2910c5a1b1241dd2e910752fae1358b3e915b0a3c4564bd78a02169a42ac85d10aa46242d34bb589fa2e3a5bfd1cb16fd190e3908b6a84d7190c1354b878e422bda5bfc43d170d18d621694430997132c236416593ee32ba056c1651c4a18d40908535015922b62c086810ca622b25a1c0bd0cd254cc0e54b3b818e0412588c5810afe2e2a383c0e50f360e7c3834b0ba576468c0708255010a052c1ca859b26762b761cf81048c1728b430548ab915635623b6c0bd06d219a43b64adb8c161b745bc4acb98a2140c61b493d8aae24f2151d477054521ce3908deb10e6181a495c0bd0cd224ac0e54aa78e960e1c0c782f305fe0e641a882791c912a5e9f786d30cee40a2156c5630e8a0d540508a9727c6232c46a80370f7a0ab254dc6970db1275e2b689d69533055c152839e90c7218c0fe82171ee12a5e32a80a128d64f8a369c36529f114b60eb8d790a590c0e3d086972a8e0e4c1d1805b066e4ee418182828c2702140ba86128a5b500499686d2847714b411d4a95a51e22a2549c21d133d0afe71686f7023a0afa548c357043a20c40e7865126ed2a3e96585c523912a361028f98855f0d643a282ae94ff1ffc469883094f7050ca37935e94d70534a5f4a6181b6121a3f7c7ef1e0e416c102901a94a33d147ac83f91e7d292e3d88f4692f7108c6fc91b4929f0cd408c48b78026003c0b348178b8a075a3f7c7ef03f2084478c47efa14207dc7ad47b1929e2922043cf4926ce0ff47a0401180223782040c0870102009a3bfc061067e0dc41cd4309a82a396407e41bd8b7a0c220a2c1bd05c605123bbc07f064b144c192476d823e095c0e9833f044609540d881ad0a7603940918978828b05140de866f017a047c12d92a90d870e940824145837a2a341b8926b028a52f49d5876f01ea33f46ba8ca5180a354453d829103c2036c83a94151f61199e14c877f04e749dc9c84145951a1e3c0a287f1230e0dd41c386c2828b06f41b8926b151a1dbc0a280b50cce09cc110838504a6076c1d3c5c511b239fa139c667037a02d4054878f06e249ac139838704aa40840d880f9282a14c43b692e3074d1bfe1c08a508d8735d46988ca5180a29446a84667837a1e3c1b8926b0ede1934127805d0cce17ac0698cfd1a6235441bd8a5b1ae9199e05a80a904e6095481080f9282a0e9e6ba876f1c1e1cf437f80f514f61b0c3e48f6284e70e9c6ba41b98ade292a0a2c1bd06e249ac546876f21be09cc3c781bd06e249ac9d08a8d0ede199c0d3838701620c540dc87ef0f6235d47078d470ede1cf437f81a701ea29ec36187771f2623843dd829114f6351c6418b4f191631d46358c99013a4e5414c9279028a0372333cd75037a0dc493583a799fa34c46528c051aa20dec52842e38f4e0e8c1d3866684e708841c289611286004c48f82a923860eba11ec3810e8e087434580db0f660b8c13941bd837a08f43ccc7a711691c06a3d817c87bf466c4fb423f86aa087438041bd98b6334c0de856f27c208f41aa94b50f4e0d9c1d195491bb64d746fd941d24d62cc49f9831506ea19345cf87990e8e08fc14c8ca51a62087405081cf07bd08fe3d3856f283a1934a5a835517ae31d410e81cf051a08ec3fc8803047e33b23ccc35519fe301c6538a7f053208740e7828d1c421f42015c18f0f3200ac2cd8dcd01a2468c349864714d51feeaa180cf038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78480c470181fa2d4a2e5c4fd0b9517862be85e08a9f073c59c432185561fc4056832106c20c7c8c3926b067a1c02190c3210a9e469c49e40fd8b7a220c074815102960e7c07e479981d216f40814133826e2a2a044c13301120612391c4391d6d00a656c8b2500522caa378c099133d10c62c08775085f52445f84321a89a0c821efcdeb16c90c8615587f10f7e0d8457a832128b249ac5d98c1117b228941ef432195ea302457a842f06422ecc18f82ab0fe2099c218857d0dc110bea26842e88932bdc5868a31165110be57a842f0f32303a217caf5085e2ac4607442f95ea0c7c19082ab0fe2099c2178431899213ec2809013101e2242217c2ab0fe2099c2be87bf15ea30440128c0886432bd4560400d959a2b2456c949115a5002e0a1847b0e8a160c0c4864f0b4e20bc97b888711122354218842f0fce21ac4278e4324864d7c30384d92302112419086f100161c8c02f800c95eb4a7c57a4b0581323324073839f27a6009a57ac6c306c206dc0d382ab063e1fc43df8267230e49ac19e8af50e022c145b247018556099c26481370e0222dca364b05836e2e4c17b8b8295eb0aac13381b715672eac4398b6a95630c7c7134873828621ca556c37b14b52aa68c88aa915f220c457a4aa996da070c6804aa5910e22248c69191154a4f8c5e98be11bd62fa2552cbdb182637ac60049ad935a310a168c12305a12a7e5da8b9894e3315427e8c5094cf129c1774a61898e1ed430e84268e67131c39987b4941f0a7c9e881230326283a51ec5130b6e108a2dec88302a2052c13f80e9072202142de4a3b82e24aea510c50115fd268687d8f6703fa42b2102d0771e56081487542318462373a04cc22701c610dc0558098933f0204081810501ce0e7a2b8c57d0ae11cce31384f48d37495408143c18d361ccc1e049279cca19ca188c311098916862c085a08fc3483c2db470b8722518c0d6420984124392347cf5d1342539c876462180e61ed2104c2091ead16f651e946084531f3c11482848503437414086af0d66458a140d16b0d724592114c281238623643108228883f01d409d43bdaa3200c420f42cf97f2070c5d84267936602b41b0826304ce0b3c3088799230e2c5c26f833f1bd24dfc5ff81b7173a2de444d8b84859f51643cc86c325f6137c5ff81b7167e2e6c5ce8b6706ba08f45c2426784c626cc0568bff036e2c5c1338de91731099e133859f2aa9099e5ff81b7063e0af47138b3f172e27cc5ce821d051e267c5c24263936602b41de831f0d1e51641318267116a1e3c60681b70fc1099ea2c82cf11e20d8418f9459036e0cec167826711362aac167812f06d6026c1b0831f28b206dc19d826711361d1c1be8189161e16f4566426786fa06245598ad9025e0dac10e809b04cd0b3e0db82bd155d098e21d9459063e4b3c1b089b3015a1dfc3cc87af07360cf419f83750e16098c23f850d026e22442bd82d10302021416780bf14e214d404c8bf101a623262268c1084c751643cc87af1192098c6088c0f17f622745f848c9863e303459a470b8f5e0c7c6068b3518222ecc3a38187063e154c1b0821d01420d6c60793e30e1623523bfc0ad15811a3e34781b70efe4a7c18f8c0d13e61f865d5889b17111dfe34781b706fa062418f836106761f8449382bd025e0dac464809b0efe2c945918ad30e8e16f2493ca3b155a2a7c4568ab28fc32abc18f8e27120e0cec1be818906c204bc1b5809b0efe2c8c56987450b7b08742de477f86761dfc3528ad48eff0cec56b87e1161d1a3e18f83610b3e1a3c1d1955307351c2e3de89270b791a3e18f855306c2389c4fa926b07360dd41318bef01ea304411c88e310ba169c27d91ff181232645ec45bd8b7a4f8a133cb2b04ce1d142dec35d0caa32ea233c37f11590ef64d9870b036e0ef42338b7d063e303458344678d1e55242339459036e0c7c1b0877f230e2fd419e833f26fe16f44a29103175632fc5c4477faa92119ca2c836106762acc54f8ab106ba2aac11e926b15490ef60db83bd0f1e505c1c48a2108ce27ca1dec1b7253e1dfc5be831f057a30341de477f863e167c9bd8a6708ce06dc18f8a610efe2d02530c467036e2eac5bf88e1100e2e8c233837d051e29845c44a6788ce06dc19d8aad15662a7c147821d133e2aaa1decb0516122aa41de8a670d4928865108d3c9993040c080807f073d329e6b185031a313036967812f06d6029c059834f017e01fc0be47939a0a1e4c681470b936602b45608be5063e0d84233870b0f3251641cd8bf5067a0cfc01c937f0b7a1ebc6538cc88b7b143409b85bc87bf0dfc1ef82388e170c7c2cf929f26f64a7c233870b165a27d460680391993098c6088bfb17e2140c4d74c0d863e2fd2363c6c7038529a60428a6897eb144c6644bef97de1a2c3418c0c97df2fbc5fa4cc98af6022c4e581030d3f1a7c0c14cbf8b0226ba352c21d051e1a940e14bef8d022fba65dc8cb11a600dc3ff82971dae090244ec1870aa610b48e589af11ba464444e848d108532de69385031a0d08f60c491cb11ba238447188070fda08f2658cd670a06347a657c0db161d2d0e05e89cb1685329e2aa8557166d326e35386170db5322e080938702092cb62ab8551165932260428026985723748e54a558ca20d7452a48e9852223a24fcc35b0ca602844fc49b38f7e) (ReplayFast.packedGroup 6 0x52c1a791a327a61e6a1a1c02902be0cb454081471b76117458b432da576052c1ca859b267602ba0afc32d02be2c4a196c15f065a0d0c056849d0052057c22487cd28662c5c1a1843306590d0e224815f0cb22c5c1a1845d89fa117459388ed161911761908ac715d62ba409c8af0868700a40af8659162e11ec27e8449065a16042a8832108ba0d0a24ecb0d15c61524593446783ba1a2c33f8ae0889300a4196815f0de60f5c219c4fd0b02154458689af15c50f5ea6e83d70296178c12a43d787221dac0d881210cae0dce29d894e86870e440c787490d1215dca2391cd0b9a0dcc08d81211cde127c11386ef06a2385c4ac88a10ce90cb6594815f805202ec196815f0686324c2248d2718a2359436e8d428687359c0afc029065a02b40af8467068610cc39384330052119c1a183210cf615440af85a109fa26bc19680ad0642312c6ab86f706ca53e41eb443388ce00a40af8f311ab20cb421980ac86870cb40af8c9d065a02b464684fd0685119e01484498d12511c8e6812110cd10ce4768d86868723b4655432d8bca220c07485310a7a05440a5834f111e29dc013424b864230a20f8c60b145a2d3207ec31d03e100a601480fd08663afc1258acf065a02b41a1818716022bcc56f821d06ee29f41568b14865b03f41258acf086600a406683431602028453e92e10cee22947c3424b88664aec09f91a301a62a0407e8029271a092c0568343023a2c5c2be84fd08f6170c53e8b09065a2c3a125c433150203f4014938d06862c5c53e92e1049510ce07e8b1301fa0d0c37c83210892267c219444981fa11221efc32116bd0d0e55780fd805203f46dd8a8106860f7c0568d27030e3afc53e8d6508ce29c46498cf508e708741bb82ac88cf350c09c8c5087bf0d0c07e8a8100522ddc59e8b8314fa2e4454f8138868703f46dd80ad150200a49c6834307be34ac53e8d6f0f8e311c53888ec87bf36ec056811d2576468c09f80d30afa13f423d85c307be0cb453e8d5687bf02b408e84fd08f6170c53e8d3a868703f45408029271a17841a18b79167e29f45cd8a9f0a450d0e2f092bb027e468c0698b7d17120cb627e842d0b4e221c8f2886b08e6473c30340fd81fa0cb47078d5c865b0d0c07e8029271a359c69387991a860cb42be842d1926472c34584ca865b061c3cc80ad065a3114643837f043a27e41568d41296a3512196c57d135e169c60b88871112148c8c691e5192a0cb4a5a8c90868703f4014938d16ee2e4c1ef834317190f7ea19865901a62d2c2268b8286872e0c5da8581135e169c5a5888704fe46341ef40fd80524e3407e8e0f0b420d0c24e84db09ba1f4c3cc84671ade1f1c60c889d188d119e70794b514e232742338d6a8fa7383c695471da6da232a26ece0f0f3213742d388890fba4d4c62389af1831137664089af1a45136e70785a118ae34b49a987dd11123cc42d3449d8642383c66843439c1e16841a1879909b610fe3a3811d08f613f40c385a7110e222441487dd0faa4d4424e843f190a26bc69244db868613f470785a109b622242d344db8fba34f49a98c6686871e64056427b950e472a07ec79901fa054c18e8243070e137207ec029271a1e64707827b16ce2e745bc8b3f169a2e141bd80fc84f72c4427e8bab0eea28b2135c643175503f634591cb089a23840698807286609aa014c93d01fa2c4c07e827b00522a0458b857d2576052c09f8ebf2346166c0c3832109fa11ec38e83430c961e84056945d1b9a047409e87170b86380c26d8ad715f22b94436829906ee3a3238eca81162e29f4125c47b09fa15f41258321270224fa014c0fd00522c4c37cc4fd0de7383c58b402981fa2c4c014827b01fa0c84aa484339c1e2c5c23d8aef049704742e18b26805303f40148b12813f19fc4f34029887603f413d87d31c1e2c5c190857d0b4e22248c8893f08f61f544ae86f90de6260c56b87dd26a2027c4888b23023a127444391e5231a00a4a218deb101e50d40698b0f049619fc23a843324821c744ec493f95e22bb44188ac6901f221c8c68889155200323e9c36724d603f4224ce0f08922c5a1a1c3952576166c3a5818f0ae652241a18e9d0fa51c062cf80b084f72abc07ecb0b0e02203c0c380fd015a383c13d8a8b127e359c6ae8cf51bd62a1c628493f8efa1c9c27e893e8e4f35bc71688cb231a1c9a49fc11d08f6170c6ab8a311a051df67988d71023a11ec2e18d8688bf0c74058427b9c1e1684407818701fa02b42b99549133e09ec6b3845f1b26009446e8a7113b633d222fcc4f1a8233cc11f8d5a84f716841ab818708be13f47988a711ad609ec67c445f8b4224fc1bf845f00c61dd43be445f88f626bc1db8d931bd633ba1dbc11d11ba1f743ea944326a21274215809b076e117a49fc5a11b06356434185a7110e200c63389f71a09203e58580fd1926203c70780fd015a2a2c6568c9d09fa047423d893f0b86323a49fc11d08f628c42e18c78901f03f4707899f192632b464e8c7714623232380c3870e02203c2cd91a325764cec070814b04aa0e7c9e9480f81fa02b4707880f151624fc5c74a8b81fa0e1c18e926b066a372249fcbab0c1623748c8893e901f383c07e83210ae655241b38a9f16824fcc407899f86ce49aa407c0f50bc202b425d880f0eea182a407cb8b174e2dbc34187bf839e)) (q (ReplayFast.packedGroup 6 0xa419483870b3e117c006802b15ed00360a3855705ba00a42b6802b06420e1c13d83c30a322bbc1ab80f11d3a0554156832d001a2644232809b1d96066429d8c62865b3e741c38e9d0ada063c3a4836707420d443b084651eaa3b2c049853b13ad05561c380290a320f0c2b6859f1ca212f429d8155036103c6190802b028e0b74577802904f614641e183870b3e03c41568343065a1eb21a1c4c905ba1cf43808e3916521c8483481cf15a90cb60158387030e063c190874906ce2ca43a3837b1bd623741a8821b15de0a641ab87b2855b192408791fa81e314641e1856d1ca203c425e427b8aae15f451085a7110e46346f58b28801b0b743ed87e5231a235c6f5800d164a20c4595415582d602c20a3c02b155d027e2808721013d018e24183e4805700a425280631d7e0ab4585802b04f600a4252815500c6051c1568dbb16163afc0158b99015a32741bb81871a5631542258d6e855b018c01481471b76055462a8c9d1a9635ac2dd8a7d1add09ee6748b6b186633c42388d02828f00a40318ebf028e090e0aa91a301c24aec12a8085072a166c99d81c50f4237941d18dcd0d2605cc90b84c303e301340824147805212940318dbb028e3afc53282ad03e229f41218b6b186633a4680827b01421a92156c0631b7600a425291a3028e29942be80ad01a607c453e8243183a0ab46328c411896318461b8683298a14041e442ad830e0ddc10e827b055a47c42dd8d2484f747a468e886f0a0227e20f8c02900c636ec53e824303e232aa121d2bb2346038412a808502aa107c6dd8ebf0a3220ec49b422f8a0234620f8c57d183632a463f85010dc1051e585806380520554252806304f6051c0f8822f015a090c6728cfb185e2d9c64e818706fe112a117c27f19f107c60a3827b005207c4117832d0686090c61993e30caa028446588d3231a214c513870918e10d0e0148063028e090c674422f84f607c40318029094a08bc1d684a5048628b20f8c14704f6018c13f81f119d230cc9f186550142234c429870919e107c613f8147005212945b5414784f6018c0148155094a051c1a180ad094611cc0f88c9c88e7061c62b8d2d08e63282251cb3f15b62d321a1c14704f6018c014815501d216f407d809b18aa34ac2518d4a828f09ec2aa87510e8a018c01484a50afa1e64056829906b213741bd8deb11ba23848c887bb0686061c3d9850b138e4f8c0a38c4a8a17321410e8c4089bb09ec3cc80ad00c632b41178d3d18ce0ddc24fc21d08bb061c156444b843a0ab21d6c8dd23220d0e5be93e3168109ee13d806300520d0c3cc824319d230cc6818c7706fe22b4a5a8d00868709ec014832d9a0a090ea1a824302a60c7407082a51912211213dc063005205541a1827b06f61e64695802902aa35bc62a8c9d296a22b46b54155a866039407081c502aa14344e2832c8687018c13d83430f32155c6f588e10f7623742be83ad1882312c0a38c1a875b02b42ab8187109e276c6468cab190a10b4a5a80a10896194c654434384f600a42528799175200a425280ad05ba132439e83210ade0d9ca5a80f509764fcc24f834284f71e646c380ad05ba00a4190856f06ce52d407a8cad09764fcc224422f805212945d541478d1626bc05dc57d0c69018e01483210176051c05683ad08ba018c64e8d7119f207c65cc8d4b18aa061c13d406380520c841d6845d0e7a018c0a380ad017607c4117837f09ba2dac5138c33030e0c840148147015a0d642aa87450ada23748c88e8d0eba0a5c3268f9d192e035a26ec3590aaa1c846f588dd23221d743ad864d0dde220476789db1896132c61b422f805202ec1908147015a0eb4031845d03e2168468283590aaa1d1414c83771756319c0c3821d1d1a20b444488d70eba1d6c32686ef11022f5c68f41f18e7a0d6465681f118ee061c1ac85550e8a0a641bd87211bd6306c46e91910f661d7411790d689b70c5ca3444cb8a0232fa0f8c57d099215540f888dd11c6464442e875d0eb61934377888117ae2d121d6c56d101250d412181530a7a038454c82a5152a009c0e2808529ad018e0148063075a35bc22ec59902aa143423f84f125260cb44b6850a875b00a4190814700c632ac05680bb1b0e2ea4681818706fe1d1c14c8deb11ba3a346324063875a52d41908029028e02b405d845d09960dfc707806304722374470880717d6061c67c89db18a9132e0a380f51c1e0d9c0318cfb18ae246425d81d70f7d11761908029028e03d405680bb09921cf422e8367123212ec0eb849f1a021a045378c32893f37ac46e84cb030e276c24f8c6089972e8c24fc7210d020784853445d864200a40a380f5015a0d9c48c84bb03ae3414224cc6711561efa1d6d4b5075910ce19a8f9c875b0c840148147075a383c64e43ad80520c840a380f509921cf46568c77064200a40a387211952323433f915c86872d245a886430a9e19fc83141478ada179444185bd0132051c29e8151029609540b6839f079e22a402a432d88fe23fa0afc187047d051e2f28883013214ec0a8814b13ad00a6014815f150210cc58b857d028e0cb469483430892349c1d688d510ba4a5c2d34449828e35921d6d3e318a10d0e014815f1d7e0d0c613843325760e542cd874b031e0c847658365075a55941a8931d060a175a219c02902be0e542cd933b2576) (q (ReplayFast.packedGroup 6 0xd0e2cf87ad0c7a073c82e80390c5a3602178c32105e21b8466c42f199b611c466141e58b3e1eb40f28be505e2195448e42f197ce304c2c082f0857f00cc2cf87ad29da0c84019859f0f5a0afc1db867b06b6073c1a1435b836e1c542514343a0ce4fe494c89a0857f00cc2cf87ad001a53b413dc321166a2f341ad8c0f039e3bfc104c2bf17f507965e78bcb17822f442c088f48067003419083670066552437d87a700b6376c93583a329be0dd418a8209024e07940db835508f22dac5a98bab03be0a6410e828d0e8e1f420f2c3bb17c9049e1db8bcc806737ec01940cb836e2df2019c3210196049c344811b239a026c08493ef064a07942c18189104e09ec1c0803309ba358c13a8d1880671d1c1aa868906424fbc0c683670e9234dca11803319d219d42d38c850532221c1c28e9684f7359c69e82751a3d07969f784431981049e06585270196160c49e81b71756169c443918d04f5032e084800d01964fbc34491cd0236026c19283b917c9032e084800d0196165c3ce845b26ea2f9459a8c0913f22ef2065c00d06ce0c845e68127019630442c084a6824f2cb418e9263182230240198bbc81970c840068bcd06aa0d9c5f28c11166a2fec6048bd90ae616040c3811d0532032c5de926327e6281414983431f8d042609381e5021210ec2c184810a42508c2918d6f1aca361c4398d0289030794093843b036e160c2918ba8887704240f281270aa610ec006832109021484a118aa504262fc222fcc1114522ffa084c1e5024e10ec19086770212117c33d86d30a5236042a1cd630caa14ae37b81cf20bd14a60f2810908be049c32983210953073c1498a9688bf0794093800d0642117c2c18cd908e323d466e410983ca049c006832108e204242c181b7095223d45d444a98a462e92084c1090afa2cbc5fb87c7180104260848b3311ea2cda084c553095204245fe44a98f8e23d45fc42f19826302c1788bbe88e3117c2c181b716c223d45ae445f978e15f45e788f517950796093800d06420d9c0f286fb0f4e016c6ed926b0746537c1ba845f04131a240bc81750411117e190845f077606dc23843bb966a2fec6088bbd07762f6222fcbcd036e117a0f2c321001a049c254852b014a300c0f285291ad60c840528d831ac621cca118d0083cb336434491cd10fa026c05285530ca620bc2d388e31112213c3848cc519be333c4398ded1c7e32d438b89b3063a0792295cbcd181214a68e6809b09bb194c4178801076912a619084a9076e1374293c1b71745137609381b706ce0c8426e83891c4e1e7418e937529be49b423c44dd88e22eac18e8381115a498c5a944a9824e00341908bcd17fe15f4253c553166a2fec084c10926a5049e006812727de129c290942317ca34ac26e8d26894f049c25485270642129c9f78d270b064fbc4c18d3a8a4f12a409393ef001a0c845e08be317be2f9c5f085cb02365594285c09b147d12a6093800d27de12a4a1185270a16349a293d3ef1a55142e19080a527de137669e887319d112a69f78be4894f4fbc66044a586420eda093c127001a0c8424081b7024e0c840068481076e128c2c18983171d128e0db8ba889032f345fd8bff166a303c239c11d0b95049e00681272a922df40db8be4824f0d9c1908127076e11cc1c48e270f3a0c749ba94df24da06dc23ccb6b13d62d4a239c1b724d611c65c78ab317310ede0db8b5e824f24f41b3800d06422f945e68bfb17fe302459a8573076e30441c48e270f3a049c18e8e3926ea2f64502926d177a078480f43b788f60edc90a8deb177a44a45ec445f96c62d5c5ac887316a9112e4bd86d4862308741468310875b0d540e783ac8887333c13a8cb887732fec13a8bdc864b1a248e6887d00fe4f84250832484eb154c1dc8503088622242d385290a4e09d2221c84f0faa14aa1ebc6511a6d0f263288d3e875b0c5ca67434382f24092167c32103861d6c16786f717950cb60c1817d0a3204f2188c299062e4eb216ec38110e90a96582814d829a0a9215ac08b14f10ab60c98030845f08bc6b5427ba7962e22109c57f0b4d05560068321179903f60068b34805706fc5ee40299fba0ad48a4400d8056003410987a1005203f419480cd02a9084e006802b01fa00a41948a7d0cee03344528dc51f0d05566e28f8c828f191c2ed40fd801a4aec0a5859b072a4cec8d18ebf14fa383c014802b01fa1d2c0c78321028e00c42a184811ba61e840aa860d250e48745478e4922fe249a0aac543026a0f3c261899128a1051e00692bb005215b41ca859b0e9600ac0c7816d028e3a74765854d0952129c81c4147801a4aec0b6859b072a46940148a3b1c1e468c75f8a7d0ada0c84325860d079e051c8bf8e65250a19cc18841479c9209f410940fd88f20f5c76540f182a6524a018c56d0a9a10dc4eb400d80561bcc0148329001a00ac56a400d805600c40068147070e2ca46ed8b0701422c9c221865511a6214c3848b0c806300a4015800d16520e1c2b684c9155e03f40788deb15ee054c40482a50a762c348e5803115c503c6015954d0afa00a446e88e3232221746e785a70c9a03c451040fdaa922c9a018c76b01fa4e9409a83cf0c4e00c426240f18a321852006c00d065200a2006c00d005603345578b2100562b54015800d160e02843298f8705fa48349258f88801b) (ReplayFast.packedGroup 6 0x110a1efd3a107bd110e05c8b34887702f43db43df80462cd21ebc68107770a6426d42ad855a275a1dcc79114a90c6e18d8a0e876f0de453d40d78ada035a1bec58508e90d3e2ad872480f3166403c43478aa6084a1a1c79724590c8627d87b085e324aca8041d383a6247a167c9b318d5099e1558266822f045c37542bf8e92197a125c58b0be501e628689c8804702e4056400d80f2003401181b71765008e03c802306522d0203cc079036e092a13ac3470001092e125802306522aba125c079036e092c6d883210149092e011832907bd055631687c080f300345608321014a01e40aa40a5a51e4a640824079801a281400040338ca6286a011c02318a2008c56a80790066008c0528acb14e209d49f783b6814b008c019824b0642160c0528c2884eb06dc5a0424b80f200cc0118dfb0df655246208c1b18ce226c625407980f2008c56a40798046318415f93ef00f2092c01985830312008c052855118ca31043a28e2d0c9e232c4698853088a312a052c98318c901e60118c610642008c15f80a509f601e456540a5814a0afc8e6809b0d12046c9f783650066160c2a880230642310413a85a7186e221c03c918d02f2364c9318c1a814b0afc19080a50046319a125c02304950afe01981b700462d02084c33726b500ce0068bb3004700cc589810905e2008c19082cf0066003457782bf06aa1bdc56081891c5a234440a88cb0e8a0d0c571821d06fa00dc14c8af713a21274594434386aa0d949319423062a4fac57b42f1804600cc58b84fd0afa0c84593898315dd0b3e0198b21057e0b3c37b83210046042433d865105e219dc8ab42f18a16475a167c32100662bba15fc02300662c9a144cae30ffa2bda11dcab9156e1ff455d402382120c840198aef004636c2104d42315ed06ce0db8ac0821300cc00684f881972ae40db8aa280670c8401984fb0366508c104823b019606cca11852127de00cc27d800d0642333c0848cb71962239c2a98bfb05120e040c4874706aa359467a93e30caa0a64465896b0fce00dc33e821b043a324c1c2935b0506034c07385590e650a2601980cb0476042447383210366508c27d80230d12473437d887d23fe01fc1ce4209811627b4369835b073906ce01984fb064208240198945047600340d9427b8d3e061211dc03309f6003419085030072082604589ed020a082418e835b04574a3c1ce420981161a7c2f341c3836e2f320d9c1b717f503f630f89ec819700cc27d832101964fbc07e80791a5206cc18a831d038634046b18d3719b236041aa82990dee19540e787588387032c190803309f603f403c83210da64fbc04581c3041219442544209a7de0afa0e1c677064211ac66e82930d8e3ca410890288367032c1b29429006613ec07e808b0306032c1b29263064201e42cf87ad264a1b4ca01898e80f3022c1b293ef031a1d240528689288e47342508a63064a0484053834f03860c740b583970cea0d441158a0d0452109403c861d0365070e3448121239a0d3c250808b030601d421281b3151250ec4ac40fd81964fbc019800d064232dc6538653038603f42548cce838700cc65380cb27de003419080a50d12511c8e68121069e01fc6588581196e194c71f80fd192604e650681028213140468840fd8a0600e2065c0fd036e2e3c07e8109051200cc00683210aa2140c0658039036e160c5d48ba30386232c3f38139063a0bc209cc08b127615ec09f814f02b604f45b5804906f24e8a065c0fd036e0a2408480fd06ce0c845d180cb175652b43ce937529be1e1423c40cb839e00041c0836706424fcc4b9857301a6032c52d8b8881fb00345fd80fd02120a24019800d0642140c01c8bf506aa0c5418e8bd9140a0a643ef8be52a020002084c109006606dc54f4109806600348094033801a042409c827b0aaa0d7401987a10a4227441d1831504760bc40db8a05041108ee09c80330a420a22019c27b00660c8433d800d04764fbc33b86d3059e0d0c2c183b90a8634da1dcc65111ea14ac6934343981228145fd86510dee417a167c321001a33645e68cc10b0611c2144c00d0642049a11dc321001a09ec093823b0b0606dc3708ba284770d742aa8c09166a28141678bfb0ca2047446886f705262054144823a84f700cc09c800d04f614840f2427b864200cc66e827b06424fbc6c082bf9a76194c254427b801a00cc0f2c4a3181d04e61a1810903ca09ec9f783b702720afc2c185231a0e1d9c69343b78116144c4f68105012202cc05f817f10fa1ddc1f483d90c66109a1a1c139057e160c0c4803304f64fbc69481091b0e35943a394231a064fbc69d83210da60d0c68e808b0a2627b4780835b80de29821a1c317039e0a641aa92351112204c6ab83ad056e10b42488824827300cc13d93ef064233741908cc10272332a15fc27b27de00cc0068c0f140e2f9213dc03322060424006827b063a056c1c1926b12760cd41a9830d0e2e0afc1a184a3036e1c545d584b70eb50d0e006803304f604240ad831d1276129415fc321179a00e46078c1117f616043b3427b8066003413d82bf0946440c0db82f186aa1c545b583ad238e1d6a15fc00d0066129413d41e58066042400683210b3e0afc9f783650a4a19dc3d693250da607942c182f10686073c830865507ad0d0e2cf87ad0686022c28991ff1315)))) (q (q (ReplayFast.packedGroup 6 0xd8c045801d0aae32b45de8c771c1e0e1c1408299193a0e6c07080e5087e0c5464981bf24f10b2e2bf89b0845f02f44e5421386c60e241cd8dfb2aa2184404591a325762a04070883b04aa107c0b98425016a0f141e541bf827e0afa029c255187500960068053061200740db8053004a007400683630c2255441c4839b18fe34645ee8ce323464aec442829103c203940a5816b1f96031ca824053803a06dc0068053017200948c28393044200742ab8bf106c61844aa88dfb29aa1fc46048c0f179a0b7408f88d510ba084c27d850117fe165c1e0847f1cfe1e04279411f929a373c21d8be480a7009400e800d0712461c02980230385014e00e81b7003a0d5c012800d0c220e2431e8363073637ecaa88557068e08bc08f850100a6303c5408d6e823f009400686112aa20e241b1839b045e0d1c00e83570c7a37ec2ab83b7023e014e0298bd9037e0b2c5ff40538c220e2431e836307362a040298d4b0c9a1a0c4fd411f804a0034aa88dfb07120d8c1cd86110c7a0d1c11783b7003a155c2be85a71112222c8c888b11b9e19340298c150d062fc2029d1a325760fbc07280e1029609540b9816f018e1224029811e876f303c68192bb110a18b40f08173212d08be1a38c091a024aec54083ef110a07846aa8173045e35ac1ee9086868f18f46548bbd25762a041f789bf191a05cc64e83dd0a0244e2165c29103c2122c838427380462f32012c025001a0c240128d1f001a00941398c7f00723464340955119c6167c0118e0f070e0a6468980b1062a51a2012c01d001a009405c82cb001a009405c8273003a167c1b195510a3e06dc6048bd9013e140c0dc8bfa813f007400681b70172155c218402584e600740068025013e0b2e0db8c10813f55446828d83195a383c1408d591ae212ec31e80e507ba078431683ed2111009600e81b7003a09cc012809f181210f434088e11162305204fc1b7177900962c0800d2aa200742ab8e0f0502034c04f82cb004a14044638cf8859716046aa822f135d027e6548c8d18ee027c64e4273801a09cc1658309817200e2165c2730072003413982810396034c68f8c7f1a1611346834273801a00740db8273059602e43f88bcc8597003413980b910be0884174801d036e0aac4958be506c6554443b838513462fc418a8c0f18222f6416e829905962ffc22f850111c621741a3427384e60c2400e81b707be26cc1db8bf087bf14041338bcc876f217c2ab89e8861309cc42f82e9003a06dc0068557030e0aac1ab892b17ca0d8caa88bf1085a2ef46078c1117b21d1451289af06fe472c14c88dd11c21ecc42791910f76086c3ae846d0c9a0fdc48d825684e7383c0068023055624ac174801d0aae0d8caa8838707360c5414080d304e634946428d3d099634aa139c5a10aae0c246468d571ab2352c67888f90e420a641394309861235c41ee850110ae11ba184c44d18ee32746f583dd11c21eec23742e985c6003200ec00d0c12007216ec76717f501e60f082dc803b003403c808b020a02f45be800d003a184403c89ed01a62e245d5844d16a61fc4006801d00f200564f680e7002a022c08280b5141a088405e83632aa24d741c282e90d2a1b343658dfd04a60d444ad92b7022628f40bf42e9870a08841d78e7f098e18c422542bf8a3218ba03cc079003a0796308800c80f32dcc006801d039601e415f8b11175600741748b8f0fe21bec5af876703c90ba60068221003a072c59a83632aa221dc3f8838513462dac18a8b5f053253ac5cc82cb8a1a0b2a15fcb7d16a62eac5c4889b166901e600680b9003a072c03c938d128a0afc5a38b81197e2dd215fce0f057d01e603c8b7d057f550400680b91622154c5a98b89135e2eaa0e5c66903960bc45a180bd057e48743b68101020a10dc9cb42dd85320c5c1db42cb84421a6c23f80e301ce19b40e293e711f90afe33481cb05e202f496a401d801a18245d1800d0c120072030d1f3067e248a00ec2bf00c200741658ba916a60d64148888d0d062e22165c061001a55445b58b7d16a602f44e58b730c7a0a440f0862d061241c215fc01d0b3e55545af406180c20afc2c18189001a0d8c00e8877136a1fc4110896917122ea43a2835905961d0c5be864f298a232c46988d510a621743848213013613ec2228765171d0b2e00e800d136a2ea42cf83632aa22e244b493ab1a1a0e143f88221017a474486f89cb14e609444b0864d06a218f45b985ed01a6529c95b81d30eba12241d788d509f619f442a42bf801a26d42214061801a26d43f88b5e80630a64174401d801a4e845d1800d00c200c46fd93a1003a0afc5a9401d801a00744f242bf97121bfc5d5401d817a096c337955b003a0b2c954406180620f7c0068877062a088403093a11bf6554416e8b7c83730884030838527561fc46fd95510ade06e4326876100ba250c2f5811701c6039c15f81c5298e167216ecb8916d62eaca48842d06f20a6446f82dd103e034c0d494a90d210f7e00687f127422d7a018c00d27422e8c00683df0556116c00e93a116fa2cd400693a11bf62d4c5c4803101a60a06810810102a2052c0634031889a2eaa00ed3a11bf61d2405e825b0ae619bc424955b00c2437c4e580f525520e5c11183a525c6007431e80fb0026003c828846501ee14f470791a500622a7c140445ba742) (ReplayFast.packedGroup 6 0x6600c8ab10425006600c890700b7066c065805b140602b40b240cb8336032c02d8bcd0df602b20cdc21301960af40db81c28197066c51c822b00b60064a2c80ca8457016c3c78ef10159084e02d801915dd067e30e830e80b7067c02d81d18032269a0cfc1d106ca1e3c99282c900b600644788afd0d124734220864d0236026c144819e83a307440e181b7296a05920e8c05b0335070e00c8aae837f09ac5cc41b9970e2ca20cdc01911e1049e6578ae480b737ec02d8019120d016e3c7805b01a219f46e687171de2184495d801915c6067c0a981271482027a02dc165036e18441c480190f1e067c55792a305920c7457180f3033649b409381e11bae016a0cfc01915a9066e00c897c82cb0064560412780322bda04fc3170ba900a69479331033d00663c780290336027c00c81271905051e3a387451b0d049e1c4809f00321e3ca0b8dfb024d027e3c783a3003200a40cd8147013e31eca5a8bcd0b4a06dc0b28b5e8337503413341478a4200643c788b506062d7c05681c2813f00a46684019a8561e3c00c8147013e066c7078dfb13ea06dc4f9409f942a027a0cdc0291bf621ea0a3c0190f1e27741c491f3146e051c707819a828f00a428380291add047ea1d92a08033169408f83670f1e0aac37d82e329be552400c8e0f29da0c540b281471cb250544de81e882cb0d9c37d82e329be5524a7683291c2e2bf41928689287619840ba817903d618eca8f411f803205943c794ed1c1e1ebc0c487930f1e06dc2d180610592284c1aa898d023e016c3a38d8682cb0064707878f29da0c5415585211402122c30880fd028f0aac0a38b5303a20a345a0401982ca00a426f94b5037255243c7859f003206dc0df40199c2e006457e41bf80522e620b2c30302c906e60148bfe82cb1e3c1c494ed24da0aac0148521173216940db8bff0c221e3ca7683890b363734a7a91a51cca075c780409fa742298a02dc355062100a63c7802900b6286404f805b1b76016c014878f26ea066a04fc05b0052027c3c79375146d049e0b28cd8823f0a3408f405b8052027c3c781bf00b64c9418e833506ce0304093405b837e1e3c014805b116a320a02dc1bf00b61e543c780291a0a277404f89f303720aac1b38cad297a12ec07a94df089106fe014878f14ca027c6fd81be83a32cd45b58b4103c20a641aa821d039e38743e841bf946e066e0db890280b700a402d878f03364c941b389dc8337016c014809f13e6066c05681b8833700a402d809f13e6066c0dcc1b713e9066e014805b1952340404f89f3030e1e3ca5e8d5513c208fc6c1412793e206dc480405b8f1e00a402d81b714ca302208fc1cf043a1d141bb8299062e50143a9833080b700a404f8ba2805300a437d809f00521e3ca76878f26ba0cdc1c2805b0b4606dc51787ae80b72a6c22a86970c3239fa014c02905c6027c3c78029297a184408f85a280531e3c45a878f29da00a4a5a8dfb013e049c04f805a82bf073c5db405b80b606240db8b5316822eac5c4823f16d5016e5d98b3518222fc45de815f17b100a63c794ed00b600a458582f1013e06e40a3c1b700022ecc0e78bcc823f06dc3d7405b8f1e31ec50981cf0a5a0002014c09f023e06e40db811f179a1e3c1c4926d00b600a207ec1d5002225ca02dc78f0746169402d817b0456041202dc3ab028d00a62d2878f023e027c0dc805b074613242cf867b033600a428e817b01f9066e0cd8b7083732d7c5b58b89166a2d4c06d8078823f1e3c1c4926d0746027c264859f0b36047ca7a91a50af20eac2d28f00835b0a340f0900c828f4334727908a805300a47ee8001032e387c7c1413387da4c9c03881ac823f1d2c0c7859b072a37340688ebf232e51dc7328693028d02ee7f683ed00e203ea04fc0bb013e4e8450a878f14c502ee3c7809f15fa385c264859f0cca0db4a5a8018813f027c51c89dc813f1e3c29083a3063e018463d86d31b62284a012c42d14ae213450540198b3a196c9f082bd0bf215dc0c687130dc610e400c802103a1007634589af003a472a011d1910fba0d7c6e781990c9a026c954401d91ba23843dd80ba802b04cc006802301720884012801d0aae0d8caa888770fe208bc18a801517e230245ec827317ca10b404f8c0f0e86047c327881911a606fc5fd409f801a008c05c802517e208bc5f2842d003a1fc413983572aa22f6414c80151812461443b83150aae061c2cf8dfb037230445fd8747085e027c08e88dd1026209424682ba837f146499e87648047008c099c1b70039008e012801d0aae00340df8023136609cc8c28bf1230e0c7c13183890266304480989ae837f0034012822f003a0d5c0df8611042637ec5de8bf117ca30244748c0e837f00741ab800d004a08bcaa8808b0aae061c16581bf05ba0a045f88bd917ca30445f78c0905320ddc4d7842d0e8e472c22684fb11ba2384069884f0f661eec45880fb04be11b4362809b07b618ac4fe8446850303d40068025045e554414084bb01a60d1c1848d55118e33c21a3cd051b0622ac64c4309889a34dc4638ce885bb06fc0068025045e022c17189ed020a034c05a80a900a60b745f888c917c90b76069800d004a08bc045801d1c1e039415f82dd0612355c6a184731a950c268e5844d11ba34ec3e18d2685bb1df46b341bf85960034012822f2aa2)) (q (ReplayFast.packedGroup 6 0x32f21b6c00b19a90dae0058cd686ab002c5684347801630c21a0c00b18b90cee0058c488663002c61f432580162e82190c00b16f50c460058b5a8613002c5a742f18016328a177c00b1ae90ba60058bec85c7002c66342dd80163542165c00b180d0b260058d34858b002c6bf42bd8016317a15dc00b1a290a260058c7c8503145497e4273a6b21eb2135c09101f25302133c50f13bd08068398f29040242ca131c5f70c6d097e19992a484b7161423d84ff07ba136212cc00b173d08fe23d842d262e4e5211dc1e11ede065c7e5411182861f9c40d8110804b061c2b08024847301c48d6422b811618f2109c567107108261ee913083ff19fc9d883dd11c245043dd872114a633a20f2c00b10ca19ec85a41d594960c8478e8a4883a3002c68b41c3a122453c0ff90d4836f44f489283f722cd06ce0af83b2831b4ea4954415f8d9e17f20aac6871bd9054e0068b1703920072090c70f0cc65232014c00b19f900360068fc500390036577800d00521e3c164410b9b0234740aa8c6480530074006862906524d649a6811b0242508c08580291dfe2f641a78bfa80530ca4006801d284618a49a6812102164d6408d815f0cf60ea42b58381031a00a40a98b13039e132439e86f7037241920c6c00d10ee0c544998af682bf34143a78d668217303c681810b1b0d054e6308c511c5a232c8c693b1189504869ac83850f52507c9fa4111a6be52cc173410f8016316a078c00b1809003600e8fc5001a2bba076d3050eb503ae0058cd2818b2384a71400d801a18a400e400d803a00349ac87ab283e233a056c00b0159030e0058ca480b7002ca43400d803a003402d8ab7157e0ca49a68abd158a161c1a087910d0d016e571801d001a4d34194858900b603145908b2916262b542ad83b880b70d645908b2913722c1a006c00d00b6030c655800d00b6030c1b280190f5603cc99280eb17b605945f940eb824e0d943d5932526b21dbc264873d119e05ac0758af881872b8c34483650f4e4c948e68afd0882193408d809b0556030c11d8ab481d7050c3908f9481870d943d393250d12473457e864d0236026c2208289159a0bdc56440ad839e30c202dc00d003a2c9ca1081c3164100c60058d5e803b002c58d400d801a00746c38575209200543d48754803b0d9443c8030801b00340188d86801b00343c78afd239a19141b28749031a1a249928e17021e0d441c482ab01e626ac57e91cd06ca1a249928e17058a0ca4a1d83a303d605d41a4400d803a0032018d34d003100761b280f3055613240c68749239a1a24a238121003a1e9c2208e1715fa4c940ea94830c8a043c0b38351071226ac7d08f970062050c0af4031839e30d200ec0f3003a26ac01887a911ee3eca018c00b163d00769ce879d14c500660058d7a802b002c6be400d80162cac9a68b1c8017002c00c859f001a0444018822106c623bc3f893ab070a03c438580eb002a228c419825301864adc12a897f036100560768019001a00c411088ef01e21c2c02d801506762c5c00e835f0aae06543b1864d0eba232c8c688f915ed00c600c8015001a0cec58b801d06c649ac07880ad070e0e6c18a80ed130e2b8c57b81e111f21c8401841118032003400e87510016167ca6480f1003200341b180ad002a0cec58b801d0ea2002c2cf87ad264a2c840e18b2881e306cc02d401d80b600640068015003a03c49d588ef0fe22bc437d811081e3006400a81b70efd007602d8019002a0034155801d275623bc07881118032003411080150016167c3d694d103661c2c06980ed1642006400a8af7160e2ab4586401d80b6006400a800d03660074a5e80f18f4e2c9a00ec1b3003200540768b27003200540068ae301e223743ee801d0aae096c33781111642006400a800d0676070c58b411186c60d5c1558153286a0c74060945d068a4b8c93e825900ca026c088401d80320054006833b162e15f42ab8ae3161a007458341c395c60f5c57b41b3803200540d9410b862e24ca078c00b00320dfc078823880b7016c08541658d160eea02dc019001a480c00a805b06762c5c2be85552522169c443918d0032003400a833b162e002c10488f91651016e02d81651752016c00c82e882cb074400c81c280b703b402d810b82ca2aba02dc1d1003200348e686890242016c19482bd288e0634005942302160e14110887f1285042e0b28019001a0cec58b92912a6216043ba80191bd6042a0e1c4410019066e05e91d081e31a2c0ee40ed803200540058b2880b70064062800c8017059400587f115de002c02d83890e960aac078818f0b3637ec95d91a303360d8c19d8877125e16e420f8117060a044c72480ed124a05bc42881730d324bbc0e186710ec5070e06191d1084e0bbc2448afe81e3002c50e805b003203c4006833b0ae20064006833b162e12bc5838b2109f2480c94885a711124644a628b2681e3066c06284f8801737ec00580ad0556066c1b1805b0712006400a8ebf2576052c2cd933b2346063c3a5870d28ba0d4437485d701e1002e0cd81c300b6074400c801503ca2b0400c801506760ca494b80c51a522c5c2be8b0712122c4c4c18aef28460dac57b809b0015079600c80151641074600c8015164d070e00c801509f1066e00c800c82cb006400a40cb9556036c550405b83ca006600c805b03a1) (q (ReplayFast.packedGroup 6 0x43c1cd8291034e063c3548e0f107605ac1578921025a08ec01442af8c463622136cdbb018504ce6dd80c3047e468c069826d02660b741478007055e0ddc2178a9107bd0abe328835d043a0a3c3e58487062220148c88d77055d09b600382ab04da0962151c6a90ea21eb435480f508aa457a062c78f0d520d0c0628a3284db08b46dd80eb06c209b43c780c505463732136c2dd1b76468c06988311196234c40187ff1162030c14986510d0609b4360878884230a4c50f41f98c6e290c31e41f783f23bcc7d481f71f3d07e61088eef03f23bb2108c211151910260008f3b29ca3c42043c08726ce10241ff912c8827104c7f6442b8a664b221f7d3c5122d0f3e460896f244d0e7e26684cf200d0a0614083be87231384a8e438fa5ba01d4a1c437f8c9e36444a6437d991a19fc65643738a6a41321aac535204509e62c9894084ab164428885ae847f051400c41338f1e373406286a91b76212a062c7450b360e543c7878b0cfa1d2c0d3818f106a04b40148dbb297a50cc0c3835f0186043c0698279051e08741bb931b052e0a641a8836101d502c63d680b112aa0e82055c391028a1eb4a0b4055847e0154042817102ee05ec1c39021073606c41b9879a80ab031402a86a903820e1c70781330156041408180e9089a03d48988f4d07f6100488b914d009a413a055c6a9018a015411f8145020a02dc055825520421e6c70783870f5a147421983a0868329441a0840107f6448a1a0d13b080e443a02ac23f038203142cd839523464aec1f78a8114764cec8d280e1029605b42ef8c23073614741b18341073e0f3ca7080548683051435484450cee04148978f4b009a0fec88a423f83821aa411f83ef2576052c8d180e114d2177c5408ebf1b7620ec0f88488852b36ec532423f9c1e03140a2823f0686006211fc6a9018a05143d694ed0746254402b805b0c7a45da104c681115507fe3418208838303140e840e58e3a20c2062ce0f0d520e3c45f80d3113e03142ca80e506821cac0a38007070e1aa40ff94bd0f1e07046c38d71115635645d58d3d1ace157c2c28187047d07061bf82950382485452d88dd1a76349c8c88e2d230e330214acd4b14b634aa0ffc2951ae2352c2c581fe81cb22fc069889f000e03140728899297a0a546b78d710f220d5214ac1c10b0a07fe0ff8bab1a7a2a1463341ff86fe07fc69d8b7d18821e443e541ff86fe296c3c88295150a2ea20e0cd571ab22e2452e8d2481cb22fc069889f000e03143c7873b06aa03946ab8d591712161c90a835f11ba26e48c88d251062373c625864d08bd03960628007113e22fc069878f06aa1cec1c380e12ac204fc34193790296070453480e51a3e08246b340e5818a001c44f88bf01a60d541c38133269e1aa407a80e515ba07fa1aacd6f173235c46a5835f0b160dfc4dc85bf10ea1f2c695864d085631542b393b483ff0dfc0ff8a5b1a0d0d2e227872d106d0d062ca87108413096c438837c818b0d541a58355269e1aa407a867926f2165406285670e5606ec1f68c8d0e7a19fc64e820918de1c848ae40c586824d3c062937918ed03169a78c8d06f64d3c33f858b117e383c44f80d314b64e543c887bb018a327a1e4c3950a8e4b2c724917f1cca19c21aad34f0d521e8c532434ba69e32b21a0d34f19090ce61a0814506a90c5e0a78125284d09ee07c827a852b319c3c88c64834700a418b80ea833b043c0e780ea825b03c4003825881ff158c3ac40a78b8a5192051cc09181e193c5f2407d935a01f432983c880fb278c69c406593762ebc3288be6806b2294134843706aa194c21f402f97aa00d40078294800b028c18e80a70696063c1c28065050639fc03784c700fa1874002804d005e00e2032c0ff01460c7418f80a7031e225c98c803900ca18f402b802f1cce4adca2b4065831e029c051838506720e8418e8897263200e418f86cd005e01940ce40ff831e029c07f8038805f00bc0bd847c81ff028c0538339034618f418e8191032604b403784c7004e001414a8e33009a03fc6e0412d8146029c19c81a30c7a0c7418f812d0a2205ec3a0819d0bda01c440b83f083471eac9ae419d8e824adc23e412d8a8214e42d6406580ca071a051c3850145029e19c8385073606440c9865d063a029c50680e7000a0a540268bd5133a1ed2053c31f0322064c32e86ed004e01bc01acbd5293e00d2003ce0f000e00360068b16800f001c05390210936039443e40a7800e029c0598254800f0e1c1b2819d034614c4a2981b101c204b40034475a3960b72235c5f50bf61b6a1b4c36906a21a7436880b508d511ce2a38c2085130c54132c05b01e2030c1e0802901d600540f0826520f106de0db828888e30bbc14880c288df015c77d89cf202a07f478142f1890a509c4bc833504a50aee02b844b21d50a26144829105750986130895f05e111ae19a92e688cb05bc309445f817a1184272955a88b701fc0f640d58836011c913400b8016035222ac00b1a9d11360058a82828b002c0a2444b8016219202bc00b00ad11260058b30888f002c8f7444580163162221c00b286111060058bba887f002c58c443d801629d221dc00b1a6110de0058b028863002c63a442f80162da21efc00b19650f5e0058cfe8797002c62943c580162e521e0c00b1ad10eee0058bc8876f002c61243938016) (ReplayFast.packedGroup 6 0x506c97d803301a23602019c9b5070a03a4a0d83a927de19dc1b292fb29f204b49a780590e2e00cc032807d096e0802096c0e9070a506c9a780590e2e4bec09681e5042233645af8bcd27de0d944da94f9269a282425b807c842304b407492fb07522d7a0f2c12d070a4bec3c791f316bd04b618e80e9070a506c9a780590e2e4bec43b83a3119e1e3c3d18cd9025a30a466f8cd90e2e37b44628cdc832b146c4e5808b04f6040a096cbcf175a2f4441888cb231a46fc5e140e9a9da4bec07580e901e2016438b92fb048e04b449581e5047e0844087412d887608fc3c782872aa209f2074c12d048e01641c280e9295e0652143c8cb231a1e3c0f280590e2e0e149358337032a00546f680f0832b220c4208948825b079411f80590e2e0e149f791f3136a00540ca812d0f1e37b413fc8dd232210ec13ed3e3021d09b61db93e30725091e0f281450f5a53b211dc34305dd0796a76831d070a01643c086850f4208ec0a292fb073621dc19a833724e60a0c18381e5122618f40a28247011642d415f844a83cb01643c0838507360cdc1418307066a49cc43b86850f4208ec0a292fb048e42c402b808b057e0792123c2ef0526043a120c10f0ca20bba11dd2fb01d609fc0788385062a0e6c19b83a30f1e21dc987823f00b21c5c087825904221e8439a87370f020bbc1e082871062194414985b711a60b743ff83b50136272c31e803900ae0f7486442118f1e00546f688dd232238b49f18031054a10ea019ccdd0d524fbc1b289b529f234ec33b803318c9078e2b4814481d303a41088a2b057227fa025c68f265a012c79681f303c508461c580e920420bec4a44201a98a288c620407d8cee337c03e8a1b18cd01965e68bb300ca286a068c0d119b234dc630865527c6080446888d3102a1ffc15b832f048103461ac8c68816f53147168d26811f09bc9504059863a0e2c98780590746498c19a8337061a023c9ad813f01a602dc12c878f0f561e8c5d18bab166a08b45c440b7a4c60d9c1d180d1016e0064105c7ab26e102de06883a3016e082c00a87a105dd082e3d587a31b0502de068805924c60cdc9ad80d307160cd4186813f011e0e8c3c78877016e1eac1c58c611812242c3f4919114d604ce9f18b051a6d02de1d1805924c60cdc047838b066a0c3409f935b04161e3c43b80d3071603c4087890b0fd246445358dcf1c5a210c9f18a0d0c9a00c4377843b016e04d419340d184160164931833726b6034c1c58335061a04fc047836706a60e8c3c78877042204cc068822d12161fa48c88831189503461d180d105ba1e8c6ac40d180b221dc931835306ce0e2c19a830d066e023c9ad820b074604fc069821102661e3c2c6823b0f460344633423b90ee043c02c887724c60d4c1b3838b066a0c3419b808f26b6082c1d1813f01a60844099858d0f1e034632888311196234c3f387ff01a206aa099c3a317e204cc07887a3182104ce5d983a30f1e194441888cb11a646343ff813284231e3c6ab8211045a303a108c0190f46361a105c05924c60cdc9ad80d307160cd4186813f011e0d9c1d1878f25f6082c3d587a319b208445e78ce1199a08b68c793ca84234bec02c9263066e023c5e692fb0746082c3d58cd90f460164931833726b6034c1c58335061a04fc43b8211183e30b48c7874c84234bec1d1820b0f5633643d1805924c60cdc9ad80d307160cd43c7883111961f9c8c6909919bd082e97d80ea80b301641d1420199b2073c6304059a4c60cd41b1838b061609f410087ab25f625cc081808b000218f402c41a7834e082c814821520b1082e107820721cd0806931836325f60e2c19a830b04fa25cc0b041a7a166441c105903482c30674000415d939a11a40289194818b44d48a883f9223502ae0a2801c81031d1c3a282c480970b6483d40459ee6065c7e7401f828a006402286a9003e03d422a8343009605143d6829321ed007e00f8045070e05143548080803f011400f80c50545007e025804500aa001c00f888302c202ac19283c5085e297c190814b0de102ae0b086a9008a02ac02582dd10620574465836b26da0f7a0b0c04506850576328835d045a20c446588d3231a1ffc058815d29220b24a808db082bb0f5c099d3b101a30cac10840b18ac602841bf408181d202c4441404b808a1aa4087814513dd011613691a3257636ec2cd83870d52069c068813301020d8c707839b083e0114724817305fe20ec02a808b11f60aba022c387034e166c95d91a302660204068826d1b761aa44069247055e076c025804482672104258878c8103058406881a704da0a448d180e1257605143548c390c7a04cc0ae870701021114100416182c24aec8d18aa7026704cc08741618d520a52068cdbb028a1aa40b094bd151e03420b0c1a7257636ec2cd8387028a1aa40b087d9014e2a3ca008ec71c9208ec1d985f125dd08ee8d192bb154e31ca0b0c1a704da0a448d180e1070e166c99d92bb1b7605140c786a906c6383c1cd8df5091e08ec0ae816105fe0bcc063878d048e1a846c4854704de0204023804320720aea11dcdbb0b361aa402a822f0791069e13682912346038406983870b364cec3a58145034e063c97d8133021e52f41b4878f043608ec326812d00320b740148dcf0d060ddc466423b870e0d846dd92bb234609b497d88850266))))) (q (q (q (ReplayFast.packedGroup 6 0xd8c348802f01ce0d4459d82970226256c090c17f01e20964014801501d653ac40c83c10a1a00c2040c611010202d406d8081015202d403d9551125618440308145072e0d8c0c5807f14d205d40bd8e5902de09ac045902101e2048436782f10e7a0a22090c14904922f1415381210986112c0e1414985e21b548d681490071062e04080a9016a026caa8814d00f624ac744861100c21e3c0a2825906be0e5c1b18103282a014c06d818b0c9a198c124805d1b9e232c46a918d0f7a066408d817f03fe143428c805b007a268c1a881170dca131400a85311bda06c4078418b8c22020405a80db0152040c02995510136053403d892b1d1201843c7814504b20d7c1cb836304a60d140f3817f023606643ed87e5231a235c3ad844b002a135c0e280f100e237b438b818a83cf040ca0a814503fe143439e81e683ff19ec0f7c44b1171079e26b850d0511062e1af814502fe13d408d805b03321f6c3f2918d11ae37b43ad80f109ae112a085cdf902160f544cb414188961fba085c51909ae00e41ea84b481b7093ca4f889281030d8c040825704a2529c082408192560894111834d068a01841cb8081020a040403f8a69021603dc29d91b28103088c1a285330216041203dc60902a5018603d8061003901ee00e836326ba030c1b1932500520d8c1d08375067e0e8c18f8315297a1124a6a814501024d749928259002a0b7421e80f101d600641af85631032162c34582f701b60a640f08031078214348ff81e705de24ac21d842d03de193433387170e361c7c03d946f121501ee14c80db027e050427a83db08ee21648c887b3104a1d7c10f818b0dea01ea0f7c47f0a1a0cfc12f8253016a02a445981db017e18fc48a41e78d520d0c45d412d86c20bd2072c2e3039e0cea012cccb03ce1da42258cdd199e156c3a2812d16be0d7c0f7866b01ca4e7c2c989a50f4630a428d85b11972330432a802483df164428885b3279a26943c787ab1982337c66c867f0c9e25aa096caef03ce1da42c6818908963374667855b0e8a4cac2b593ef1c4a026c0dd8cc1185219ac216865508f64bda072ccdf08961da466e8aef03de31b409680e900b232d4614878f0f56039466c41ef99ba333c2ad844b05ee32d4aa88c29077227540d041e78896079c9a78aee83cf112c2ca8ccf19ba31b445f8e0f2ac2034c335813f03ce3304205872b19b232e40ff8cca83cf001c5af81870896558409f8cdd1c1e19ac45f80d31996333c23d8cdd0ab61d14225842d0b0a218429787bb0f72177412d81a1197207963d588ea834333646c086f71ac50576288817e82ab4aec03691a2815b02b41ef414d81560062099d1cb018503a607483850066088402c87a30f560e9c1b180490fe2146c4e5808b045e02d408193cf141a076c1ad8421054e094c31c828281d3088401983850fe203a408cc13324a903a602c878f007a1fc41c2803304421e8c3d583a710ee0d8c024934f02060014073866d06a2045c074811902fe044c182872902cd04664ad8d090c1e0942074c0e3044216a42d581050a9a02f43238a350871012628b811907ea012443b822106c6159402c87ab070a506c074859108fe4f344d184bf097a0b343a140e980b2012411087a30f560e1407480590f5604641fa80490c7a1fc43c7803d020e021c2a081ef0267021407c896082330124110836300b21e8c3d58385283600cc3f88517074e046407485d3011637e44bb812993260eba08cc5170b221c449e6874302b903a63f08228809323041c28049066e0e6c11383450aca01643d5934f0a2e10ac074810b80fe1192074c3370342089c081810501ce1fec15a8a450c7a021c01c40498092159402c87a30f560e14a0d80330fe2145c21584c1097e09bc2ff870f238639fa05bcd8320163402024c3850092026405b93e5038903468ac915d0d5e435a05bc0490206039c04c81c480930e1402480b701ce4f9407d40b7870a00cc0928135141a5182024c3850066012405b8129019e038ca3040b78652550a02cc3a3070a0e8419a80b70b66146c28b817b020a4bfc0818511148a505c9d580a5269e00cc1ce8e730c3a016205bc5b1160a16cc29d817302f20462019c03301471e3ca7640658e2a2ea202cc4b5007100ce07480330f4653b2019c0e900660194a76926b0f5601649b8407d8b9255b2032c03300ca49ac02cc6a900b20e14074941b066e0d8c43481e70e7217243ec863711b6257a032c12d00b203a49a7871701a203a49a780590e2e0194465918d13aa360c6f68c0880cb0194477814d02663182032c9d501d100ce019812d01d20e14a0d80590e2e019403e8ba9175637b446e91911c5a23045c7407d80ca055407483852836016438b807d1b0e37b446e884f2aa21aa409680e9070a506c97d8c65014634ec2b3950112de18f408540a38ca602842b093dd1aad01f603281550d5203a42c883852836016438b92fb014623746f688ef063a14440ad8183279a4a6403e40a381d246444188dcf0c9a23040968e2d016e066c628406582aa00cc074934f00b21c5c59a8c1100ca0e14074941b269e303c35488311b9e2ecc326819b014501969a788cb231a01920aac0e9025a4d3c02c87171182034618e83a3119e4dc46c18c0902aa358a032d1bf17e100ce074932b01364d6408d8385261e0c544da93ef0752) (ReplayFast.packedGroup 6 0xfec01c41c387f200e20cdc3f70071053e286814e8317066c0c540358c9a00d20c6c4170319070615581a2836f1874131411589d6045206ac5f501a906ce007829c83633fb4aa28116805b15942c8850908fe465431284bf2422003c0164127824e2b0a0d5c35f0e8a08dc418414f88fe252c955814f055903ee07d82ee83370e7c80284d522d1063628b884683173ff489c84d1227d044e0898b2082c71b544af8b2082bf040c00e41498b6a0f3a0a0ca7f0f11044e23381dd0d062b9a01fc14502261ea401f81228273106c31e4133932a08241be412183f2045a089c1210266045c0898139115e040a09cc1e303760512089c121026605143d28421022504ce0818121028a1e940f181bb0a361dc4094c63d01710086010801b01ed048e0a287a907450486090803b028904860f18371024212cc9df8719020904860a281198f5216ca08bc1d5085200e2089c0390c7a0752085c41d0c7903fe0f18569003903ee00e814500321e3c00180fa80c30f7401c4003a9da1aa400e801f01e2042c0758359071247cc12c8449028a068c01483790532000c0878241033a0e8c1d0806101fe0cdc06186ef0896044c08b83c102221fe440883b5032e0ada08bc29307121aa450b850d08fe1a641d5870314363fac2fd867702d6366a089c6a9003a000c087801f01e203ac0a2813f02860f0450b85970a1a11fc9d386990756058c50d85fb2abe19da085c389282d03ee354801d028a08ec00c40df81aa266c1ec40db9ace1bdc66f40c783722c5a043c427010e00e2062c46b244d02ee03a91ac8173108c25a8038816b122401c409f868e027c1db403995fe02d401c8d1903a21eac1c38007296a22645278dd5282e2dcc68e8d07186e159465c87c71a2102062c98080816b070401c40818f4616c203dcf6909a23e4203cc4e514b100b635185ff005a12b421a83d480c30a441ac8745043a073ca81402f86c6529490485f10251002e00e807b00c21e3c1b1955100060c7c8c3833d06ea0e24005807f029a00bc12f80a9018e048c96782d500b61bbc00a8d470ef623748c8884304b100be005807f0006461c19e831f06c600bc054824f05a100be030802f0d9e19340019187067e002c045836326fe268caa8814d0fe201fc0f4838906ea0cf4a26831f028a01ec3c7810100f2020408d80150172237405a40b99d12008c12c40b582660b72040c0d31d120b54377875711961f9c8c680b511e606ac09f8081030222f428695188103020401c40b585d211048e582ca81031dcc40581fb042a423203cc73d00b602ec0628038805f000c03c91868017000c8c38389028a01843d68003230e0e2400a800300160c7c787955100060c7c3f8944d230e0cfc1b1937f00161f8c9dd9415280653c44f6818325f2030c017868b05b900be1a08038801701ec0019187067e0d8c9bf814d071251343f8831f00c21b3c12f8103015230ec0be811b002a3a243c780c304b20b740118c2a800755440308363000646f4931833f001600bc040815f260e3c3a040c003237a01e61c481450f5a0182017c003237a0e240a280610f5a000c8de833f06c6094c00592632aa201843678103282a3c3a005c003237a0e2419f836324c655440a2807b00c201fc042808b03d2063405e826b0016094c0d984730765002e13894a703b6036c4068260800705140018081001602140ba817b011618f402b802f256e0e940ed84c30b8a112c15d83e1036d00be001800b011618f4aa880811cb22622005c08100060bbc00f80611a1a0e5caa8836300160414017810280bb158c1bf402f817a02a40a280f7003600bc129864d00ba4e2a017c0a901ee01c4a0a80d3017a02d41778145068a1914017880d00f2257ca4e85f5084214640f7407985de18f44af402f828a00bca4e867b1bf211ba017c02f0e6218f43978029018603c40758079078100be0a2810b0281002e040800305de007caa8814500f60d8c00580fb0022076c2a28011044603dc038801b293e4b8c98392b705de00bc238820300721464486402f889604f410289630522218c0cb830880170204aa89307256e000c177801f00c205143d68d0d072e01ec1b180b5015202f4a458971048a076c2e485c50b8e2034017853b0a6215042cb835105520b0c089801b02fe131407b91f9089614741fa820500160a44220400b9b3a081400581a92012037c7ff402f8f1a1cfc12680bf01720aa40178350817306444ad855d0e4502060018061028a1eb468683972aa201ec1b1822102320204ac0819b04ae02d40ed85c51cfe1e043c194a5044202d40ed85c51cfe171c05492b7028a04e40c8801b125e518408b81130e464ab415f8239096a0742040c221028a1eb4686825104a602a405e864d266a151c02e8e7f189a24bc3c186990fae045c39189250bf60494261801b0a321ed4237400380c20e5caa8878f06c624ac040822102be0464001825104a602d4331892d241e02e401e85e9084502e60308397010208841b181190006094405a955104a6040c06986cb0c22193402e864102be02e403d814d062a1e3c4ad83510316044c09041198442554408c40038006020403083972aa20524a17800304420d8c9ad8e7f000a17141a881d303b5062e14b8351000a36346ec82171bcd05260408221017201ecaa8814d0c2201841cb83150f1e)) (q (ReplayFast.packedGroup 6 0x2e4958922680af037428881450a1a02740cf92af017217ec11381b50f3a274441e80570896453a0dac5c70b8a1a9c019801c833f14340ad830f09ce02e42728218828b03742868511013a056c31e831d0f4e05140cf85c5036a112c10887f30f89067e31d904b033d0516180817c81bb056c06e815b028a13d40fc82378082007403f8033246e4b6a0fcc15b040105160ad8145008225920a2c15b01bb0c740c1409d813a1644083809d0a22164497d85af0cf5027600e8145013a4bec33d409d828a056c28692fb00660c7496d818304de116a02fc01d0ede017459087ab00be233c18f85b30a22145c0bc80c70e7a243c33d8fe915de0474589405f80ba2c844ea801c80870e0c18e815b14d6010a02ecb0700ba2c32021c68d0306010c25c405d86be1e4472188d31162214c46591e5231a193c3a28561030e10b43a6867f0b1601748df824b23964e549de88290d7e11b404e81c309a6017c06e929d03f108be2188299059d08a63cc84ba83bb04fca3182e701a61faa0dec7990185069685d81e3219d055619a81bc828f1e6400f82ef0f1e52f429681608277232c8c6811588ea005207ec27f08e90306935831d066a00743cc80c081bf52c4031800b029a1d4408a844b0cf60e243d094ed060603f493688b881670414059810302fe21f403880de822b0074070c1450b360e540c7874b1d7e0c8c95d91a302aa052c0708a6902760454a3b8add000e1c8a09dd1a301c24aec0a58a6902aa009c1ca8323027606940a38104806b00d433b9158839f0af40e7836a82334c6436a895f229603e486884611a6e046410a81dc844f1b544af82ee844b44548a581c3225d087e10f8f4c83ab0bbc0878651003100e677a8fc100723eda0e8c1d122223ce40ea910883a3089401c81d1225508967a0819b1e8d087e10f91168447146c457842081bf108404385f501bd087e0e89130842f07447fd4211a2663d3c0e8911883ff164426389750df907767d78f7a838f4bfc2e08104836b0a7c31d8361063254a209dc41f036a04ea047c1dd011e070c0f190c6837f0ccc96f418b8c7e18ea0c4ca11195105d646180b882df05bc0e9819b224d05be8b481c32241051e02680b881b7003c91340d99fda1dc408140839e9a45340ed913080cf0af48e5833a8083018c0bd85b3008200b4045831f00c605bc18e83150f1e1e8c58b8aef2ac22b0457b893316510106031802d03ca020c045831f02ea4d640b7831d02f6095410889a50e66506431f83e70cf62c4c4878aaf00822bba016c06301b218f4015811903de095418f817502f605bc0e3867b134a16449ac8067037e00b45d580db1ace04747f240678cf6333c01291671fca12548928047031500b60bd816f134a09540a3831f02ea071c33d859126b2558418e81bf06b21e440168b35171e2dac38a8189070238b414c917500ce232c1cb8399291e09320dfc1bf1751071e2b2919508fe126428441bf8cf6359408e8fe31fca124c4878fd9010a062e9e683d2805b095418f831d02de05ec0ba8791007a00b433d818b19ea047437b8fe4831705d40bd816f0f2200f40168357030e269412a8147063e0c7418a837b0532525c033853327320e5c1cc824d043620b447294911a85019e0bd816f0b2207fc278402d8b221594016806708fe071c25f411980c600ac12a859101b218f418f817526b20c740b7817b062a33645d18d011b020a6408c9347274e1bf46b18533292e1e3c9cc4119a6b22e8c18f8cd904aa164418e92ab09ea19ec0d08d63098e010608e89628057036418f806302de0c740bd80410ace09e44a8802b02f6018c020856704f225447f680d90c7a05bc0c5806301b218f46b58b17042e433a020c0d90c7a0c7c0ba806302de0c740bd8041037e20dc0158fed031604648a8402b906e558418a802b043e07bc66c8d831a0216cc3c78932843f07bc6b541bf863a254495c844f0f46016498541198c7a4d64ab081bf10b62ffc10b81191eed085e1488293193a03a462a411984d6400c0d48fbc808303640ba806326b205bc0bd8119042e0e643d18951008201ee0f78b2080832c5c31e818b00d60b1c04683f1008217144a98dc500f63e3a10bc17b0b66018a06cc06302f60362108c565288208262c8840f085613c2102c1c32231080e8299041033640ea100c591085612aca0c41f387de40c2016c591005a4e9a0eed0bf2192066c86d408fa17a074c85c4063863a05ec00e808b028a002c18f929903e6018c33d844b033a0f0401881dd20a9018e0f9801d063e002c042808b02f605d418a808f0986018c100863d1c2a40fc96183e50c2e14ec2418de519921e6c582826480c705d40bd84c300fe021404581e928be48bc1c285c50d0a0f540318a6884034a644c4408f80160c7c94c801d028a09bc917808b011e26220f9c01d063e002c94c814500fe022c0b7817b02ea1ccc0f98203040209bc102921105bd081613782f90bb213d2101c67b08961b2436f894683e74a640a2808f040a112c06a81f304050816261847f07ca38520f9d299028a19ec22581f30336141489941f3a0aa426c0f990e0840740f486081f32109080623f84c10a6224e20ffd347120907e61fa83e28073101401c41ef8c5a00e20f3c4070071078e201803883bb13fc01c41db880200e20eac3ff0071074e1fe803883a3) (q (ReplayFast.packedGroup 6 0xa040c081000503a607480028393072400140498092000a0cac1950005016602c800283bf506400141dd8502000a0edc2550005076620a80028293052400141d586e6000a0e7c42b000507161aa800283834e6400141bd8696000a0ddc20b0005041e0838002836b269400141ad8426000a0d5ca4f0005069e3958002834716bc001419fa79a000a0cec54b0005066641b8002830f1fd40014181a73e000a0b2d35900050586ab08002807700ec001415fa836000a0abc8bf000505566f78002829b3f1400141478376000a0a2c269000504fea04800282770b5c001412fa692000a08ed379000504569b2800282232bec001410f919e000a07ec8c1000503ee95c800281e349c400140ed889e000a075c5910005039e2d4800281cb145c00140df8a22000a06ec5650005035e28d800281a71e7c00140c38b26000a060c595000502d63d5800281631ea400140ad8f46000a055c5b3000502962d68002814716ac00140a18ace000a04fc003279a01040458107013e078c57d912c813f071c884409b830201040bf409985fa00fc2a34067a1b226648a9406594ce4f1202ec38526b60cdc27b404b838644c201bc003020a040c04393cd022e01c42c88459235a257a01ac4b1076100c688d8f5103ce4542014c1db1ea100765908aaf164e01745944019818e00d200bc06500490056001803d0f1e005a005c4250169001e3738003800600540558031230e04bc1c482731169000e12c80070892002c00a80fb05de00740558019021e000c01992fb018606740a04003802a002c05581d500060c7c3f8804a8007001c078802906f2005407d800b021e0bbc05580191062232c1af874501d60a640d580370186086c00180eb021e075c6d84003870a00a40758299000e03c41bc801501f6002c08782ef0156006441888cb05ba02c421d80030782068c0884003800617142e48385002a03ec005810f05de02ac00c883111a61ffc468881503aa005405587ad0b2e343407582ef1cfe49d40e09011029e112a001c3850156006400a82ef00060e9a025c04b002a02ac03381eb03d21714053800f03b2069a033c04b002a0bbc00e83b31e1e022c99081ef213e439c0fd91068097005400e80990c7a00cc03380990096187497d9423063a07b4763801b001e0cb204cc04b05ca52640af404b8096019e00a822b0039018e1c1918a8097012c1ce405b8a8e481a025c01d020a002c73d4015802a1e3c45a8031803a03ac005810f014a36c200ac0150062148412c4031802a019c0a6800701e200a4181861128b20de4061810f01d6030400e81cb002a019c3d08389060651641d1926d00c6012a00ac0a100ce053404f856306be061c3a2801d000e02ac0788015005210ec0058447021e00c405680eb0532034c46e8ded1fa2016c33e809b03321f6c3f2803711ae086c10e88430186112c04c8b0526b6039c0e280a28137007404d81050bde0582069c563030e1d143ee9191130208c430040ad80ce027c003800b021e00a400a80f1029a0d7c056403180ce027c003800b021e028421d8029002a03c40a6835f006202b63f880c3047a0b72018c11b000e03c41af801d015603ac08e8031015a0f0405182dd160a08f406140ad8532158c1af80ed056653aa051c4830a1a0c5c1f283cd0dc90286033814d013e158c1af81870e8a001c07880150052002c223858f021e028432a93e314be25ac46a83c10cfa1ef4300811b014603ac14c87c708ba127c018821b018614341c2935b23520a0c0ef873303820772051c00b021e0d843f8831f0186087465d409f84b2019c19480ab013e112c005801d27de0534014810f01d610ec13e88d1102a0eb204fc00b0d8501be64d86d680cf4bec0518d9f000e007401980c3088655440338259013e01bc056814c8183127c21d40ad8876127c087406f9b3e005400380f1003a00cc061838308ea238c18e87ed073601bc08081031992055c11b8a6a80df0cd4003801d01a60084485813f071a0c34037862708b62b7204fc01d0066030caa883b71b3e0dac00383bb014a0a340008a9301c9019e6cf801d0066030caa8836527de53e4075809f119646346d88066813f027c136827d1b620cc204fc0ab06da36c419c401fa63e27b2003c3870646007400f82ef01820554003871700b61e846e64007803a007c17780c101ba027c3268165289a00740038259029a035c0568277103a46440a38dce81af001c12c814d062a0e8c3c7813b1b9d027e00e801f05de513400580a501821e6405580fd062a035c1d180df0186112c33d873d022a419487c9159046a027a07ec165015a051400e879906ee030a06bc00b070e007400f82ef192e05343cc831507360e8c19a878f0f42030c00a8f9d01ae03f20b2c13f2042034c95d801d289a002c05280c1045202b40aa819f076e0cec1e581650579067e14681ad043a073c14d80e4815b0074a26800b014a03040564145803a513400580a501820514056c0ad000105160a28821100e007400f82ef02aa002c08a86d70cfa27dc0874115903e237c00e801f05de1e3c3d0811482ab06f400e4145a89a030400e879905da0bac0f0822e81c3011c0f840dd8486038204ed27f290a1a4202bd4ed02b60c7402b8383013a01fc019815524d5027606e85110039015e0a280dd0a1a056c02b819f255e) (ReplayFast.packedGroup 6 0xa48a8405b81be016a036c67b121e01ca02dc0d902e20394272817300da489c2e2805a80db039406c84e502e601ec036804d02e2003c06a84510432517c0b140d589ca0f442e287b5043101ee06c817101ca02841e983d1001e17140b987b5125101b606c801502e601b2039c07b229d01b60b880e509ca255c10c80730f6a17442e284e3244e153406088b680b7188410c404d81b205c40728105009a489c2e484e325fe0354081801500da30f422980c301ce115c02680c500b5035627495390b8a035206cc17101b100c6aa2937300610366aba80b880bf2abc02f8b2681ab0384913408381ca035c0e3810301be18f405c807126320fc407680990c4a015405b803080cf05ec087405581ae0154033895f02064c6405c80d709ca019c4af8055020612c41ce406781ae036202ac06700aa035c04182251056257a041c6a90215019e02a80d50106019c86886bd2295020e06a895f01ae011c91386a90105015606b81ef00aa03544af80d7008e489c35490cf0d76019c041c0ad11b1015606b81450cf603644af80830d72453c0bd817100aa400c3b481a9138212c47de408392be20ac04140d98d5218f204ec0df01ca05541f685c501b500a6014913481070274867405b8c7a236408480b90bfe048caac81c1017217fc02d80d90b8a17240528083062653b40d080b7228600a48b940d989ca17dc05c40a5806a02ac05a80d9020a048c052863d010d048e06e80a125fd036606c80490c79036601a8116814b029407580d8821304a40848122825304a408490e6825304248b786b522d9048e09191790d6643c2091c6bd0d6243ba084c10902461aac8af4123821245c435790ec82131ab435d86b721d1020e06f873880b70394055400980b6002408480ad016219dc2a3863d1f4e05c405c81dd0bf6115c0c487d710ee04cc041405b8d9e0024084805b01ca05c40b9900f017222547874009816a0022025c09d030e1acc025409da18a070c85d403fa29e0814899400983160424004863d017203948074009813a00fc09186770f9a0022091c10902ee028c1b78009813a09ac49a818b007e18f40848177001244b41508aab01be018458b40098246070c7ed80091efd048e7be80091fad0276084818b01ca403c09480b10cee04240c5803f01ce06bc06f863d015a02c4699854726661ce40bd809d2aba01fc1879003225a42347de8bb9229900fe0848123031605bc05c8177007e02c433b403f8246062c0b780b9013203a422d8363007e4ccc091810902de02e4072817b237a0cf475894a70765062e0c583eb0162151a0c5c0df0211061e88b86b321750426084863d030e034c02d81b08213061c367810901a60f6c00081b0830f0efc2fd8457126a061c084818981620e644a9867682131b3c0844187a66e24d40c24109810e045c084900e82df03845e241499df61f244e78f0882471b3c31e411983a202d40494111908e0f442e083d30b8a33ac04340d381a6081a084c0fd13a606c207fc8912a3102fe00083db01be03ac0e781b509e213bc0ad92c4812703ac06f8093017e072405681a301c6007205fc0df0155021607580bf09d60212071c0a1028d023e1478ae280ff043c03d40018002010408780df01d6029407f81c500b6079c0e4809300fd0236020810e80d31864047400181fa011c000860302910006000806901d6037c04980e3008243fa034c0d501d6037c04980e3008e083c088808d00d20422088c20f01aa03ac06f809301c607cc0e7815b12ea04260fa908881c7011c035840f0119034e0699113033644b2069c20703a6078c88440cb850a02a64d48348813f032c54e408f81a6062a045c5f5029102160508193236d016e06f805b0082051c05080eb012603fc0e4810f00ff06d400e405b80b6051c06f80a101fe02ac05a86770bf603f472f92fd06c6254a02dc0df0156051c05080ff022e1b3c02d403580fe022c04980eb07da030c0208035010a19f405480e302661b5422b828b040e023c100809e81c7010401a827b010a19f40849262815301040458110813f43f40cd90fe810b022c020811100fe022c04980eb07da0214020803504f6024c03f80490406061a01ac049020200d4071807f0116024c07583ed0186061c1158133010b45348a381d32261012605a80aa806b02ac05a809300fe030408080f70116021401a804903c100d603f8093013e030408080f7008251e404580410222048c07486772532000401a895e813f024c03f80c1020203dc04580eb07da030c02080850222048c02487f100661cf405b81a10cf607840e3816f2285024e04f819f0082022c08780930132291a049c041013e022c042807f01264aa405483ed017e07a2049c19f0116041c0e381d900820e8c088810f013e021408c827b019e3fb4049808b00ae131c03f81a50376257c9ad81888377022c03f87f6834b06943fb895f26b631841468ca88233071c08081192632257c69b8c610caa06ea04fc09f033e01040458107038e0444103d1112256070c8a2409f833e0104045809f03a6066c08381c70222444a101d2630066517c0df4201840e0854101400393aa000a0ffc1ff000505760ae800283f3088c00141f38412000a0f2c1e5000507c68d5800283db09e4001418d831a000a0f5c267000507a6100800283cf45ec00141e183e6)))) (q (q (ReplayFast.packedGroup 6 0x21c0128039098e008c18f92b7000a030c39e80c1000e00040558073073200dc0bf8931001e006c0388103001a04f400c8a4500ad00661e183c7003203244a9400f804600dc498817f007202ac1cc839700e60094263831f0a8214fc0038005000247e41f691ad0ba21714137931d06a2003c0138605003e029c0b1400f80e6008c01c831f256e009400280c30e7a03040038001024a003a01bc073004a00e42638023063e4adc00280c30e7a0304298853b000e00040b588b700ea4c9c05d816723f2171413784c1001f0f6401d89cb006e1164007403ba4a6032a01cc0c1004a001c0028185030604340b38075010d00960038005063a060c04383f30f9e018a007c0b7001d008e0038116804326a47df4007800a0004011802500420e0c18e899f14d6011c0c2800d24d64bec0318363036e18f400380cd0cee00be13a8ad4800f001c0d9813c8043009405580010c7a00bc01091871326048495b839c804300141c28397004100be0008023114e18f2012c00500024b4430c800500020c741d180ad00fa18da011c00b081a008c002800d03f2040a011c61b000a008c4b381828047002c002838f00161034000807300da067430d831f000a026ca8591f8801f03440d088b88017000431e40058016000431e80fd0016000405f81db01be383c00780ab032a272c081878f062a0c7c18e897106b629b400288b91e0200946d88c5118ca30cc24b834e801f054c0058001017e008c18f831d005e003ca4f8a6d03b6243c45c402f8c3a20fc3da950b02b9003e000800b00460c7c18e80bf01be383c007802f265a03bc01c883f0e6500e60548285037e0454905402f8002002c011831f14da02fc0f581db01be383c0178823007602b4905890f0226429487981fd1ec100ae05683a28047000406f800b017e060c0ad8185039e022c30d863703fe17dc106400b80160004049400b80160c7c01192b7063a076c06f80eb020e073c33d81ff0056243c3f7402b81be021c0e4802301c6383c052801f1396040c07083e9019e03a407b402381be045a005c02b0072008c06f8183030a011c0ed8153021a04f4028800b09da011201cc02301be061402381db01ba04c40f6805e8047037c0c18159030a043401180eb015e07ac01c813500a500e609e8051009e002c957821880570c7c06f8003a8f2000a011c537028d000e024831f008e4a7c0008113000500764d48fb080070c7c02380030e2e00aa001c001063e011c59080eb230e0dd419e944d01e60e8c05892fb253e03d41b08003029a0184a2d930d05a6046c0e68023003a069c04980790071008e1d180b10f1e26ac093877911ba027c57185630282008c56a4061863e011ca2680f3253e000407a804280930c7c023944d01e64bec94f800101ea1cf409980c7008726a47e1402ba53e00ac02192fb253e031a021c31f253e0534075804301561e3c70780f3000203d44d48fb516422b045948b0d15ee0b84116402b800204ca001c00301ca0c7c044889106c204dc04d80dd01e2051c0158db902561e1a015c003063e03940e780dd0056051c05588772aa203ec0104003809204dc07280610082000a030c13701ca0c7c0c24053810a053a024c0e5026e073c0f84047832a029200cc0b1016a066400c40458332017a010c195016a066407a80c702264572000c1e50001004606b8035003e004407b8053004246a4059813c8057037409b8704800300040244003814a06140238f9a8003019c0008003020a00ac08740038002003455780e5162e01a40338003016a075403584e5018a293402880a10276118c586873d037219a4030904315aa01141198f8080d700040018af7162e01a4087804102e605840378143158101a6000954500d20004035809d00f501a600083ec80cf0124033808d020601a4087800312e252641ce408d80920394034911f012a02640468097017a047c10840bd81ca025caa4890e813300040068069019a06ac05a803a812b01a4000954480d30124034809d012a000403dc0b500f5025603480490002104a034c04900d2019c05c406988ae02d436d4057814a26a40fb400181d6037c0cf80b5025e00040f280df022100060f280df000202540e892f103ca015c06f80ab00d2077a04ac1e50002037c28281190155000606f81170002034a045c08708420144045400187b6000203dc1750db100c606b80df013a00c2039c0b1015501be7fc82171ded01b6a4e921f063e03fa01dc00506c60e8c1d0833f116a17f402085f10156039406b818d0822047c01d890f0421017e02f8b28800b00140c080e90206040403685f7051601cc055841d021618ec2e7806e80e702d4115406d800a040c08080bd00820d8c087839b1bbe17c4039400581320014079806d002202446e880f901ee01c404a809700f5026600280f300da00440488c3b1ba203e404a80bd0b8a185c04c80d50c7a035c0bf8121026e0f6206ac0b50dad026605e8099012f0c7c0874095a93e0e7203dc63d0c6e035c453400580da0d8c0748385000a0884933807b2412529203dc221070a51e490489b680db01b407480ef05822582036c36301e6322c4c28105012e025412b806d011a01ce04c863680db072c09c81ac80b7016c0b9804d01ca03640b684e500e60b6c01d800300d901ce039899f0cf501ce272812c8053) (ReplayFast.packedGroup 4 0x1402d8009077a19ea004c00f063a000c06b80150012002c072801106c20c6c158401180fe243c8a7400b8006035c005400f8006039400787f10cf5003e00380a1027e001439e80090fe2003c0639160801f000c072890f0013001c00180d701ca00140008081006601643f88b0501d20054073867b0322004c522800900aa0194053863d241a02e401f805d009605dc07c82a1002d002633d873d001d001e00180d701ca00140008007006601643f880ad001219ec39e8055001f02dc0d09160800f000400180d701ca017c056929f0c7a4eac33d8677019a37147c58f851f0e01dc7c64003800600d40208001074602b4590800f00220474935836315aa044c07a808f000d00460028003006a01041d180ad018e1cf40078001022603d400880f3008500460018041074602b4002873d006a031c000800f022603d487a8b21001a03040b083871d9605a41cd8f931fce0d8c0cb8ad5051e2a82007c003006a010443b8ad528f200d494c8db115dd001e079801c800706d4007819f0036000c0078023000e041c05281d9003e272c08180e1002203a40674007800e006400280250046000c95b80268037001c00c8005004a008c00192b702c2055c0a5801b004f1cf40638148803703843cd4019800a001c3e7808680070c7c001400f800e)) (q (ReplayFast.packedGroup 3 0x1c00080f501e6044c0104009801e0c7418f800b00120014000895128ee39946fd813f030219cc0eb80a1019a00ba007c31d001600140cc80c70006035c000863d005a00c4014400b800e000c06b800100160c7c18e802d010618f408193bf2a025054204400d8266087a005c00b074602b400180d7000a000431e804d001a4b6c39e800f016e07bc4e1400fa20a424c0fd90d6801b05f400394f124c20972005c0070006035c000817702da04140818161012218f46e88f0e8013000c0028001001a05340b2836527de05dc9358082800f000c003816502f21062003c38502be003c00380a1027e002c00180d701ca) (q (ReplayFast.packedGroup 1 0x52c0b881bd00121e3c051803d002203d4a2e877107a60032008c0c1031e3a742a684e30722172431e945d244e02e2004c0090745003e004802b0016) (ReplayFast.packedGroup 0 0x16001c00180d701ca0014000800f023a05840ab838702a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34088 : (runProg 6 (evenMask 217) (s34088,get4 s34088 0) p34088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h40 h60 h76 h80 h88 h96 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34088 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3533,(R (R Z7370 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u20 Z997 20),Z4510,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1828,Z5301,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6230,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z174,Z3738,Z7583,Z174⟩,⟨(R Z1195 u88 88),(R (R Z4709 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),Z5553,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,(R (R Z6504 u40 40) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4019 u8 8) u103 103),(R (R Z7706 u40 40) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1400,(R Z4869 u8 8),Z1400,Z1400⟩,⟨Z2247,(R (R Z5702 u60 60) u124 124),Z2247,Z2247⟩,⟨Z2978,Z6799,Z2978,Z2978⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4244 u60 60) u124 124),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1569 29),Z5164,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,Z7007,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R Z7501 u88 88),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),Z4588,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),Z5436,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2613 113),(R Z6355 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3811,Z7620,Z267⟩,⟨(R u93 Z1286 93),(R Z4754 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2160,Z5576,Z2160,Z2160⟩,⟨(R Z2836 u103 103),Z6554,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z486 76),Z4124,Z7752,(R u76 Z486 76)⟩,⟨(R u29 Z1469 29),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z5788,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3018,(R Z6820 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z720 u80 80),Z4355,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u96 (R (R Z1656 u80 80) u88 88) 96),Z5186,(R u96 (R (R Z1656 u80 80) u88 88) 96),(R u96 (R (R Z1656 u80 80) u88 88) 96)⟩,⟨(R u16 Z2442 16),Z5990,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨(R u96 Z3299 96),Z7094,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7533,(R u65 Z62 65)⟩,⟨Z1120,(R Z4627 u103 103),Z1120,Z1120⟩,⟨Z1941,(R (R Z5478 u60 60) u124 124),Z1941,Z1941⟩,⟨(R u49 Z2682 49),Z6412,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z291,Z3856,(R Z7649 u88 88),Z291⟩,⟨Z1335,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1335,Z1335⟩,⟨Z2185,(R (R Z5622 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2862,(R (R Z6608 u40 40) u104 104),Z2862,Z2862⟩⟩,⟨⟨Z524,Z4176,Z7792,Z524⟩,⟨(R u93 Z1491 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2321 109),(R Z5819 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u124 124),(R (R Z6848 u40 40) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4410 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1736,Z5238,Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6050,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3341,Z7154,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3704,Z7560,(R u1 Z103 1)⟩,⟨Z1154,(R (R Z4663 u60 60) u124 124),Z1154,Z1154⟩,⟨(R Z1973 u104 104),(R (R Z5503 u60 60) u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2771,(R (R (R Z6462 u40 40) u88 88) u104 104),Z2771,Z2771⟩⟩,⟨⟨Z328,Z3884,(R Z7670 u88 88),Z328⟩,⟨Z1370,(R Z4822 u8 8),Z1370,Z1370⟩,⟨Z2217,Z5652,Z2217,Z2217⟩,⟨(R u113 Z2921 113),Z6706,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z4215,(R (R Z7815 u40 40) u104 104),Z555⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5125,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u45 Z2338 45),Z5846,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3195,Z6878,Z3195,Z3195⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4459 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1788,Z5279,Z1788,Z1788⟩,⟨(R u113 Z2521 113),(R (R Z6138 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,(R (R Z7267 u40 40) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,Z7392,(R u1 Z12 1)⟩,⟨(R u20 Z1001 20),(R Z4560 u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1838,(R (R Z5307 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z6242,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3759,Z7599,(R u76 Z182 76)⟩,⟨(R Z1199 u88 88),Z4716,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R Z5560 u103 103),Z2136,Z2136⟩,⟨Z2805,Z6518,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4037 u8 8) u60 60) u124 124),(R (R Z7733 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1407,(R Z4874 u8 8),Z1407,Z1407⟩,⟨Z2269,(R Z5764 u103 103),Z2269,Z2269⟩,⟨Z2990,Z6804,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4251,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u45 Z2395 45),(R (R Z5922 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,(R (R Z7012 u40 40) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R Z7507 u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1083 93),Z4599,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),(R (R Z5440 u60 60) u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2617 113),(R (R Z6370 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,Z3823,Z7629,Z276⟩,⟨Z1304,(R Z4759 u8 8),Z1304,Z1304⟩,⟨Z2165,(R (R Z5581 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2840,(R (R Z6570 u40 40) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z492,Z4135,Z7760,Z492⟩,⟨(R u29 Z1473 29),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),Z5800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3023 u60 60),(R Z6824 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4360 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5190 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2467,(R (R Z5998 u40 40) u104 104),Z2467,Z2467⟩,⟨(R u96 Z3306 96),Z7101,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R (R Z7541 u40 40) u104 104),(R u65 Z66 65)⟩,⟨Z1131,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1131,Z1131⟩,⟨(R Z1947 u40 40),(R Z5483 u103 103),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2720 113),Z6422,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z295,Z3868,(R Z7654 u88 88),Z295⟩,⟨Z1347,(R Z4801 u8 8),Z1347,Z1347⟩,⟨Z2189,(R Z5628 u103 103),Z2189,Z2189⟩,⟨Z2867,(R (R Z6616 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z536 u12 12),Z4182,(R (R Z7800 u40 40) u104 104),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5107 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5824 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6857 u40 40) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4416,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1753,Z5242,Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R (R Z6070 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3359,(R (R Z7207 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,Z7566,(R u65 Z117 65)⟩,⟨Z1169,Z4671,Z1169,Z1169⟩,⟨Z1989,Z5508,Z1989,Z1989⟩,⟨Z2776,(R Z6472 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z334,(R Z3979 u8 8),(R Z7674 u88 88),Z334⟩,⟨Z1382,(R Z4829 u8 8),Z1382,Z1382⟩,⟨Z2224,(R (R Z5677 u60 60) u124 124),Z2224,Z2224⟩,⟨(R u113 Z2934 113),(R (R Z6723 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4223 u103 103),Z7821,(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z5133,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R (R Z5854 u60 60) u124 124),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z6926,Z3207,Z3207⟩⟩,⟨⟨(R Z983 u84 84),Z4467,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1800,Z5284,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3462,Z7290,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R (R Z7493 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u20 Z1005 20),Z4568,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1852,(R (R Z5311 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2587 49),(R (R Z6264 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R (R Z7609 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u20 Z1208 20),(R (R Z4724 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2146,Z5568,Z2146,Z2146⟩,⟨Z2817,Z6536,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R Z4041 u8 8),(R (R Z7741 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1411,(R (R Z4882 u8 8) u103 103),Z1411,Z1411⟩,⟨(R u76 Z2275 76),(R (R Z5771 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z2995 u124 124),(R (R Z6810 u40 40) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4333,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5176,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2409 109),Z5968,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3266,Z7025,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R (R Z7514 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z4610 u60 60) u124 124),Z1105,Z1105⟩,⟨(R u45 Z1880 45),Z5449,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2660,Z6382,Z2660,Z2660⟩⟩,⟨⟨Z283,Z3829,(R Z7637 u88 88),Z283⟩,⟨Z1322,(R Z4766 u8 8),Z1322,Z1322⟩,⟨Z2175,(R Z5590 u103 103),Z2175,Z2175⟩,⟨Z2845,Z6578,Z2845,Z2845⟩⟩,⟨⟨(R u76 Z498 76),Z4155,(R (R Z7772 u40 40) u104 104),(R u76 Z498 76)⟩,⟨(R u29 Z1483 29),Z5068,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2313 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z6833,Z3041,Z3041⟩⟩,⟨⟨(R Z773 u80 80),Z4371,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5215,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6008,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3319,(R Z7114 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3674,(R (R Z7545 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),(R Z4644 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,(R (R Z5491 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2749,Z6434,Z2749,Z2749⟩⟩,⟨⟨Z299,Z3876,(R (R (R Z7662 u40 40) u88 88) u104 104),Z299⟩,⟨Z1354,(R Z4808 u8 8),Z1354,Z1354⟩,⟨Z2199,(R (R Z5640 u60 60) u124 124),Z2199,Z2199⟩,⟨(R Z2887 u104 104),(R (R Z6622 u40 40) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u76 Z543 76),Z4194,(R (R Z7806 u40 40) u104 104),(R u76 Z543 76)⟩,⟨(R u93 Z1499 93),Z5111,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3158,(R (R Z6861 u40 40) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u20 Z896 20),(R Z4439 u103 103),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1759,Z5246,Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6086,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3403,(R Z7232 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R Z7572 u88 88),(R u65 Z127 65)⟩,⟨Z1173,Z4687,Z1173,Z1173⟩,⟨(R Z2000 u40 40),(R Z5524 u103 103),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2781,(R Z6479 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z349 u103 103),(R Z3991 u8 8),(R Z7681 u88 88),(R Z349 u103 103)⟩,⟨Z1388,(R Z4836 u8 8),Z1388,Z1388⟩,⟨Z2237,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2237,Z2237⟩,⟨Z2952,(R Z6736 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u76 Z600 76),Z4231,Z7839,(R u76 Z600 76)⟩,⟨(R u93 Z1535 93),Z5153,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,Z6965,Z3216,Z3216⟩⟩,⟨⟨Z988,(R Z4483 u103 103),Z988,Z988⟩,⟨Z1815,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R Z6186 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3471,Z7330,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,Z7497,(R u65 Z24 65)⟩,⟨(R u20 Z1009 20),(R (R Z4579 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1859,Z5425,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z6292,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z244,Z3793,Z7614,Z244⟩,⟨(R u29 Z1255 29),Z4731,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5572,Z2156,Z2156⟩,⟨Z2828,Z6543,Z2828,Z2828⟩⟩,⟨⟨Z455,(R Z4046 u8 8),(R (R Z7745 u40 40) u104 104),Z455⟩,⟨(R u96 Z1440 96),(R Z4894 u8 8),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u76 Z2283 76),(R (R Z5783 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3011,Z6815,Z3011,Z3011⟩⟩,⟨⟨Z696,Z4343,Z696,Z696⟩,⟨(R u96 Z1645 96),(R (R Z5180 u60 60) u124 124),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u109 Z2421 109),(R Z5982 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3292,Z7082,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7523 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R Z5473 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2677 u84 84),(R Z6402 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z287,Z3848,(R Z7643 u88 88),Z287⟩,⟨Z1329,(R Z4771 u8 8),Z1329,Z1329⟩,⟨Z2179,(R (R Z5614 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2853,Z6598,Z2853,Z2853⟩⟩,⟨⟨Z502,Z4163,Z7776,Z502⟩,⟨(R u93 Z1487 93),Z5088,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z5813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),(R (R Z6840 u40 40) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u16 (R (R Z802 u8 8) u12 12) 16) u32 32),Z4395,(R (R u16 (R (R Z802 u8 8) u12 12) 16) u32 32),(R (R u16 (R (R Z802 u8 8) u12 12) 16) u32 32)⟩,⟨Z1723,(R Z5227 u103 103),Z1723,Z1723⟩,⟨(R u49 Z2491 49),Z6024,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,(R (R Z7137 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,Z7552,(R u1 Z90 1)⟩,⟨Z1146,Z4652,Z1146,Z1146⟩,⟨Z1969,Z5499,Z1969,Z1969⟩,⟨Z2757,(R Z6450 u88 88),Z2757,Z2757⟩⟩,⟨⟨Z317,Z3880,(R (R (R Z7666 u40 40) u88 88) u104 104),Z317⟩,⟨Z1358,(R Z4812 u8 8),Z1358,Z1358⟩,⟨Z2211,(R (R Z5647 u60 60) u124 124),Z2211,Z2211⟩,⟨(R (R Z2891 u88 88) u104 104),Z6652,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z547 76),Z4202,(R (R Z7810 u40 40) u104 104),(R u76 Z547 76)⟩,⟨(R u29 Z1507 29),Z5121,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3180,Z6870,Z3180,Z3180⟩⟩,⟨⟨(R Z932 u84 84),Z4447,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1763,(R (R Z5255 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z6122 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3430,Z7251,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z139,Z3730,(R Z7576 u88 88),Z139⟩,⟨Z1190,(R (R Z4699 u60 60) u124 124),Z1190,Z1190⟩,⟨Z2083,Z5530,Z2083,Z2083⟩,⟨Z2785,Z6496,Z2785,Z2785⟩⟩,⟨⟨Z380,(R Z4012 u8 8),(R Z7685 u88 88),Z380⟩,⟨Z1393,(R Z4847 u8 8),Z1393,Z1393⟩,⟨Z2241,(R (R Z5695 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2966,Z6793,Z2966,Z2966⟩⟩,⟨⟨(R u76 Z607 76),Z4239,Z7845,(R u76 Z607 76)⟩,⟨(R u29 Z1565 29),Z5159,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2381,Z5865,Z2381,Z2381⟩,⟨Z3233,(R Z6979 u88 88),Z3233,Z3233⟩⟩,⟨⟨(R u20 Z993 20),(R (R Z4502 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1821,Z5294,Z1821,Z1821⟩,⟨(R u113 Z2553 113),(R (R Z6202 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,(R (R Z7354 u40 40) u104 104),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R (R Z7371 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u20 Z998 20),Z4511,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,Z5302,Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6231,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3739,Z7587,(R u76 Z176 76)⟩,⟨(R Z1196 u88 88),(R (R Z4710 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),Z5554,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,Z6508,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4023 u8 8),(R (R Z7707 u40 40) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1401,(R Z4871 u8 8),Z1401,Z1401⟩,⟨Z2253,(R (R Z5705 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2979,Z6800,Z2979,Z2979⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4246,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5165 u103 103),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u45 Z2386 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3245,(R (R Z7009 u40 40) u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R (R Z7504 u40 40) u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R Z4591 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),Z5437,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2614 113),(R Z6356 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3816,Z7622,(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),(R Z4755 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,Z5577,Z2161,Z2161⟩,⟨(R Z2837 u103 103),Z6557,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u76 Z488 76),Z4130,Z7755,(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),(R Z4899 u8 8),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),(R Z5790 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3019,(R (R (R Z6821 u40 40) u88 88) u104 104),Z3019,Z3019⟩⟩,⟨⟨(R Z721 u80 80),Z4356,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u96 (R (R Z1657 u80 80) u88 88) 96),(R (R Z5187 u60 60) u124 124),(R u96 (R (R Z1657 u80 80) u88 88) 96),(R u96 (R (R Z1657 u80 80) u88 88) 96)⟩,⟨(R u16 Z2445 16),Z5992,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u96 Z3300 96),(R Z7095 u88 88),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,Z7537,(R u65 Z63 65)⟩,⟨Z1121,(R Z4634 u103 103),Z1121,Z1121⟩,⟨Z1943,Z5480,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6414,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3857,(R Z7651 u88 88),Z292⟩,⟨Z1341,(R Z4782 u8 8),Z1341,Z1341⟩,⟨Z2186,Z5623,Z2186,Z2186⟩,⟨(R Z2864 u40 40),(R (R Z6610 u40 40) u104 104),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z531,(R (R Z4178 u60 60) u124 124),Z7794,Z531⟩,⟨(R u93 Z1492 93),Z5103,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,Z6849,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4411 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,(R Z5239 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2505 49),(R Z6054 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,Z7168,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7562,(R u1 Z104 1)⟩,⟨Z1155,(R (R Z4664 u60 60) u124 124),Z1155,Z1155⟩,⟨(R Z1974 u104 104),Z5505,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2773,(R (R (R Z6464 u40 40) u88 88) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z329,Z3885,(R Z7671 u88 88),Z329⟩,⟨Z1374,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1374,Z1374⟩,⟨Z2219,(R (R Z5669 u60 60) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2927 113),Z6708,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z4216,Z7818,Z556⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5126,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u45 Z2339 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3198,Z6879,Z3198,Z3198⟩⟩,⟨⟨Z962,(R (R Z4460 u60 60) u124 124),Z962,Z962⟩,⟨Z1789,Z5281,Z1789,Z1789⟩,⟨Z2522,(R (R Z6140 u40 40) u104 104),Z2522,Z2522⟩,⟨Z3456,Z7272,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,Z7393,(R u1 Z15 1)⟩,⟨(R u20 Z1002 20),Z4564,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1840 u40 40),Z5308,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2578 49),(R Z6246 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3761,(R (R Z7605 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1200,Z4718,Z1200,Z1200⟩,⟨Z2138,(R Z5561 u103 103),Z2138,Z2138⟩,⟨Z2807,Z6532,Z2807,Z2807⟩⟩,⟨⟨Z429,(R (R (R Z4038 u8 8) u60 60) u124 124),Z7734,Z429⟩,⟨Z1408,(R (R Z4879 u8 8) u103 103),Z1408,Z1408⟩,⟨Z2270,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2270,Z2270⟩,⟨Z2991,Z6805,Z2991,Z2991⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4322,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1590 93),(R Z5171 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2396 45),Z5954,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3261,(R (R Z7013 u40 40) u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7508 u88 88),(R u65 Z34 65)⟩,⟨Z1091,Z4603,Z1091,Z1091⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨Z2628,(R (R Z6372 u40 40) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z277,Z3824,Z7630,Z277⟩,⟨Z1307,(R (R Z4760 u8 8) u103 103),Z1307,Z1307⟩,⟨Z2166,(R (R Z5584 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2841,(R (R Z6572 u40 40) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z495,Z4136,(R (R Z7769 u40 40) u104 104),Z495⟩,⟨(R u29 Z1474 29),(R Z4903 u8 8),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3024 u60 60),(R Z6826 u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z750,Z4364,Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5191 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,(R (R Z6000 u40 40) u104 104),Z2473,Z2473⟩,⟨(R u96 Z3310 96),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3652,(R (R Z7542 u40 40) u104 104),(R u65 Z67 65)⟩,⟨Z1138,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1138,Z1138⟩,⟨(R Z1948 u40 40),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2731,Z6426,Z2731,Z2731⟩⟩,⟨⟨Z296,Z3873,(R Z7659 u88 88),Z296⟩,⟨Z1348,(R Z4804 u8 8),Z1348,Z1348⟩,⟨Z2191,(R (R (R Z5629 u60 60) u103 103) u124 124),Z2191,Z2191⟩,⟨Z2868,(R (R Z6618 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z539 76),Z4183,(R (R Z7803 u40 40) u104 104),(R u76 Z539 76)⟩,⟨(R u93 Z1496 93),Z5108,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6858 u40 40) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4418,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,Z5243,Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R (R Z6072 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R Z7215 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R Z7567 u88 88),(R u65 Z118 65)⟩,⟨Z1170,(R (R Z4682 u60 60) u124 124),Z1170,Z1170⟩,⟨Z1996,Z5516,Z1996,Z1996⟩,⟨Z2777,(R Z6474 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z340,(R Z3980 u8 8),(R Z7675 u88 88),Z340⟩,⟨Z1383,(R (R Z4830 u8 8) u103 103),Z1383,Z1383⟩,⟨Z2231,(R Z5681 u103 103),Z2231,Z2231⟩,⟨(R u113 Z2939 113),Z6725,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4224 u103 103),Z7823,(R u76 Z594 76)⟩,⟨(R u93 Z1532 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,(R (R Z6951 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R Z984 u84 84),Z4475,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5286 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),Z6156,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7308 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7494,(R u65 Z21 65)⟩,⟨(R u20 Z1006 20),Z4576,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1853,Z5312,Z1853,Z1853⟩,⟨(R u49 Z2589 49),Z6266,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R (R Z7610 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u20 Z1214 20),(R (R Z4726 u60 60) u124 124),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2150,(R (R Z5569 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2818,(R (R Z6538 u40 40) u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R Z4042 u8 8),(R (R Z7742 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1412,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1412,Z1412⟩,⟨(R u76 Z2277 76),(R (R Z5776 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R Z2996 u124 124),Z6811,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1594 93),Z5177,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),Z5974,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3267,Z7032,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,Z7516,(R u1 Z38 1)⟩,⟨Z1107,(R (R Z4611 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u45 Z1885 45),(R (R Z5451 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2666,Z6386,Z2666,Z2666⟩⟩,⟨⟨Z284,Z3830,(R Z7638 u88 88),Z284⟩,⟨Z1323,(R Z4767 u8 8),Z1323,Z1323⟩,⟨Z2176,Z5593,Z2176,Z2176⟩,⟨Z2847,Z6580,Z2847,Z2847⟩⟩,⟨⟨(R u76 Z499 76),Z4156,(R (R Z7773 u40 40) u104 104),(R u76 Z499 76)⟩,⟨(R u93 Z1484 93),Z5069,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2314 109),Z5809,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,Z6834,Z3042,Z3042⟩⟩,⟨⟨(R Z774 u80 80),Z4374,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6012,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3325,(R Z7117 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,Z7546,(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),(R Z4646 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z5494,Z1957,Z1957⟩,⟨Z2750,Z6438,Z2750,Z2750⟩⟩,⟨⟨Z300,Z3877,(R (R (R Z7663 u40 40) u88 88) u104 104),Z300⟩,⟨Z1355,(R Z4809 u8 8),Z1355,Z1355⟩,⟨Z2203,(R (R Z5644 u60 60) u124 124),Z2203,Z2203⟩,⟨(R Z2888 u88 88),(R (R Z6624 u40 40) u104 104),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u76 Z544 76),Z4195,(R (R Z7807 u40 40) u104 104),(R u76 Z544 76)⟩,⟨Z1500,(R (R Z5112 u60 60) u124 124),Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R Z5831 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3169,(R (R Z6862 u40 40) u104 104),Z3169,Z3169⟩⟩,⟨⟨Z926,Z4442,Z926,Z926⟩,⟨Z1760,Z5249,Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6106,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3413,(R Z7235 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R Z7573 u88 88),(R u65 Z128 65)⟩,⟨Z1174,Z4691,Z1174,Z1174⟩,⟨(R Z2001 u40 40),Z5526,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2782,(R Z6486 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R Z350 u103 103),(R Z3992 u8 8),(R Z7682 u88 88),(R Z350 u103 103)⟩,⟨Z1389,(R Z4842 u8 8),Z1389,Z1389⟩,⟨Z2238,Z5689,Z2238,Z2238⟩,⟨Z2956,Z6742,Z2956,Z2956⟩⟩,⟨⟨(R u76 Z601 76),Z4232,Z7840,(R u76 Z601 76)⟩,⟨(R u93 Z1536 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),Z5862,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3228,(R Z6973 u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u20 Z990 20),Z4487,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1817 u103 103),(R Z5290 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2550 113),Z6193,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,(R Z7336 u88 88),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7498,(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4580 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1860,(R (R Z5428 u60 60) u124 124),Z1860,Z1860⟩,⟨(R u113 Z2604 113),Z6350,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3794,Z7615,Z247⟩,⟨(R u29 Z1266 29),Z4732,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2157,Z5573,Z2157,Z2157⟩,⟨Z2831,Z6544,Z2831,Z2831⟩⟩,⟨⟨Z459,(R Z4047 u8 8),(R (R Z7746 u40 40) u104 104),Z459⟩,⟨(R u76 Z1442 76),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2286 76),Z5785,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3012,Z6817,Z3012,Z3012⟩⟩,⟨⟨Z714,Z4346,Z714,Z714⟩,⟨(R u96 (R (R Z1653 u80 80) u88 88) 96),Z5181,(R u96 (R (R Z1653 u80 80) u88 88) 96),(R u96 (R (R Z1653 u80 80) u88 88) 96)⟩,⟨(R u109 Z2424 109),(R Z5984 u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3293,(R Z7083 u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,Z7525,(R u1 Z42 1)⟩,⟨Z1117,Z4619,Z1117,Z1117⟩,⟨Z1924,Z5474,Z1924,Z1924⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6404 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z288,Z3850,(R (R (R Z7644 u40 40) u88 88) u104 104),Z288⟩,⟨Z1330,(R Z4772 u8 8),Z1330,Z1330⟩,⟨Z2182,(R Z5617 u103 103),Z2182,Z2182⟩,⟨Z2855,Z6600,Z2855,Z2855⟩⟩,⟨⟨Z503,Z4164,Z7783,Z503⟩,⟨(R u93 Z1488 93),Z5093,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),Z6841,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32),Z4396,(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32),(R (R u16 (R (R Z803 u8 8) u12 12) 16) u32 32)⟩,⟨Z1729,Z5230,Z1729,Z1729⟩,⟨(R u49 Z2492 49),Z6026,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R (R Z7145 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,Z7554,(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),Z4655,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1970,(R (R Z5500 u60 60) u124 124),Z1970,Z1970⟩,⟨Z2762,(R Z6452 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z320,Z3881,(R Z7667 u88 88),Z320⟩,⟨Z1359,(R Z4814 u8 8),Z1359,Z1359⟩,⟨Z2212,Z5648,Z2212,Z2212⟩,⟨(R (R Z2892 u88 88) u104 104),Z6658,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z548 76),Z4203,(R (R Z7811 u40 40) u104 104),(R u76 Z548 76)⟩,⟨(R u29 Z1508 29),Z5122,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),Z5839,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3181,Z6871,Z3181,Z3181⟩⟩,⟨⟨(R Z933 u84 84),Z4451,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1765,Z5256,Z1765,Z1765⟩,⟨(R u113 Z2517 113),Z6126,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,(R (R Z7257 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7577 u88 88),Z141⟩,⟨Z1192,(R (R Z4700 u60 60) u124 124),Z1192,Z1192⟩,⟨(R u45 Z2084 45),Z5544,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,Z6498,Z2786,Z2786⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4015 u8 8),(R Z7686 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1394,(R Z4861 u8 8),Z1394,Z1394⟩,⟨Z2242,Z5697,Z2242,Z2242⟩,⟨(R Z2969 u60 60),(R Z6794 u88 88),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4240,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1566 29),Z5160,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,(R (R Z5866 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3234,(R (R Z6984 u40 40) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z4503 u60 60) u124 124),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1822,(R (R Z5295 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2554 113),(R (R Z6204 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,(R (R Z7362 u40 40) u104 104),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,Z7377,(R u1 Z8 1)⟩,⟨(R u20 Z999 20),Z4555,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,(R (R Z5304 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2575,Z6232,Z2575,Z2575⟩⟩,⟨⟨(R u76 Z178 76),Z3756,Z7594,(R u76 Z178 76)⟩,⟨(R Z1197 u88 88),(R (R Z4711 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5556 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6510,Z2802,Z2802⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4024 u8 8),(R (R Z7710 u40 40) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1402,(R Z4872 u8 8),Z1402,Z1402⟩,⟨(R Z2264 u12 12),(R (R Z5706 u60 60) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2982,Z6801,Z2982,Z2982⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4247,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5166 u103 103),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u45 Z2393 45),Z5871,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3258,(R (R Z7010 u40 40) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7505 u88 88),(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R Z4592 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,Z5438,Z1868,Z1868⟩,⟨(R u113 Z2615 113),Z6358,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3817,Z7627,(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),(R Z4756 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2162,(R (R Z5578 u60 60) u124 124),Z2162,Z2162⟩,⟨(R Z2838 u103 103),Z6566,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4131,Z7756,(R u76 Z489 76)⟩,⟨(R u29 Z1471 29),(R Z4900 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3021 u60 60),(R Z6822 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z722,(R (R Z4358 u60 60) u124 124),Z722,Z722⟩,⟨(R u96 (R (R Z1658 u80 80) u88 88) 96),Z5188,(R u96 (R (R Z1658 u80 80) u88 88) 96),(R u96 (R (R Z1658 u80 80) u88 88) 96)⟩,⟨(R u16 Z2454 16),Z5994,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3304,(R (R Z7099 u40 40) u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R (R Z7539 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z1127,(R Z4635 u103 103),Z1127,Z1127⟩,⟨(R Z1945 u40 40),(R Z5481 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z6418 u40 40) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3861,(R (R (R Z7652 u40 40) u88 88) u104 104),Z293⟩,⟨Z1343,(R Z4783 u8 8),Z1343,Z1343⟩,⟨Z2187,(R Z5626 u103 103),Z2187,Z2187⟩,⟨(R Z2865 u40 40),(R (R Z6612 u40 40) u104 104),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z532,(R (R Z4179 u60 60) u124 124),(R (R Z7797 u40 40) u104 104),Z532⟩,⟨(R u93 Z1493 93),Z5105,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2323 109),(R Z5821 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6852,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4412 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,Z5240,Z1751,Z1751⟩,⟨(R u113 Z2506 113),Z6058,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,Z7564,(R u65 Z115 65)⟩,⟨Z1158,Z4667,Z1158,Z1158⟩,⟨Z1975,(R (R Z5506 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2774,(R Z6466 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z331,Z3886,(R Z7672 u88 88),Z331⟩,⟨Z1380,(R Z4824 u8 8),Z1380,Z1380⟩,⟨Z2220,Z5674,Z2220,Z2220⟩,⟨(R u113 Z2928 113),Z6712,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z4219,Z7819,Z557⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5131,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2356 109),(R (R Z5850 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3205,Z6881,Z3205,Z3205⟩⟩,⟨⟨Z979,Z4462,Z979,Z979⟩,⟨Z1791,(R (R Z5282 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u49 Z2523 49),Z6142,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3458,Z7280,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7489 u88 88),(R u1 Z18 1)⟩,⟨(R u20 Z1003 20),Z4566,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1847,Z5309,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6258,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3762,(R (R Z7606 u40 40) u104 104),(R Z190 u84 84)⟩,⟨(R u20 Z1202 20),(R (R Z4722 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2139,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2139,Z2139⟩,⟨Z2809,Z6534,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4039 u8 8) u60 60) u124 124),Z7735,(R u65 Z434 65)⟩,⟨Z1409,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z1409,Z1409⟩,⟨(R u76 Z2272 76),(R Z5767 u103 103),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z2993 u124 124),(R Z6806 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4323,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),Z5172,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2397 45),Z5958,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3263,(R (R Z7015 u40 40) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7509 u88 88),Z35⟩,⟨Z1095,Z4607,Z1095,Z1095⟩,⟨(R u45 Z1873 45),Z5442,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u20 Z2647 20),Z6378,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z281,Z3826,Z7631,Z281⟩,⟨Z1315,(R Z4764 u8 8),Z1315,Z1315⟩,⟨Z2170,(R (R Z5585 u60 60) u124 124),Z2170,Z2170⟩,⟨Z2842,Z6574,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z496 76),Z4139,(R (R Z7770 u40 40) u104 104),(R u76 Z496 76)⟩,⟨(R u29 Z1475 29),Z5066,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2310 45),Z5806,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3025,(R Z6828 u88 88),Z3025,Z3025⟩⟩,⟨⟨(R Z771 u80 80),Z4367,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5209,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6004,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨(R Z3311 u124 124),(R Z7111 u88 88),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3671,(R (R Z7543 u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1139,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1139,Z1139⟩,⟨Z1949,Z5488,Z1949,Z1949⟩,⟨Z2734,Z6428,Z2734,Z2734⟩⟩,⟨⟨Z297,Z3874,(R (R (R Z7660 u40 40) u88 88) u104 104),Z297⟩,⟨Z1349,(R (R Z4805 u8 8) u103 103),Z1349,Z1349⟩,⟨Z2197,(R Z5630 u103 103),Z2197,Z2197⟩,⟨Z2871,(R (R Z6620 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z541 76),Z4184,(R (R Z7804 u40 40) u104 104),(R u76 Z541 76)⟩,⟨(R u93 Z1497 93),Z5109,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),(R Z5827 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6859 u40 40) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z883,Z4422,Z883,Z883⟩,⟨Z1755,(R (R Z5244 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z6078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7224,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R (R (R Z7570 u40 40) u88 88) u104 104),(R u65 Z125 65)⟩,⟨Z1171,(R (R Z4683 u60 60) u124 124),Z1171,Z1171⟩,⟨(R Z1998 u40 40),(R (R Z5518 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2778,(R Z6477 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z343,(R Z3983 u8 8),(R Z7677 u88 88),Z343⟩,⟨Z1384,(R Z4834 u8 8),Z1384,Z1384⟩,⟨Z2235,(R Z5682 u103 103),Z2235,Z2235⟩,⟨Z2942,Z6734,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z595 76),Z4227,Z7833,(R u76 Z595 76)⟩,⟨(R u93 Z1533 93),Z5136,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),Z5859,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,Z6956,Z3209,Z3209⟩⟩,⟨⟨(R Z985 u84 84),Z4476,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5287 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6162,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R (R Z7312 u40 40) u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7495,(R u65 Z22 65)⟩,⟨(R u20 Z1007 20),(R (R Z4577 u60 60) u124 124),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1854,Z5422,Z1854,Z1854⟩,⟨(R u49 Z2591 49),Z6278,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R (R Z7611 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R Z4727 u60 60) u124 124),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨Z2151,Z5570,Z2151,Z2151⟩,⟨Z2820,(R (R Z6540 u40 40) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),(R Z4043 u8 8),(R (R Z7743 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1413,(R Z4887 u8 8),Z1413,Z1413⟩,⟨Z2279,Z5779,Z2279,Z2279⟩,⟨(R Z2998 u124 124),Z6812,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨(R u93 Z1595 93),Z5178,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2412 109),Z5978,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3272,Z7066,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7517,(R u1 Z39 1)⟩,⟨Z1108,(R (R Z4612 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u109 Z1905 109),Z5453,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2675 u124 124),Z6394,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z285,Z3843,(R Z7640 u88 88),Z285⟩,⟨Z1327,(R Z4769 u8 8),Z1327,Z1327⟩,⟨Z2177,(R (R Z5595 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2849,Z6586,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z500 76),(R Z4159 u103 103),(R (R Z7774 u40 40) u104 104),(R u76 Z500 76)⟩,⟨(R u93 Z1485 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2315 109),Z5810,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z6838,Z3043,Z3043⟩⟩,⟨⟨Z776,Z4384,Z776,Z776⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6016,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3326,Z7124,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3677,Z7549,Z87⟩,⟨(R Z1144 u88 88),(R Z4647 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1967,(R (R Z5496 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2754,Z6442,Z2754,Z2754⟩⟩,⟨⟨Z314,Z3878,(R (R (R Z7664 u40 40) u88 88) u104 104),Z314⟩,⟨Z1356,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1356,Z1356⟩,⟨Z2209,Z5645,Z2209,Z2209⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6628 u40 40) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z545 76),Z4196,(R (R Z7808 u40 40) u104 104),(R u76 Z545 76)⟩,⟨(R u29 Z1505 29),Z5115,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3176,Z6863,Z3176,Z3176⟩⟩,⟨⟨(R Z930 u84 84),Z4444,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1761,Z5252,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3422,(R Z7237 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R Z7574 u88 88),(R u65 Z129 65)⟩,⟨Z1186,(R (R Z4697 u60 60) u124 124),Z1186,Z1186⟩,⟨(R Z2002 u40 40),Z5527,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2783,(R Z6492 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R Z351 u103 103),(R Z3994 u8 8),(R Z7683 u88 88),(R Z351 u103 103)⟩,⟨Z1390,(R Z4845 u8 8),Z1390,Z1390⟩,⟨Z2239,(R (R Z5690 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2964,Z6744,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z605 76),Z4234,Z7841,(R u76 Z605 76)⟩,⟨Z1553,(R Z5157 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3229,(R (R (R Z6974 u40 40) u88 88) u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u20 Z991 20),Z4495,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1818,(R Z5291 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2551 113),Z6194,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R Z7341 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7499,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4583,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,Z5434,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6351,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3799,Z7617,Z256⟩,⟨(R u29 Z1267 29),(R Z4751 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2158,(R (R Z5574 u60 60) u124 124),Z2158,Z2158⟩,⟨(R Z2834 u103 103),Z6546,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z478,(R Z4048 u8 8),(R (R Z7747 u40 40) u104 104),Z478⟩,⟨(R u96 (R u76 Z1445 76) 96),(R Z4896 u8 8),(R u96 (R u76 Z1445 76) 96),(R u96 (R u76 Z1445 76) 96)⟩,⟨(R Z2289 u124 124),(R (R Z5786 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3016,(R Z6818 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R Z718 u80 80),Z4347,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u96 (R Z1654 u88 88) 96),Z5182,(R u96 (R Z1654 u88 88) 96),(R u96 (R Z1654 u88 88) 96)⟩,⟨(R Z2433 u103 103),Z5986,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u96 Z3294 96),(R (R Z7087 u40 40) u104 104),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,Z7528,(R u1 Z44 1)⟩,⟨Z1118,Z4620,Z1118,Z1118⟩,⟨Z1930,Z5475,Z1930,Z1930⟩,⟨(R (R Z2679 u84 84) u124 124),Z6406,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z289,Z3852,(R Z7645 u88 88),Z289⟩,⟨Z1332,(R Z4777 u8 8),Z1332,Z1332⟩,⟨Z2183,Z5620,Z2183,Z2183⟩,⟨Z2858,(R (R Z6604 u40 40) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z510,Z4167,Z7784,Z510⟩,⟨(R u93 Z1489 93),Z5095,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2319 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),Z6842,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4399,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1730,(R (R Z5232 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2496 49),Z6028,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,(R (R Z7146 u40 40) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z7556,(R u1 Z92 1)⟩,⟨Z1148,Z4659,Z1148,Z1148⟩,⟨(R Z1971 u104 104),Z5501,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2764,(R Z6454 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z321 u8 8),Z3882,(R Z7668 u88 88),(R Z321 u8 8)⟩,⟨Z1360,(R (R Z4818 u8 8) u103 103),Z1360,Z1360⟩,⟨Z2213,(R (R Z5650 u60 60) u124 124),Z2213,Z2213⟩,⟨Z2893,Z6672,Z2893,Z2893⟩⟩,⟨⟨Z550,Z4204,(R (R Z7813 u40 40) u104 104),Z550⟩,⟨(R u29 Z1509 29),Z5123,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3182,Z6873,Z3182,Z3182⟩⟩,⟨⟨Z934,Z4454,Z934,Z934⟩,⟨Z1770,(R (R Z5274 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6131,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,(R (R Z7265 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3735,(R (R Z7580 u40 40) u104 104),(R (R Z163 u8 8) u12 12)⟩,⟨Z1193,Z4703,Z1193,Z1193⟩,⟨Z2107,Z5546,Z2107,Z2107⟩,⟨Z2787,Z6500,Z2787,Z2787⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4016 u8 8),(R (R Z7689 u40 40) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1395,(R Z4864 u8 8),Z1395,Z1395⟩,⟨Z2243,(R (R Z5699 u60 60) u124 124),Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z6795,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4242 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3235,(R (R Z6993 u40 40) u104 104),Z3235,Z3235⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4504 u60 60) u124 124),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1826,Z5296,Z1826,Z1826⟩,⟨(R u113 Z2555 113),Z6210,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3530,Z7364,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3540,Z7386,(R u1 Z11 1)⟩,⟨(R u20 Z1000 20),Z4556,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1834,Z5306,Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6238,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z3758,Z7598,Z180⟩,⟨(R Z1198 u88 88),(R (R Z4712 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,(R Z5559 u103 103),Z2133,Z2133⟩,⟨Z2804,Z6512,Z2804,Z2804⟩⟩,⟨⟨Z406,(R Z4035 u8 8),Z7718,Z406⟩,⟨Z1406,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1406,Z1406⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z5758 u60 60) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2989,Z6803,Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4248,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5168 u103 103),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u45 Z2394 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3259,(R (R Z7011 u40 40) u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7506 u88 88),(R u65 Z31 65)⟩,⟨(R u93 Z1082 93),Z4595,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),Z5439,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2616 113),Z6362,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,Z3821,Z7628,Z275⟩,⟨(R u93 Z1299 93),(R Z4758 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2164,Z5580,Z2164,Z2164⟩,⟨(R Z2839 u103 103),Z6568,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z491,Z4132,Z7757,Z491⟩,⟨(R u29 Z1472 29),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2302 45),(R (R Z5799 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3022 u60 60),(R Z6823 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z724,(R (R Z4359 u60 60) u124 124),Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5189,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2456 u40 40),Z5996,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨(R u96 Z3305 96),Z7100,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7540 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1128,(R Z4636 u103 103),Z1128,Z1128⟩,⟨(R Z1946 u40 40),(R Z5482 u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2719 113),(R (R Z6420 u40 40) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z294,Z3866,(R Z7653 u88 88),Z294⟩,⟨Z1344,(R Z4800 u8 8),Z1344,Z1344⟩,⟨Z2188,(R Z5627 u103 103),Z2188,Z2188⟩,⟨(R Z2866 u40 40),(R (R Z6614 u40 40) u104 104),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4180 u60 60) u124 124),(R (R Z7799 u40 40) u104 104),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),Z5106,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2324 109),(R Z5823 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u40 40) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4415,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,Z5241,Z1752,Z1752⟩,⟨(R u113 Z2507 113),Z6062,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3353,(R Z7203 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7565,(R u65 Z116 65)⟩,⟨Z1167,Z4668,Z1167,Z1167⟩,⟨(R Z1976 u104 104),(R (R Z5507 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2775,(R Z6470 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z332,(R Z3978 u8 8),(R Z7673 u88 88),Z332⟩,⟨Z1381,(R Z4825 u8 8),Z1381,Z1381⟩,⟨Z2223,Z5675,Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6718,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z4220,Z7820,Z564⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5132,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2357 109),(R (R Z5851 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,Z6882,Z3206,Z3206⟩⟩,⟨⟨Z980,Z4463,Z980,Z980⟩,⟨Z1799,Z5283,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z6146,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7288,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,Z7490,(R u65 Z19 65)⟩,⟨(R u20 Z1004 20),Z4567,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1848,(R (R Z5310 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2586 49),(R (R Z6262 u40 40) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R (R Z7608 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1205,(R (R Z4723 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2140,(R Z5564 u103 103),Z2140,Z2140⟩,⟨Z2815,Z6535,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4040 u8 8) u60 60) u124 124),Z7737,(R u65 Z440 65)⟩,⟨Z1410,(R (R Z4881 u8 8) u103 103),Z1410,Z1410⟩,⟨Z2273,Z5768,Z2273,Z2273⟩,⟨(R Z2994 u124 124),Z6807,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4332,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1592 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),Z5960,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3264,Z7016,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7511 u88 88),(R u1 Z36 1)⟩,⟨Z1099,Z4608,Z1099,Z1099⟩,⟨(R u45 Z1879 45),Z5448,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2649 u60 60),Z6380,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z282,Z3827,(R (R (R Z7635 u40 40) u88 88) u104 104),Z282⟩,⟨Z1316,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1316,Z1316⟩,⟨Z2174,Z5589,Z2174,Z2174⟩,⟨Z2844,Z6576,Z2844,Z2844⟩⟩,⟨⟨(R u76 Z497 76),Z4151,(R (R Z7771 u40 40) u104 104),(R u76 Z497 76)⟩,⟨(R u29 Z1477 29),Z5067,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2312 45),Z5807,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3037,(R (R Z6831 u40 40) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R Z772 u80 80),Z4368,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5213,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),Z6006,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,(R Z7112 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,(R (R Z7544 u40 40) u104 104),(R u65 Z69 65)⟩,⟨Z1140,(R Z4643 u103 103),Z1140,Z1140⟩,⟨(R Z1950 u40 40),Z5490,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2748,Z6430,Z2748,Z2748⟩⟩,⟨⟨Z298,Z3875,(R (R (R Z7661 u40 40) u88 88) u104 104),Z298⟩,⟨Z1353,(R Z4806 u8 8),Z1353,Z1353⟩,⟨Z2198,(R (R Z5635 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2877,(R (R Z6621 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u76 Z542 76),Z4187,(R (R Z7805 u40 40) u104 104),(R u76 Z542 76)⟩,⟨(R u93 Z1498 93),Z5110,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,(R Z5828 u103 103),Z2329,Z2329⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6860 u40 40) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z894 20),Z4432,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1756,Z5245,Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6082,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,(R Z7229 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R Z7571 u88 88),(R u65 Z126 65)⟩,⟨Z1172,(R (R Z4684 u60 60) u124 124),Z1172,Z1172⟩,⟨(R Z1999 u40 40),Z5522,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2780,(R Z6478 u88 88),Z2780,Z2780⟩⟩,⟨⟨(R Z348 u103 103),(R Z3984 u8 8),(R Z7678 u88 88),(R Z348 u103 103)⟩,⟨Z1385,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1385,Z1385⟩,⟨Z2236,(R Z5683 u103 103),Z2236,Z2236⟩,⟨Z2946,Z6735,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z599 76),Z4228,Z7836,(R u76 Z599 76)⟩,⟨(R u93 Z1534 93),Z5137,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R Z6959 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z986 u84 84),Z4479,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5288 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2532 49),Z6182,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3469,(R Z7320 u88 88),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,Z7496,(R u65 Z23 65)⟩,⟨(R u20 Z1008 20),(R (R Z4578 u60 60) u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1858,Z5424,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z6286,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,Z7612,(R u65 Z233 65)⟩,⟨Z1254,(R (R Z4728 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2152,Z5571,Z2152,Z2152⟩,⟨Z2822,Z6542,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z452 65),(R Z4044 u8 8),(R (R Z7744 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u20 Z1415 20),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u76 Z2281 76),(R (R Z5780 u60 60) u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z2999,Z6813,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z682 16),(R Z4340 u103 103),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u96 Z1639 96),Z5179,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u109 Z2420 109),Z5980,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3278,Z7067,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z7521,(R u1 Z40 1)⟩,⟨Z1111,Z4615,Z1111,Z1111⟩,⟨(R u109 Z1906 109),(R (R Z5470 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6400,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z286,Z3847,(R Z7642 u88 88),Z286⟩,⟨Z1328,(R Z4770 u8 8),Z1328,Z1328⟩,⟨Z2178,Z5596,Z2178,Z2178⟩,⟨Z2851,Z6594,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z501 76),(R Z4160 u103 103),(R (R Z7775 u40 40) u104 104),(R u76 Z501 76)⟩,⟨(R u93 Z1486 93),Z5071,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z781 16),Z4387,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1712,Z5221,Z1712,Z1712⟩,⟨(R u49 Z2490 49),Z6020,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3331,Z7133,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7551,Z88⟩,⟨(R Z1145 u88 88),(R Z4648 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1968,Z5498,Z1968,Z1968⟩,⟨Z2756,Z6448,Z2756,Z2756⟩⟩,⟨⟨Z315,Z3879,(R (R (R Z7665 u40 40) u88 88) u104 104),Z315⟩,⟨Z1357,(R Z4811 u8 8),Z1357,Z1357⟩,⟨Z2210,Z5646,Z2210,Z2210⟩,⟨(R (R Z2890 u88 88) u104 104),Z6630,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z546 76),Z4200,(R (R Z7809 u40 40) u104 104),(R u76 Z546 76)⟩,⟨(R u29 Z1506 29),Z5120,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3179,Z6868,Z3179,Z3179⟩⟩,⟨⟨(R Z931 u84 84),Z4446,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6119,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R (R Z7249 u40 40) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R Z7575 u88 88),(R u65 Z130 65)⟩,⟨Z1187,(R (R Z4698 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2003,(R (R Z5529 u60 60) u124 124),Z2003,Z2003⟩,⟨Z2784,Z6494,Z2784,Z2784⟩⟩,⟨⟨(R Z352 u103 103),(R Z3999 u8 8),(R Z7684 u88 88),(R Z352 u103 103)⟩,⟨Z1391,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1391,Z1391⟩,⟨Z2240,Z5694,Z2240,Z2240⟩,⟨Z2965,(R (R Z6771 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z606 76),Z4235,Z7842,(R u76 Z606 76)⟩,⟨(R u29 Z1564 29),Z5158,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2365 109),Z5864,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3232,(R Z6976 u88 88),Z3232,Z3232⟩⟩,⟨⟨(R u20 Z992 20),Z4498,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1820,Z5292,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6195,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,(R Z7342 u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,Z7500,(R u65 Z27 65)⟩,⟨(R u29 Z1057 29),Z4584,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1865 u104 104),(R Z5435 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2612 113),(R Z6354 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z264,Z3810,Z7618,Z264⟩,⟨(R u93 Z1281 93),(R Z4753 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5575,Z2159,Z2159⟩,⟨Z2835,Z6548,Z2835,Z2835⟩⟩,⟨⟨(R Z481 u12 12),Z4123,Z7748,(R Z481 u12 12)⟩,⟨(R u96 (R u76 Z1451 76) 96),(R Z4897 u8 8),(R u96 (R u76 Z1451 76) 96),(R u96 (R u76 Z1451 76) 96)⟩,⟨(R u45 Z2297 45),(R (R Z5787 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3017,(R Z6819 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R Z719 u80 80),Z4350,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u96 (R Z1655 u80 80) 96),(R (R Z5184 u60 60) u124 124),(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨Z2435,Z5988,Z2435,Z2435⟩,⟨Z3298,Z7089,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7531 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1119,(R Z4623 u103 103),Z1119,Z1119⟩,⟨Z1931,Z5476,Z1931,Z1931⟩,⟨(R (R Z2680 u84 84) u124 124),Z6410,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z290,Z3854,(R Z7646 u88 88),Z290⟩,⟨Z1333,(R Z4780 u8 8),Z1333,Z1333⟩,⟨Z2184,Z5621,Z2184,Z2184⟩,⟨(R Z2861 u40 40),(R (R Z6606 u40 40) u104 104),(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z512,Z4175,Z7785,Z512⟩,⟨(R u93 Z1490 93),Z5096,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2320 109),Z5816,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3049 u124 124),Z6844,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5233,Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z6046,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,(R (R Z7148 u40 40) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3688,Z7558,(R u1 Z101 1)⟩,⟨Z1151,(R (R Z4662 u60 60) u124 124),Z1151,Z1151⟩,⟨(R Z1972 u104 104),Z5502,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2769,(R Z6458 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z323 u8 8),Z3883,(R Z7669 u88 88),(R Z323 u8 8)⟩,⟨Z1369,(R Z4819 u8 8),Z1369,Z1369⟩,⟨Z2215,(R (R Z5651 u60 60) u124 124),Z2215,Z2215⟩,⟨(R u49 Z2895 49),Z6694,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4207,(R (R Z7814 u40 40) u104 104),Z551⟩,⟨(R u29 Z1510 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,Z6875,Z3183,Z3183⟩⟩,⟨⟨Z936,(R (R Z4458 u60 60) u124 124),Z936,Z936⟩,⟨Z1787,Z5278,Z1787,Z1787⟩,⟨(R u113 Z2519 113),Z6134,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,(R (R Z7266 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3737,Z7582,(R u76 Z172 76)⟩,⟨Z1194,Z4707,Z1194,Z1194⟩,⟨(R u109 Z2110 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2795,(R (R Z6502 u40 40) u104 104),Z2795,Z2795⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4018 u8 8) u103 103),(R (R Z7697 u40 40) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1396,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1396,Z1396⟩,⟨Z2244,Z5701,Z2244,Z2244⟩,⟨(R Z2972 u60 60),(R (R Z6798 u40 40) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z4243 u60 60) u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1568 29),Z5163,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2384 45),Z5868,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3237,(R (R Z7001 u40 40) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u20 Z996 20),Z4507,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1827,(R (R Z5300 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2556 113),Z6218,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z7367,Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34088 ok34088)
