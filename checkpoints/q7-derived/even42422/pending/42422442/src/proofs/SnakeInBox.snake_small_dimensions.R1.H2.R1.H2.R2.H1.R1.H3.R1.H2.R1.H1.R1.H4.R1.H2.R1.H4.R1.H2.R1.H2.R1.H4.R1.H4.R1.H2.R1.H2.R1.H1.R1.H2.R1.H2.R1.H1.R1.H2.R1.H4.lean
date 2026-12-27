import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s33386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 9297978747454954586128) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 105565330604086) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1098975073886666784) (lf 7852597349) (lf 7852597349))) (node (node (lf 1400971) (lf 1008913528579162128) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 7527091320773662916632) (lf 103915728511117) (lf 103915728511117)) (node (lf 936859236700815496) (lf 117661971955796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 1153035864822644772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 11543273516) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 900805692616146972) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085524113) (lf 8560081958509419560968) (lf 123709085524113) (lf 123709085524113)) (node (lf 1024123) (lf 8560226106682844512324) (lf 1024123) (lf 1024123))) (node (node (lf 10330428900450345582600) (lf 1335374) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526425) (lf 9297969756748374245422) (lf 12953526425) (lf 12953526425)) (node (lf 778267) (lf 9003056020057410568204) (lf 778267) (lf 778267)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 116557896908816) (lf 12416589989) (lf 12416589989)) (node (lf 117111747289221) (lf 7896107289032050409536) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1098986069003108384) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 878307490654584856) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049810471) (lf 9298059816646293913624) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 135248185573408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577896691) (lf 9076734924254977064998) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 963869287243235380) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852433477) (lf 9076680864566774104072) (lf 7852433477) (lf 7852433477)) (node (lf 17249001711) (lf 9076861042636729712710) (lf 17249001711) (lf 17249001711))) (node (node (lf 85837127663781805736280076) (lf 15033172035) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575917) (lf 963865983540903982) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 6493992585651732906004) (lf 8389369885) (lf 8389369885)) (lf 3506477))) (node (node (node (lf 11074183301) (lf 3277173) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 85772107743256) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 9298167925027583557696) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 140753058463776) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 1134996726496591896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 9298122867041077215256) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510062301325) (lf 9076428662987640897544) (lf 121510062301325) (lf 121510062301325)) (node (lf 112434676543674628493180980) (lf 8707755012281399296048) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136316053) (lf 954868679756505152) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512781245968695334) (lf 8264952087519248678956) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1761367) (lf 666609712812425228) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 53330676293657) (lf 7822104113566684741648) (lf 53330676293657) (lf 53330676293657)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 6510338129) (lf 7674737328758622568468) (lf 6510338129) (lf 6510338129)) (lf 3178809))) (node (node (node (lf 84122371432581) (lf 878285499884830736) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 783709903281045528) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259970569) (lf 116561923440716) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 9002803831672416895012) (lf 15772246187) (lf 15772246187))) (node (node (lf 26940249612297) (lf 10940022812) (lf 26940249612297) (lf 26940249612297)) (node (lf 3691405331) (lf 8264952078723155656732) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879407095882) (lf 1062924286098145288) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16577880247) (lf 1153029269094957112) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429905049) (lf 1135017065582231619) (lf 14429905049) (lf 14429905049)) (node (lf 4362543159) (lf 1008900880974069804) (lf 4362543159) (lf 4362543159)) (node (lf 712729) (lf 7674584201973245181964) (lf 712729) (lf 712729)) (lf 3408145)) (node (node (lf 10773348927599370608674) (lf 94567664025616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197728441) (lf 112162266251316) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925349) (lf 140748494503968) (lf 1925349) (lf 1925349)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 8265006115321614434320) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943860034904130) (lf 8265060179407863906358) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 891813885987192864) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957888523) (lf 1134996725959720976) (lf 24740957888523) (lf 24740957888523)) (node (lf 130303739076749) (lf 100065759117336) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 6789194543922755797030) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220755) (lf 864786796906020910) (lf 1220755) (lf 1220755)) (node (lf 93091568025198314593337364) (lf 918820091125661724) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329702032) (lf 9076590792574226530312) (lf 123159329702032) (lf 123159329702032)) (node (lf 14020088513050138345532) (lf 1153035866970128452) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094446217) (lf 1008922877850550356) (lf 101715094446217) (lf 101715094446217)) (node (lf 499739) (lf 100067235512366) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 1153055654421626892) (lf 1728715) (lf 1728715)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 9298167898639304491024) (lf 15637717129) (lf 15637717129)) (node (lf 8412670170696942895236) (lf 7896125303430559924288) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 1044943972181000224) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 918841536568459288) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702695) (lf 112160387203096) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939107644646129676) (lf 936849882931986459) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880243) (lf 7231952435987167510576) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371454885892) (lf 1135006073083625524) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759972) (lf 6715398563727063498796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 8707754990291166740488) (lf 134704470319301) (lf 134704470319301)) (node (lf 2015470) (lf 9076861048134287851600) (lf 2015470) (lf 2015470))) (node (node (lf 120956816359564) (lf 16912769148) (lf 120956816359564) (lf 120956816359564)) (node (lf 4094074909) (lf 7896161322331974303790) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1153011674492731412) (lf 15101304989) (lf 15101304989)) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3187075) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 6715389545532692463640) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 8265096218100487585864) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1108016358136594464) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582788) (lf 810737553593761820) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106114751783085) (lf 7895981168451274506268) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 7231790284410349322248) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104664461493) (lf 1153030368069730352) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 1008913531800387648) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639143) (lf 100067101294636) (lf 12416639143) (lf 12416639143)) (node (lf 135804116164807) (lf 747674506507845644) (lf 135804116164807) (lf 135804116164807)) (lf 3514795)) (node (node (lf 10625756967207516209176) (lf 9297843639466133225488) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592311) (lf 7822284277342989189172) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474257) (lf 9076897043945958047764) (lf 141302345474257) (lf 141302345474257)) (lf 3440955))) (node (node (node (lf 110511187370117) (lf 810737552788455440) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651620) (lf 95667712540696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028745) (lf 123158993305676) (lf 7047028745) (lf 7047028745)) (node (lf 68726792478765) (lf 8707691955289546227748) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10035244966473436856328) (lf 783720904101576748) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12282388627) (lf 7896026204447548293148) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 6493992579054663139336) (lf 53331750412365) (lf 53331750412365)) (node (lf 1112522164304265398) (lf 8781587028970692018232) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117659959230610) (lf 963882476215304259) (lf 117659959230610) (lf 117659959230610)) (node (lf 3825639449) (lf 116559775957036) (lf 3825639449) (lf 3825639449)) (node (lf 696393) (lf 7305703363693911605260) (lf 696393) (lf 696393)) (lf 3195157)) (node (node (lf 12148121765) (lf 7084360451406527102992) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620096901296) (lf 12080234548) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925351) (lf 936839987327189024) (lf 1925351) (lf 1925351)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 7822320286348798918672) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943859833552900) (lf 1135007169977630774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1071957873766367264) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 783715955561054232) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 7822284261949826400280) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 792710508485935116) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1153018272770555942) (lf 1957999) (lf 1957999))) (node (node (lf 1728659) (lf 11678277678) (lf 1728659) (lf 1728659)) (node (lf 99517816152213) (lf 954848888547295260) (lf 99517816152213) (lf 99517816152213)) (node (lf 102158438002440724053245970) (lf 7674674271766769500168) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141304224653533) (lf 1153052359644790852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221195) (lf 1135023665269669972) (lf 221195) (lf 221195)) (node (lf 417835) (lf 105564793733166) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 828743699054985236) (lf 6510321741) (lf 6510321741)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 15637880969) (lf 6641530511643681980440) (lf 15637880969) (lf 15637880969)) (node (lf 98531217785703672605851654) (lf 12885540928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 1044949469739221024) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293082253) (lf 954870333587488792) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 10201186328) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082829) (lf 630578716770140168) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566579) (lf 9002839867066505691184) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108257235091) (lf 963870381587324982) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7822203208151649861676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 8781587002582412951560) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304224555201) (lf 9076870070726705397868) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 18143888220177) (lf 6346364587667236257808) (lf 18143888220177) (lf 18143888220177)) (node (lf 8389107741) (lf 117659421818926) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 9002803822876323872788) (lf 16980353229) (lf 16980353229)) (lf 3375413))) (node (node (node (lf 13745036271621) (lf 3416479) (lf 13745036271621) (lf 13745036271621)) (node (lf 15771984011) (lf 7822194189957278826520) (lf 15771984011) (lf 15771984011)) (node (lf 7047028807) (lf 117661166649416) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 6494001601647080685604) (lf 15638241481) (lf 15638241481))) (node (node (lf 11678122122) (lf 918820090991370268) (lf 11678122122) (lf 11678122122)) (node (lf 106114751783057) (lf 6715398554930970476572) (lf 106114751783057) (lf 106114751783057)) (node (lf 8707800064226900869260) (lf 9002677715489687502856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135041812513849524) (lf 9076843016143592292400) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7822230218758660702340) (lf 1135012670153392192) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577388723) (lf 9298023798844391161900) (lf 16577388723) (lf 16577388723)) (node (lf 135254360342726) (lf 891789696731185164) (lf 135254360342726) (lf 135254360342726)) (lf 3211529)) (node (node (lf 352291) (lf 7084252365015470014480) (lf 352291) (lf 352291)) (node (lf 35737953509409) (lf 900818886755680308) (lf 35737953509409) (lf 35737953509409)) (node (lf 17181712592) (lf 828752495148040224) (lf 17181712592) (lf 17181712592)) (lf 3350935))) (node (node (node (lf 13490069641) (lf 900799095143686160) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 7379508360984463310872) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035271) (lf 14227767374) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429720636300764741676) (lf 1153029267752779812) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731940489) (lf 864785690951942188) (lf 9731940489) (lf 9731940489)) (node (lf 31339638579237) (lf 7527136358968959959068) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750412305) (lf 1153011673687425032) (lf 53331750412305) (lf 53331750412305)) (node (lf 974953) (lf 9076861034940148318264) (lf 974953) (lf 974953))) (node (node (lf 2214797333) (lf 13691543628) (lf 2214797333) (lf 2214797333)) (node (lf 12416639157) (lf 123156845821996) (lf 12416639157) (lf 12416639157)) (node (lf 794649) (lf 7674674273965792755724) (lf 794649) (lf 794649)) (lf 3424537)) (node (node (lf 15369412773) (lf 7822230214356251344912) (lf 15369412773) (lf 15369412773)) (node (lf 565315) (lf 116560312827956) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1107976775717404704) (lf 1990891) (lf 1990891)) (lf 3293511)))) (node (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 9298059812248247402512) (lf 15637815463) (lf 15637815463)) (node (lf 125908377215173) (lf 117659958689846) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 891820483057057824) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 819744752580083736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 9298023787849274884120) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 107756703186971) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 7674728331454972461094) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 918833290969448500) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 8265096193911231774748) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 8560172030501967134728) (lf 16309215443) (lf 16309215443)) (node (lf 1153060609204256956) (lf 9002947965552190685254) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 33537319477261) (lf 1135024764781297750) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466539) (lf 9298059828740921819182) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1062930883167911956) (lf 8389369941) (lf 8389369941)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3342701) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279761125512) (lf 702645109988229144) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117661167575234) (lf 9298113881832055013440) (lf 117661167575234) (lf 117661167575234)) (node (lf 16577798375) (lf 1107999865461932064) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093893) (lf 1008913529116033048) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189365777) (lf 116558433779736) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510062301381) (lf 7674476113383164837896) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566517) (lf 9002893910262034235440) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339658901) (lf 918839888039215168) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508519) (lf 7379508371979579588652) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 9076861008551869251592) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195139)) (node (node (lf 53328528777233) (lf 7084234350616960499728) (lf 53328528777233) (lf 53328528777233)) (node (lf 16980123837) (lf 7084369478396991160372) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 9002839851673342902292) (lf 6510338135) (lf 6510338135)) (lf 3359031))) (node (node (node (lf 9740205138888510980100) (lf 3539325) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 9297933715856727310360) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 13690847308) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 7305703376888051138596) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 963859940924637212) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460881) (lf 9297942725255005323292) (lf 12953460881) (lf 12953460881)) (node (lf 44535523139655) (lf 882780298318970888) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896951) (lf 9076897059339120836656) (lf 7986896951) (lf 7986896951))) (node (node (lf 12282175635) (lf 13423108168) (lf 12282175635) (lf 12282175635)) (node (lf 35737953558581) (lf 9298059827641410191404) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510272585) (lf 1098955282677235724) (lf 6510272585) (lf 6510272585)) (lf 3326217)) (node (node (lf 1466531) (lf 7822122127965194256400) (lf 1466531) (lf 1466531)) (node (lf 11806208975238779502624) (lf 9298059832039456702516) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 827427) (lf 1044925280483049504) (lf 827427) (lf 827427)) (lf 3473729))) (node (node (node (lf 9814001136677395988491) (lf 954842291477438480) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 130303739125925) (lf 8264952076524132401176) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 15033172046) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 8707800041680603316260) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940553) (lf 954857684640227372) (lf 14026940553) (lf 14026940553)) (node (lf 64324987412501) (lf 8265006121918684200988) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396644407632502292552) (lf 6789194527430081380360) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 7852597305) (lf 8560181070686570725444) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338296188937) (lf 116553870327875) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416639129) (lf 7379508373079091216430) (lf 12416639129) (lf 12416639129)) (node (lf 1007709) (lf 7674737324360576057356) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 1368103) (lf 7379517363785671557136) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 123157382692916) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 891809487940616224) (lf 1990819) (lf 1990819)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 7379562399781945344016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 109963377180726) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1107982273275625504) (lf 7047258181) (lf 7047258181))) (node (node (lf 1663115) (lf 10939924496) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 7822239225953552613400) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044945627757707400) (lf 123159530176596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127393965) (lf 9003074047650059616292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3422724115) (lf 1135001675037114412) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 8265042150715703230492) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329734856) (lf 8707655911099364409352) (lf 123159329734856) (lf 123159329734856)) (node (lf 2072701) (lf 8707800059272789360708) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 639043) (lf 10268876937) (lf 10268876937)) (node (lf 864792845495992472) (lf 819750794927980590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 9003074034455920082956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244321))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 15637815461) (lf 9298113855443775946768) (lf 15637815461) (lf 15637815461)) (node (lf 8412670172896167502018) (lf 8265042170506912530496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1107993268392067104) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 900803493190197272) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142112670088899674150) (lf 7822338305145354944536) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 100344237589254090412032012) (lf 828759092217905179) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662547) (lf 1153035864956862502) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 1008905283517022260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 123155772080156) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704818709) (lf 1153029265873731592) (lf 5704818709) (lf 5704818709)) (node (lf 17181884654) (lf 8707908152260916215888) (lf 17181884654) (lf 17181884654))) (node (node (lf 85837127663780156267462668) (lf 15033983072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 1008901980485697582) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045)) (lf 3359023))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 3020251147) (lf 9297861658262689251352) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453701) (lf 138551351017536) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 1099008059235991584) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 1134990677303123992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369129474381430800) (lf 123155503644696) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 130306155323533) (lf 1152998479547695112) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104664576213) (lf 8781541988576371720240) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516339626117) (lf 963875884313002048) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544570728486) (lf 98967589650476) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5839151175) (lf 8707529812508821061644) (lf 5839151175) (lf 5839151175)) (lf 3416479)) (node (node (lf 53330676293649) (lf 7895891089861657165840) (lf 53330676293649) (lf 53330676293649)) (node (lf 16980091053) (lf 8264961099116549947444) (lf 16980091053) (lf 16980091053)) (node (lf 6510338081) (lf 8707800032884510294036) (lf 6510338081) (lf 6510338081)) (lf 3277113))) (node (node (node (lf 9731907717) (lf 734172510832263184) (lf 9731907717) (lf 9731907717)) (node (lf 33538124849165) (lf 7822203197156533583896) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047094345) (lf 9298113888429124780108) (lf 7047094345) (lf 7047094345)) (node (lf 1071986469458493610) (lf 9076590807967389319204) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44532435656713) (lf 10469531676) (lf 44532435656713) (lf 44532435656713)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407095878) (lf 1098953083653980168) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 16577781975) (lf 7674737348549831868472) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499283) (lf 112163272900684) (lf 1499283) (lf 1499283)) (node (lf 3825655833) (lf 11543363628) (lf 3825655833) (lf 3825655833)) (node (lf 6510256201) (lf 8707601870102859120652) (lf 6510256201) (lf 6510256201)) (lf 3457297)) (node (node (lf 10773348923200854310916) (lf 783705505234534416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197728433) (lf 9298077846437966217268) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990885) (lf 792724797103849504) (lf 1990885) (lf 1990885)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 105562780467216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 936849882931986464) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 734172511369134104) (lf 42333143932939) (lf 42333143932939)) (node (lf 130304812884109) (lf 7379562404179991855128) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231115) (lf 9298167937122211463254) (lf 5302231115) (lf 5302231115)) (node (lf 1135037413930401964) (lf 7305703377987562766374) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013707411) (lf 954858784151855150) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7896125283639350624284) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008921229187940496) (lf 1153018270757289992) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 114852565098911132447113276) (lf 1153049061109858372) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 101165338624136) (lf 14228414548) (lf 101165338624136) (lf 101165338624136)) (node (lf 1007677) (lf 9297978763947629002798) (lf 1007677) (lf 1007677)) (node (lf 14765670602) (lf 738671705165398036) (lf 14765670602) (lf 14765670602)) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 138548129792016) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1062958370958917664) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 107212584894488) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040468655) (lf 9298077831044803428376) (lf 16040468655) (lf 16040468655)) (node (lf 100344827939109294114897932) (lf 936849885817864248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16309182643) (lf 7305739412282139934768) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 864791194952532022) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 7379481350381815316524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 9002902895471056437256) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249050849) (lf 1153055658985029712) (lf 17249050849) (lf 17249050849))) (node (node (lf 120958896808084) (lf 16912449603) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389107765) (lf 8265096203806836424750) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 9002758786880050085908) (lf 14832804045) (lf 14832804045)) (lf 3211569))) (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 7084324427007554584600) (lf 15772000427) (lf 15772000427)) (node (lf 5436416071) (lf 116561655005256) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1108019656671526944) (lf 1908841) (lf 1908841))) (node (node (lf 1187979) (lf 819744752848519196) (lf 1187979) (lf 1187979)) (node (lf 97318524526737) (lf 8264916049926136627228) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306960629901) (lf 7305577260705321746440) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664330421) (lf 8707800048277673082928) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6641530511650192507012) (lf 12886237248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 7896071249239915102252) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 792710503452639244) (lf 14430134471) (lf 14430134471)) (lf 3547567)) (node (node (lf 10625756967207516176400) (lf 6346382602065745772560) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 4362592303) (lf 8265006135112823734324) (lf 4362592303) (lf 4362592303)) (node (lf 15101296848) (lf 1153055654958497812) (lf 15101296848) (lf 15101296848)) (lf 3473723))) (node (node (node (lf 13490004101) (lf 819744752043212816) (lf 13490004101) (lf 13490004101)) (node (lf 90673421184014633310388236) (lf 9297942723055982067736) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 9298167931624653324364) (lf 114912455614661) (lf 114912455614661)) (node (lf 68726792429613) (lf 1153022670682914852) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10035389090457605734408) (lf 810742501865848876) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 44535523155985) (lf 7231862342004387381256) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986913385) (lf 9002947957855609290808) (lf 7986913385) (lf 7986913385))) (node (node (lf 1253401) (lf 963882483530252364) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 9298113870836938735660) (lf 4362543129) (lf 4362543129)) (node (lf 696345) (lf 7674638245168773726220) (lf 696345) (lf 696345)) (lf 3277077)) (node (node (lf 11611185285) (lf 7379508356586416799760) (lf 11611185285) (lf 11611185285)) (node (lf 140750441906360) (lf 1135006070466002996) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990887) (lf 1044926379994693664) (lf 1990887) (lf 1990887)) (lf 3211591)))) (node (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 7896107262643771342864) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 8265096208204882935862) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1098979471933243424) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 783709902542848024) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 7896071238244798824472) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 882786895388696596) (lf 15772246155) (lf 15772246155)) (node (lf 61030076637231) (lf 7674674288259443916838) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14161436819) (lf 819754099167117364) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 1008892084881047580) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150867) (lf 8707691939896383438856) (lf 14430150867) (lf 14430150867)) (node (lf 141304224653501) (lf 8560226107782356140102) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1286173) (lf 1135023667417153620) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 7527172397661583638574) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389402717) (lf 882786895388737556) (lf 8389402717) (lf 8389402717)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 828759099600830600) (lf 6715317487938654404632) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 7896161332227578953792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1062963868517138464) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479126669) (lf 963853888912908312) (lf 112710479126669) (lf 112710479126669)) (node (lf 1071953480082866342) (lf 1134990677303214104) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 130305886871749) (lf 6493884492663606050824) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679221) (lf 1153022671488221232) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626131) (lf 1008906383028650038) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8264925065921484406828) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 9002947931467330224136) (lf 134704470204565) (lf 134704470204565)) (node (lf 141304157438144) (lf 9076897092324469669996) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 35736342732825) (lf 6420151563962208682000) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 9076590799171296296980) (lf 14832738461) (lf 14832738461)) (lf 3391797))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 7895981166252251250712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528713) (lf 123158724870216) (lf 4899528713) (lf 4899528713)) (node (lf 128108541542600) (lf 7674593222366639472676) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 954852741669879836) (lf 1187857) (lf 1187857)) (node (lf 12953460909) (lf 7895990175650529263644) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132620) (lf 738665108095631368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1103514964915290292) (lf 9003074054247129382960) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230220957683957892) (lf 918844288233209928) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16577388711) (lf 7896107278036934131756) (lf 16577388711) (lf 16577388711)) (node (lf 6510272597) (lf 936825693675978764) (lf 6510272597) (lf 6510272597)) (lf 3227913)) (node (node (lf 1351843) (lf 7379400270195359711248) (lf 1351843) (lf 1351843)) (node (lf 96716463925156082222497824) (lf 7822320306140008218676) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 843877) (lf 882795691481792544) (lf 843877) (lf 843877)) (lf 3375425))) (node (node (node (lf 13490135177) (lf 918813493921603600) (lf 13490135177) (lf 13490135177)) (node (lf 97318390292621) (lf 7527082313574408159256) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 1135023662652096590) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845393964) (lf 7674737337554715590692) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 11879456909) (lf 900814494413422636) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 864776895597117468) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 6494001586253917896712) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986815033) (lf 1153051259327840312) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 13690830915) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717107974297) (lf 9298167914032467279916) (lf 101717107974297) (lf 101717107974297)) (node (lf 598041) (lf 8707691942095406694412) (lf 598041) (lf 598041)) (lf 3375389)) (node (node (lf 99517413499013) (lf 8264952072126085890064) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 9298113875234985246772) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 140748628738080) (lf 1925315) (lf 1925315)) (lf 3342663)))) (node (node (node (node (lf 873787397950750852) (lf 3375457) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12416508041) (lf 112159850332176) (lf 12416508041) (lf 12416508041)) (node (lf 117111478853765) (lf 123157516910646) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 936856480001851424) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000833945388945089052676) (lf 819738699561877528) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941189349415) (lf 900803493592891416) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388872717) (lf 134148203479067) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 7674737338654227218470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46731190542357) (lf 918841538447507508) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859493557) (lf 116558702215196) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 8707745983091911983112) (lf 14430134419) (lf 14430134419)) (node (lf 1153060609204125884) (lf 9076734941847163109446) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85835946946058649289785356) (lf 1135024762163740739) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12617924778) (lf 7896125293534955274286) (lf 12617924778) (lf 12617924778)) (node (lf 6241820701) (lf 1098959680723746836) (lf 6241820701) (lf 6241820701)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230536) (lf 7822122132363240767512) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 126457260597442) (lf 8265105220901695832128) (lf 126457260597442) (lf 126457260597442)) (node (lf 15638257863) (lf 140751447654432) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 10939990040) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622097) (lf 9298113859841822457880) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306155323589) (lf 8559919828922833928200) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564533) (lf 9076680886557006659632) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525703317) (lf 918839882200670272) (lf 117108525703317) (lf 117108525703317)) (node (lf 11437260579666835947558) (lf 7527082324569524437036) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1098995421161226388) (lf 1153051256106614792) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3219847)) (node (node (lf 53330676293661) (lf 7379382255796850196496) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 7305793440084505690132) (lf 6510338127) (lf 6510338127)) (lf 3408183))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964941) (lf 6715398552731947221016) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 1135019264605536332) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 7674638258362913259556) (lf 15906726059) (lf 15906726059))) (node (node (lf 26940249612301) (lf 963856087936163868) (lf 26940249612301) (lf 26940249612301)) (node (lf 864788446912544912) (lf 7084360458003596869660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 61028331806791) (lf 891787497707929608) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986798647) (lf 1153055656837546032) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429659283) (lf 13422362691) (lf 14429659283) (lf 14429659283)) (node (lf 31339772813337) (lf 7896125292435443646508) (lf 31339772813337) (lf 31339772813337)) (node (lf 794711) (lf 1107962482066194444) (lf 794711) (lf 794711)) (lf 3457291)) (node (node (lf 1351717) (lf 8264843985735028801552) (lf 1351717) (lf 1351717)) (node (lf 11806208975238511067168) (lf 918833285265195060) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 876647) (lf 1062939679260966944) (lf 876647) (lf 876647)) (lf 3506497))) (node (node (node (lf 1155211) (lf 954870333050617872) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 98966247473176) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595131529) (lf 1135030259721961550) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 8781587017975575740452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14027202705) (lf 963864884029186092) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 105563585773596) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 7231916385199915925512) (lf 123709085556937) (lf 123709085556937)) (node (lf 958521) (lf 8707755023276515573828) (lf 958521) (lf 958521))) (node (node (lf 2214797321) (lf 116561319460942) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 7896017207143898185774) (lf 12953526453) (lf 12953526453)) (node (lf 761883) (lf 8707754992490189996044) (lf 761883) (lf 761883)) (lf 3490077)) (node (node (lf 30239724199943) (lf 7527091316375616405520) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 9298167918430513791028) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 936845484885409824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490125))))) (node (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 12282355879) (lf 864770298527350800) (lf 12282355879) (lf 12282355879)) (node (lf 42336097181701) (lf 918834384776822838) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 140749299908640) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624500363) (lf 9664225296) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 7896026202248525037592) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747592) (lf 9298167936022699835476) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1135037413930598604) (lf 9076861023945032040484) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570207763) (lf 810743601377476654) (lf 5570207763) (lf 5570207763)) (node (lf 93089501971846011145191444) (lf 109961632350236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912656949392) (lf 8781442887394336833544) (lf 114912656949392) (lf 114912656949392)) (node (lf 14020088513050675347516) (lf 8781587035567761784900) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416393365) (lf 1597518) (lf 12416393365) (lf 12416393365)) (node (lf 516157) (lf 7896026214343152943150) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 9076861010750892507148) (lf 1810643) (lf 1810643)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 117657408552976) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 109964048269376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 140750642249760) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 918823944382414872) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328850567662002218) (lf 7896125281440327368728) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 100344827885064449117683724) (lf 828759096714264624) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443662515) (lf 9003074048749571244070) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980732527781374738436) (lf 1008913530995081268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 9298167905236374257692) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433429) (lf 7674737322161552801800) (lf 7852433429) (lf 7852433429)) (node (lf 2097398) (lf 8781713142954398154832) (lf 2097398) (lf 2097398))) (node (node (lf 103914386137229) (lf 1135030262339436640) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 11677581358) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 8707601874500905631764) (lf 15101305037) (lf 15101305037)) (lf 3408175))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 7181017131) (lf 6420241640352802766872) (lf 7181017131) (lf 7181017131)) (node (lf 4899528773) (lf 112163608428616) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 1108015258624950304) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 774708756574732316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369129474381414416) (lf 9298167903037351002136) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130306960629957) (lf 666607513789169672) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104664576181) (lf 9002902917461288992816) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108525670533) (lf 963875879145463872) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639155) (lf 7896026213243641315372) (lf 12416639155) (lf 12416639155)) (node (lf 6376054855) (lf 9002677717688710758412) (lf 6376054855) (lf 6376054855)) (lf 3449251)) (node (node (lf 10625612834976674545680) (lf 8264825971336519286800) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 16980091037) (lf 100067638165556) (lf 16980091037) (lf 16980091037)) (node (lf 6510223393) (lf 9003074038853966594068) (lf 6510223393) (lf 6510223393)) (lf 3359035))) (node (node (node (lf 110510650499205) (lf 774708755769425936) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 7895990173451506008088) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416009) (lf 8265105227498765598796) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 1153018272636338212) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398537) (lf 13087506460) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170899) (lf 9297969746852769595420) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 1107960283042938888) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 9002902921859335503928) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761427) (lf 954875276826345539) (lf 1761427) (lf 1761427)) (node (lf 35737953542169) (lf 7896161321232462676012) (lf 35737953542169) (lf 35737953542169)) (node (lf 794709) (lf 9002749775282748817420) (lf 794709) (lf 794709)) (lf 3490067)) (node (node (lf 10773348927598900822020) (lf 95667175669776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197695665) (lf 954862082686828596) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876163) (lf 828753594659684384) (lf 1876163) (lf 1876163)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 9298023783451228373008) (lf 11879637157) (lf 11879637157)) (node (lf 97926681079912863791333380) (lf 954863182198456374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1044936275599491104) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 774708756306296856) (lf 15944059559941) (lf 15944059559941)) (node (lf 6936768500368374268044) (lf 7527136356769936703512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214667) (lf 138552827412566) (lf 5302214667) (lf 5302214667)) (node (lf 9298226494919463764140) (lf 9002803832771928522790) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 1008901984982138926) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 8265060165114212745244) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 7231952413996934955016) (lf 5839167571) (lf 5839167571)) (node (lf 141304224719085) (lf 9076861041537218084932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 237595) (lf 14227767363) (lf 237595) (lf 237595)) (node (lf 516147) (lf 7896071250339426730030) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 747678904554356756) (lf 1810525) (lf 1810525)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 15637881009) (lf 6346382606463792283672) (lf 15637881009) (lf 15637881009)) (node (lf 1630279) (lf 954868679756595264) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1098987168514752544) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 954852741401444376) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 954846689524039704) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 1108015258624950299) (lf 114912724082885) (lf 114912724082885)) (node (lf 1108019665060905138) (lf 7674674293757002055728) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 86321931657363) (lf 100066497511478) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 7527055302971760164908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 8560226073697495678984) (lf 134704470319253) (lf 134704470319253)) (node (lf 17249050817) (lf 9076861061328427384936) (lf 17249050817) (lf 17249050817))) (node (node (lf 120958896808076) (lf 16913031292) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094009373) (lf 116559910174766) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 7305703368091958116372) (lf 16980353237) (lf 16980353237)) (lf 3244337))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 7379472332187444281368) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 9298113886230101524552) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621353597059760200) (lf 140753863868448) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1433745) (lf 864780749122306076) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 94568469331996) (lf 12953460911) (lf 12953460911)) (node (lf 8707854109071898132676) (lf 7674512142180183867400) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135041812513980628) (lf 9002947953457562779696) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822122132367603810436) (lf 12885450816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16577405111) (lf 8265006130714777223212) (lf 16577405111) (lf 16577405111)) (node (lf 16577650899) (lf 828739301008474124) (lf 16577650899) (lf 16577650899)) (lf 3383707)) (node (node (lf 303139) (lf 6420169578360718196752) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 105565196386356) (lf 4228309039) (lf 4228309039)) (node (lf 17181712604) (lf 747687700647411744) (lf 17181712604) (lf 17181712604)) (lf 3506491))) (node (node (node (lf 10268844169) (lf 864780748316999696) (lf 10268844169) (lf 10268844169)) (node (lf 90673421238059478307651596) (lf 6715425574329711493144) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 138552156323916) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 7305793448880598712356) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090458612408332) (lf 819749701120606252) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8929043885775664726162) (lf 100066027552796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 7305649318299359805448) (lf 53331750412361) (lf 53331750412361)) (node (lf 974965) (lf 9076734934150581715000) (lf 974965) (lf 974965))) (node (node (lf 18143619751945) (lf 1008918477656555596) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511056563710617616408) (lf 8265105209906579554348) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794697) (lf 9002803818478277361676) (lf 794697) (lf 794697)) (lf 3293461)) (node (node (lf 15369347237) (lf 7527082309176361648144) (lf 15369347237) (lf 15369347237)) (node (lf 140750441906352) (lf 7896161325630509187124) (lf 140750441906352) (lf 140750441906352)) (node (lf 1892547) (lf 1062940778772611104) (lf 1892547) (lf 1892547)) (lf 3227975)))) (node (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 8265042144118633463824) (lf 12416589991) (lf 12416589991)) (node (lf 125907840344261) (lf 116560447045686) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1107986671322202144) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 810737553325326360) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 8265006119719660945432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 101158828113947) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1648378493627318318) (lf 9002839861568947552294) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 10469621788) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309199059) (lf 7305793433487435923464) (lf 16309199059) (lf 16309199059)) (node (lf 139104664527037) (lf 8707800060372300988486) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143888187405) (lf 1008923975214694486) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548467) (lf 900815588220796974) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 936830091722489876) (lf 6510321693) (lf 6510321693)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3178861) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432230564) (lf 7084252369413516525592) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 127008023060679) (lf 8265096213702441074752) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1071971067906097184) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552868493) (lf 963877532842246168) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 7896161310237346398232) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 6789032397843495747592) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566565) (lf 7305793455477668479024) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108525670547) (lf 12215148598) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 1153035862943596552) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 1153055660864077932) (lf 3162371) (lf 3162371))) (node (node (lf 53328528777241) (lf 6641512492847125954576) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559213) (lf 9298167915131978907694) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 1153018271562596372) (lf 16980353181) (lf 16980353181)) (lf 3424565))) (node (node (node (lf 9739988966106397196292) (lf 3473789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 138551887888456) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 6789194542823244169252) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143082815497) (lf 954848888547205148) (lf 18143082815497) (lf 18143082815497)) (node (lf 11879686289) (lf 8264925057125391384604) (lf 11879686289) (lf 11879686289)) (node (lf 8707854107422429315212) (lf 792708304429383688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135041811574325428) (lf 9076861030542101807152) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822230220957885309060) (lf 109964249645128) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986675685277862) (lf 8265042159511796252716) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 712789) (lf 1044912086343483404) (lf 712789) (lf 712789)) (lf 3260681)) (node (node (lf 1368227) (lf 7526974222785304559632) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 7896107282434980642868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876645) (lf 891802890870751264) (lf 876645) (lf 876645)) (lf 3408193))) (node (node (node (lf 900803498022609028) (lf 918841536031588368) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577771) (lf 810731501045317656) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1008923970718318670) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944442740780) (lf 8707755005684329529380) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14026940557) (lf 94568939372588) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 7822284264148849655836) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 7231871349203642138632) (lf 53331750395921) (lf 53331750395921)) (node (lf 974905) (lf 1153055657374416952) (lf 974905) (lf 974905))) (node (node (lf 1677893641) (lf 1135019267223158860) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 138550008840236) (lf 12953526455) (lf 12953526455)) (node (lf 12691792315561036808216) (lf 9002839847275296391180) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3391773)) (node (node (lf 125906229502117) (lf 98965710602256) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 828759092217905184) (lf 1925283) (lf 1925283)) (lf 3375437)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 15637880999) (lf 9664315408) (lf 15637880999) (lf 15637880999)) (node (lf 125907571875973) (lf 9298167919530025418806) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 1044942872669356064) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 864780748853870616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637904994343) (lf 7896107267041817853976) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162573) (lf 134148673929248) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990771) (lf 8707800042780114944038) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 954862087988478004) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 9298113862040845713436) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 8781532959386884407304) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060608667254972) (lf 1153035867104346182) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 85837127537679366701088780) (lf 15033172003) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 8265060175009817395246) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1107966880112705556) (lf 8389369933) (lf 8389369933)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432214152) (lf 7895909108658213191704) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575462789314) (lf 117660629778496) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1099005860212703264) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 8265105198911463276568) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724033677) (lf 8707493781512778776584) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852433461) (lf 7674737344151785357360) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190661) (lf 105564055650368) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 810742496161595436) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002017000365523092) (lf 9076897037348888281096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293443)) (node (node (lf 35736342700049) (lf 7526956208386795044880) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058205) (lf 819754093462863924) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 7674728321559367811092) (lf 6376054863) (lf 6376054863)) (lf 3424567))) (node (node (node (lf 9740205143287027277830) (lf 734170311808974864) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 7084333434206809341976) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 7896161338824648720460) (lf 7047028805) (lf 7047028805)) (node (lf 16040943819) (lf 8560081973902582349860) (lf 16040943819) (lf 16040943819))) (node (node (lf 44532435656717) (lf 1008895937198424092) (lf 44532435656717) (lf 44532435656717)) (node (lf 1466419) (lf 7527082315773431414812) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720623686) (lf 936823494652723208) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 7986667575) (lf 7305793459875714990136) (lf 7986667575) (lf 7986667575))) (node (node (lf 1499289) (lf 13423370312) (lf 1499289) (lf 1499289)) (node (lf 3825655861) (lf 8265060173910305767468) (lf 3825655861) (lf 3825655861)) (node (lf 6510272537) (lf 140746883858444) (lf 6510272537) (lf 6510272537)) (lf 3490059)) (node (node (lf 29140078338053) (lf 85771570872336) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806208974138999439392) (lf 7896125296833490157620) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 106994141370981130044981282) (lf 1098968476816801824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881))) (node (node (node (lf 11476770955) (lf 963849490866397200) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 9297969744653746339864) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 16912449614) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 9002947946860493013028) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114910844559501) (lf 1008900885470511148) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339638464533) (lf 9298023790048298139676) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 7305703361494888349704) (lf 114912724066449) (lf 114912724066449)) (node (lf 860217) (lf 9002902928456405270596) (lf 860217) (lf 860217))) (node (node (lf 3825475609) (lf 117653516173379) (lf 3825475609) (lf 3825475609)) (node (lf 106115288703129) (lf 8264952088618760306734) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 8707800028486463782924) (lf 778315) (lf 778315)) (lf 3522845)) (node (node (lf 56628540203047) (lf 8264961079325340647440) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 138550545711156) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1044931877552914464) (lf 1876069) (lf 1876069)) (lf 3539277))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503581351) (lf 7822284257551779889168) (lf 15503581351) (lf 15503581351)) (node (lf 55531042086981) (lf 7896125297933001785398) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 882806686598234144) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 13087408144) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 8264961083723387158552) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249731208) (lf 138552693194836) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1135037413930598572) (lf 1153055656032239652) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10109185075051814354963) (lf 819750800632234030) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 93091568025198314593337380) (lf 9298059818845317169180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734800) (lf 9002803816279254106120) (lf 123159329734800) (lf 123159329734800)) (node (lf 14020088513050675216444) (lf 9002947964452679057476) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12416393353) (lf 963886874261880899) (lf 12416393353) (lf 12416393353)) (node (lf 499755) (lf 8264961095818015064110) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1153051256375050252) (lf 1810635) (lf 1810635)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 15637880997) (lf 123154966773776) (lf 15637880997) (lf 15637880997)) (node (lf 8412634141899923931268) (lf 918839882334961728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 936857579513495584) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 918817891968114712) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702699) (lf 8265060162915189489688) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114947084) (lf 140749299908635) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880275) (lf 9076861025044543668262) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840614172431630340) (lf 12080930868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 138548935098396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 8560181037701221892104) (lf 64327135043605) (lf 64327135043605)) (node (lf 2097390) (lf 9003074071839315427408) (lf 2097390) (lf 2097390))) (node (node (lf 103364630315148) (lf 1135030264486920288) (lf 103364630315148) (lf 103364630315148)) (node (lf 4094074925) (lf 1135002771931119662) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 9002749779680795328532) (lf 16980386013) (lf 16980386013)) (lf 3457327))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 6641602569237720039448) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 13422411848) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 140753326932000) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 783715955829489692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 138548666662936) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 6789068426640514777096) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461525) (lf 9076689893756261417008) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136348821) (lf 1008911880586788928) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669491) (lf 8264961094718503436332) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 738667307118886924) (lf 7986667591) (lf 7986667591)) (lf 3482023)) (node (node (lf 10625756950164750401552) (lf 83572547584016) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9298023808193998979228) (lf 9297978767246163886132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12986944728738600452128) (lf 9076861015148939018260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391803))) (node (node (node (lf 10268778629) (lf 774698305241579536) (lf 10268778629) (lf 10268778629)) (node (lf 90671650296583557193433100) (lf 8264925054926368129048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874249) (lf 117661435084876) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478797) (lf 7674674287159932289060) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44533509529617) (lf 1134996726765027356) (lf 44533509529617) (lf 44533509529617)) (node (lf 16308936883) (lf 7084369465202851627036) (lf 16308936883) (lf 16308936883)) (node (lf 44535523156041) (lf 140746615422984) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577650871) (lf 8707800052675719594040) (lf 16577650871) (lf 16577650871))) (node (node (lf 1761463) (lf 954875284275494988) (lf 1761463) (lf 1761463)) (node (lf 4362543157) (lf 8265096202707324796972) (lf 4362543157) (lf 4362543157)) (node (lf 6510256153) (lf 6789194529629104635916) (lf 6510256153) (lf 6510256153)) (lf 3522835)) (node (node (lf 88255274414894044026257412) (lf 9297942718657935556624) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115490054320) (lf 1008905279020580916) (lf 106115490054320) (lf 106115490054320)) (node (lf 1876131) (lf 891803990382395424) (lf 1876131) (lf 1876131)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 7527172381168909221904) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115941660810297348) (lf 12214452278) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1062950674377408544) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740152582149) (lf 774702703288090648) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488486564) (lf 864774696573861912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 138553498501216) (lf 15772262603) (lf 15772262603)) (node (lf 1135037413527748780) (lf 9076590809066900946982) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1466515) (lf 1008913530592428078) (lf 1466515) (lf 1466515)) (node (lf 134702591025331) (lf 112160655638556) (lf 134702591025331) (lf 134702591025331)) (node (lf 5704933395) (lf 7305739390291907379208) (lf 5704933395) (lf 5704933395)) (node (lf 141304224719069) (lf 1153051260133146692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 221203) (lf 14228676692) (lf 221203) (lf 221203)) (node (lf 516139) (lf 8265006131814288850990) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 792714901499150356) (lf 6510321749) (lf 6510321749)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 15637815433) (lf 6420169582758764707864) (lf 15637815433) (lf 15637815433)) (node (lf 47834058006599) (lf 963875879145553984) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1107994367903711264) (lf 7449927719) (lf 7449927719))) (node (node (lf 112709673787525) (lf 954846689523949592) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 963853888912998424) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323595) (lf 1108015258960576620) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007157) (lf 8707691961886615994416) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 954863182198366262) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 783720898397323308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 8707800026287440527368) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248821441) (lf 9003083094431732973676) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282651824268) (lf 5756068777307456864272) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 8389107757) (lf 8265105211006091182126) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 8707655917696434176020) (lf 14832803997) (lf 14832803997)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 774702704026288152) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 8265105225299742343240) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257865) (lf 140753998102560) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433739) (lf 918823944650850332) (lf 1433739) (lf 1433739)) (node (lf 11879702673) (lf 9297933718055750565916) (lf 11879702673) (lf 11879702673)) (node (lf 8117504253868195217548) (lf 8707529810309797806088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135041812513980596) (lf 1153035865627951152) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957885309074) (lf 13087801408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968418983) (lf 105564659515436) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577650887) (lf 882782497342226444) (lf 16577650887) (lf 16577650887)) (lf 3178761)) (node (node (lf 319523) (lf 6641530507245635469328) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 140752589652176) (lf 792723697592205344) (lf 140752589652176) (lf 140752589652176)) (lf 3522875))) (node (node (node (lf 110511187435657) (lf 864770297789153296) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 7084360455804573614104) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 963886874261880910) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788191944845590604) (lf 7674728330355460833316) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10035389090458612408328) (lf 864785697394393132) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1482805) (lf 7379562406379015110684) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 7674584199774221926408) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986913337) (lf 1153035866164822072) (lf 7986913337) (lf 7986913337))) (node (node (lf 31338296188949) (lf 1008918479804039244) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115288719541) (lf 117659287601196) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510157849) (lf 9076590794773249785868) (lf 6510157849) (lf 6510157849)) (lf 3326229)) (node (node (lf 12148056197) (lf 810727102998806544) (lf 12148056197) (lf 12148056197)) (node (lf 140750441873584) (lf 8265096207105371308084) (lf 140750441873584) (lf 140750441873584)) (node (lf 1892515) (lf 1098969576328445984) (lf 1892515) (lf 1892515)) (lf 3260743)))) (node (node (node (node (lf 1335443) (lf 3539291) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 109960827043856) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 8265105215404137693238) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 140749836845088) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932933) (lf 810731500307120152) (lf 42333143932933) (lf 42333143932933)) (node (lf 8707709976289488437388) (lf 105563317338136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 101163324604448) (lf 1679437) (lf 1679437)) (node (lf 16040943791) (lf 7305793449980110340134) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 900818892459933748) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 1134992876326469660) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 7674728314962298044424) (lf 14295916691) (lf 14295916691)) (node (lf 1153060609204256988) (lf 8781587036667273412678) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129505521685) (lf 14362001475) (lf 51129505521685) (lf 51129505521685)) (node (lf 1548459) (lf 109962840309806) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1044916484389994516) (lf 6241820749) (lf 6241820749)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3244397) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 7379400274593406222360) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1035945575462789314) (lf 116561118134336) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 1098992666072973344) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 1008895936929988632) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 7305541231908302716936) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566549) (lf 7674728336952530599984) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321931657349) (lf 1135007172595253302) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638441930791) (lf 9297942734051098345516) (lf 34638441930791) (lf 34638441930791)) (node (lf 990909030104334484) (lf 9003074032256896827400) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 1153056760375722092) (lf 3187075) (lf 3187075))) (node (node (lf 35736342732817) (lf 6715299469142098378768) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953559197) (lf 138550143057966) (lf 12953559197) (lf 12953559197)) (node (lf 9298167940976408625308) (lf 8707691946493453205524) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3506485))) (node (node (node (lf 79791760533807327459983364) (lf 3506557) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 94568200896536) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 954875276826361932) (lf 5436416069) (lf 5436416069)) (node (lf 16040960235) (lf 7231916400593078714404) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 954870333855924252) (lf 26939175837705) (lf 26939175837705)) (node (lf 106114751766673) (lf 95667980976156) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898083468) (lf 828737101985218568) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1153051258790969392) (lf 2023543) (lf 2023543))) (node (node (lf 1253523) (lf 963880277192015939) (lf 1253523) (lf 1253523)) (node (lf 1515577) (lf 109962706092076) (lf 1515577) (lf 1515577)) (node (lf 5839167513) (lf 1062926485121400844) (lf 5839167513) (lf 5839167513)) (lf 3293449)) (node (node (lf 1400995) (lf 702640711941718032) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568160) (lf 109963242962996) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 827459) (lf 936838887815544864) (lf 827459) (lf 827459)) (lf 3440961))) (node (node (node (lf 1138699) (lf 107212048023568) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 7822230218754297856024) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035269) (lf 14362001486) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 8560226089090658467876) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11879456905) (lf 94563235029036) (lf 11879456905) (lf 11879456905)) (node (lf 64324987412517) (lf 7896071240443822080028) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 7674593206973476683784) (lf 53331750363153) (lf 53331750363153)) (node (lf 958569) (lf 7674737355146901635140) (lf 958569) (lf 958569))) (node (node (lf 3825410069) (lf 1135019264605519939) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 6715425586424339398702) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 1153022669072302092) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 8412526040113556504708) (lf 9297969740255699828752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 117659824472116) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 882802288551657504) (lf 1990851) (lf 1990851)) (lf 3391821)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 15637733513) (lf 8265096187314162008080) (lf 15637733513) (lf 15637733513)) (node (lf 125908377247941) (lf 138550679928886) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1062957271447273504) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 864774695835664408) (lf 86321394720907) (lf 86321394720907)) (node (lf 61026184060967) (lf 109961363914776) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 135247849324571) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 9002947947960004640806) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 954862082686738484) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 9002893888271801679880) (lf 1744981) (lf 1744981)) (node (lf 1139544861982818492) (lf 1153049061244076102) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362575925) (lf 112161863598126) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 140747420729364) (lf 6241755165) (lf 6241755165)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 126458200121538) (lf 123158187999296) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577847527) (lf 1108013059601661984) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 13087473688) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 117657945423896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306960662733) (lf 9002641686692668473352) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727329169461) (lf 8560181059691454447664) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235077) (lf 954868685058244672) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544570728498) (lf 7896017206044386557996) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1098999269653250196) (lf 1153055654153191432) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3318163)) (node (node (lf 53328528744465) (lf 684626313432203280) (lf 53328528744465) (lf 53328528744465)) (node (lf 16980091061) (lf 7822239241346715402292) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 9002893894868871446548) (lf 1843297) (lf 1843297)) (lf 3506487))) (node (node (node (lf 9740205143287027277828) (lf 684626312694005776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926672416805) (lf 7379481339386699038744) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 8265096220299510841420) (lf 4899512329) (lf 4899512329)) (node (lf 16040943787) (lf 8781442902787499622436) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 1008913529384468508) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 7896017197248293535772) (lf 3691421747) (lf 3691421747)) (node (lf 12322920481182758551622) (lf 1044909887320227848) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16577880279) (lf 7674728341350577111096) (lf 16577880279) (lf 16577880279))) (node (node (lf 1761433) (lf 1135017068199903304) (lf 1761433) (lf 1761433)) (node (lf 35737953558553) (lf 963864884029276204) (lf 35737953558553) (lf 35737953558553)) (node (lf 712777) (lf 7305649320498383061004) (lf 712777) (lf 712777)) (lf 3195149)) (node (node (lf 10773132750418740527108) (lf 6641602564839673528336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115557171377) (lf 8265060178308352278580) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892581) (lf 1107975676205760544) (lf 1892581) (lf 1892581)) (lf 3547567))) (node (node (node (lf 13624254603) (lf 1008895936393117712) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 7084369463003828371480) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249747652) (lf 8265105231896812109908) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 9076734923155465437220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 936845489248239752) (lf 11544059948) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64325255864357) (lf 7527172387765978988572) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556881) (lf 7674638242969750470664) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693418338862825528) (lf 1153030369411907652) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825410057) (lf 117660831105102) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 98967723868206) (lf 12416622745) (lf 12416622745)) (node (lf 1007711) (lf 1153035863212032012) (lf 1007711) (lf 1007711)) (lf 3178785)) (node (node (lf 56628540137479) (lf 100065222246416) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1062946276330831904) (lf 7315726437) (lf 7315726437)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p33386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d41cd45298e1a186c25984c50b161a8c29486cca0531a8c2c5502785fa181401681e4a04b1b2c38d502382120532064c48b0b22128a062c0c500120322810c5ab0826133a80fc6e70e4940761e59006a0371b1c36185faa0330ebc33687088aef171c1ec882110461f6a255c72f0e4a18fc1dc85a70e3a195c0aa44a5894a15dc25550178e5e1c9a80ad015147e06dc54a5015836206f457c50138b621c720aac71b0e3a1a8430d85fa829f053c0058154a023010c212473b8ea21ce6003873b0e713ff632e84949ec30b247b04771908e1dc221fc3fb0a9e191421f4deb8a9e40426f3c61708451db640687548de7012402580d501ae1db46fc8de7055208647148deb0c8e38bc37982151c1137ae10c8e2903aa08541058e0906a61bcc7174de38c0a078a3b6c0d701aa0364024876d1bf637a415482191f8a085471883531c161bcc71c476d81ae03540248de31bd60aa43b64de387f6378c3248ffc8edb3f1432483fb02ce10fa39fc73f0ed914be294852f0b1540461a98feaa01f1914806c6a1069a1ba2805c2e306a940260218150a00f0e941ec5005877e0f0c0fb500384aa0b6a800c3c107353ffe08481688f8720ec3e14deb9fd237ac1fd9001087e19147ff50019fd237ac2a78fff8de237c27fecfe9087e37f42a786f11c053fee1fc81d3008a006a7fcc5130b153fde2368fe69feb1874262842a9fe712ec282476990961da27f8c625008a109a7f7c8190fc93fb642587869fd71a843744fe988e23f9e31d8fe48f1f010419281508e831d043c7476f8e821dba406c83b101910e61fd84389fcb0fec21d4fe38c8219241594fd987f63f627f0c1eb00353f7e2d0859516e53f7610586431fb7191c3944fd98c9210ea7ebc1d504153f5627d85ca9fa716a47a147ff87820f7226ec5bb0b2a13742e387ff10b6206a09ac145026a006a098c131027e006a1eec5af07b93f462d585369f9f043c1cd4fcd87f610fa7e5c3811f930ed416983e69f8f0fec324843e9f8b0754324820a9f87169427d84ce9f8316bc09d853e9f7f31a43978c2a9f7b31a43958c6c9f77216c3ff476b90761daa41bc843106d3ee635086cc9f6f323c3418b709f6b212c3f148038eea20723a3c74710051e76428879c9f673d3c40e4fb18b660edc0d64faf8fca20643c64f458b663d127d6c7b5108e1dda7d4c5b51f513eae3f1884b105d3ea61e281ac9f4f1ae41d587069f4b195c3434fa3859a3d6a7d0c7b5108e214a7cfc24705653e7631c86529f37091c34081ed051d3e6630a86cf0bd6194a706c6f70df638327cbce130dfa38f27cac28d1f270e6c0ed82dd060d3e463a488569f1f021c332884e9eef3d3c7af4f61876a0f9a7afc3a91f1d3d6e1c083e694330df47a44a13817206b24fcc1d703b20e6a427c24705251ece50b82bd16ad1dee1e186830e3d1d0e27f84fb0b4a1cac3978f611ebe30943d987430ef51d363808f5a8e870e8c0c983671eee28644fc87010b421ae41e48707109a213c3a687430f721f541eb8f6902be3d8c36e8a129eef06dc7bb4f8f8e02168435c87069ec70f247b14f7786ce0e8c62a8c030e02168435c83c91eed3e267b283d68ef713ec27f877b1f122f5a3bdc3a3031a285c62a8c0316ae06dc2d083c906c20af4048877b07a93e363ea877590a21dd27c5cf6507a91ece6128f5f0f662c127c4c3bb048e0b1c0f48b3909860a3a5acc3831be92ce60f483bb05191ece7a28b3916b21ecc1de81ab028e3e1e2b58c4a96b30e941d08b5896732ce454f8f451f0e06ac1de87b3942e31546018b5717ae1c041e4836105be0af435c8f6f07aa1f4c3ea874d0e861f143d9884f060e1c1c12c857b07253e1e7a281150272285c62a8c0316ae2f5c1e4836105be0af435c83d506123e163ea8f8390a21eca7c0c3fd07fe162a7bfc2df06113df605d81f305293dee1858f7496732c1c1ce83a116713de61718f74960f0e941d18b069eef0f5c7b287069eeb091c1dd839a9ee706342d0819e9ee30d343944f6f8e020d9c35c83d50e0a3d967a787d49ec33d847b28c25142e06f40ae8a9e94e30dac1b38a709edb0ef409c81aa9ecb034403d8f649ed707a414a4f699ed206cc0de89d29ed326ec0db8a369acf06b40d483bd02a133e66b380d519f13d9e1528391067d3d9650b8c25172e315460181b7037a0aec1e58701074a0d845828a9f07aa3d140d681a90fa62d5c16d83bd030a1d341208bd719461f1416f83929ec3285c6128b9718aa0aec1e583a507b21f4c3a687b91ebe300c06883610022020c040858b1ec2057c62886dd067e3d9416e82df1bea0e6c5eb83bb05b53d960af837f18a22f5c36e8f6385be0cfa7b0ca9f02d215ac2898c4a9ebf05740b38a9f1ebb15846284f5b8b421c1a7acc6150ca53d5e31084289eab1e14413c8490f211f763e983d48e971d2c3ee47378e6e209c2ee4b399e8a2ce41d58b588f4f20fc3d34b399e8a06ac526813916711e8e42d87a29ea7042400d4f518a2614e27a7c851109d3d361f3839506a93d2e1bd8f4987660f9a7a3c3bb051d3d1605e8f43878206b27a0c3cb0746063415b83d901221dee3ed81a10e931d243bd4f3f831a02440d0876181da1dd442887609e7b16ec2e343dd827606aa1edc5f10bd2057c0ae86e8870b0f741c283da9e7706342ca83a30376067a79cc0730315) (ReplayFast.packedGroup 6 0x438c73f90f58d4243d288ed0d1000143d62eb85d30eb21d5c3e888190fe61e5c21990e90a8243d472951119fee39ba878c53306421b4a83dc07b01e6034234ece7721e21a7483d8e7f2222399c10e8e53039e0124319910f0eae20643cb820122370a6431d822d1cb6446614f90f91cf5445e0e7804920c318cc8305111a0f6017e37a8e7e80bb195c344400180ba000402f507b8c760fec88b8e530092443c3a8884b0fc64444733907b2205445e87e817f222e000402f87510a9e0d4c42587e32209445e887875110961f8c888c63b0c261bec7408e7d2216194c28f846d1cde43ee1f88025081d43e632b869aa18b1e5c87b4fff830a3ffa349c635039e080414c83f30d251a7634e8e76841705fc02e87590fa21fcc87c820b218a194a87cd0e321f51a76739804b21de399c10e8e53039e18d488b820121a63a0439091108d2718e487485f10d3a177434990f8a22f012c1f987990f221f4442487f30e9e10cc2b0805ca22b4324342510b8d421c3436650f586a61ba2878ce771cf243c487a8e530092442c733910f22271d4442587e31fce11b473783f1004a103c20690c70a46147c24f8e7d1b463584190803b030a4202888ce7b045a0a7c72d507b87e241ea887c63b07f6017402c8175003a009485d8da31cde11b430b8429084e10f42898531221b12d42c5507b804a103c863852320f639f41908da2a21701240bf805d220f1d4442587e30eae20643cb80490dea3a0473f910722130ccc2a79104a20f073c101862f21d943d687a90fd843a399a87ad0fd0432396c0bf863b1fca11b4737802500be1d5c40c87af21e9441631d83fb087a1ba423686a11cde43fc73e51039cde4406236843aa0a7414c3f150ff804a431a83dc025081e431c28f8e7d0c2a41ea87ec6f521f70d4c73f50f1a1e239da87cc69b1cf543de0e78635040543d687a863d03aa086472d820b05320b0a87ac3d11bad43ce0bc8dd6a1e339cc73c90ef1cce43c410e8e52a1e339cc87890d2a1cf18e487350f1a1de399c1a6863900964344873805ca1df012c0bf86f50df601747408e7f1cfa1d643ab86390d421f4440c87f30f2e43a4729835321d543b63908e7aa1d70fcc37487210a8239ec3168432a1d30fcc0e78635040610cc19985410dd1439e31a81cf07e61d443ac875710961f4440c88290fe61e5c21982010a820a6487350d39ce6012c73f90e30fd221243a790d2a1cf1ba42f8869d0d36177432a8e7aa1cb39ec3908e80a1c70fcc318854708654386416864c85031d643e888330c9909ce14082730735437e7da87eaa1bb0c840a850db8dd218fc80b50d990321e5a86bc2830992030a86ac441219e434e02e90d182f6375a867cdd701a600846d18109004a39bc1fc90bb003a038472d807b003607640eb839b219b0a040d29092a1970a7c10050c98be21b32863c3f10c1a148420750c58902121410c8e5b19de0a64220846d1ce6012c0bf8dd707a2038402e875710321ebc16150c38df639f2860c2ef0da542fe35086210bf542f6291840e9eaf0fe47ab50bb8046007c6b050b980b642de40c8756a16b191421e50b3806603c483e5027839a409a858c1cf040242be82d805a886f0fec21b433183de0524196c331072a0cb2856c13b0b5e14e2855c4fb0da942a623b90a78c2e194a852c17f02ea3642851ce4d1bc20c0c6cf50a18212052a36ac5a30b951b4636a85e30da11a3e00880a71acd1a2e34785e10d15427e380859d012a4064336826d10aa1e7e41f879e98731ae435e8c38a13b06a40848d66a1372ac42758aa8a133090415250978c4a07da84ac52b0b15424e03d80bea1231a84367508f8d421884367508d82c6043c1978382a11701ec06190898b4a172a1a3c3470735421e2d485ca961b025458650858fa220ca0f1c1cd005209940f150839e9642060848150a0ff01ec068507d80f6030a83dc6a10da541e60dc8a40a0ef04442c550758e5e1742839c1b7148141c6068824900f60a52837c3f90b461694215506d85a60ed41f6506b837e22723e7c3930fbe1f3a3dec8470f7941a61fc8621085616bc29981aaa0cf06c40de8afaa02b40540e181bf037228d2832c07b0181418e0eb824900354136025904c89973d2c26550618672080a420c63508630fcc218483b87e6013421946c18c1e079c360878b1076210282fc2e3073541760ea86430bf5416e413874ea0b3042c0a5505781be03946604a23944627dc35b89f094471ae435e8a22a0ab01643c3c78720a7212c3a847ad90861eb2828c64d0402413e413882c8f5321243d44805a0822012826c3f308620164825c7e910921d3a294c5fb0d4e162a13dc61b0e1a1a14294827aa09313c463b504787261f4c42d87c4a08b07347d781e6908b0f2c1ea47458e8a2112821c3f10819410642487e8a07f07340f1503d905e193281dc1b703622a5a382c7010e0940e650581b313b940de03a823ca067035407180e11ad540b638083ab0e091a8e31b865289970e040a5427b8c361c343438685205a0a0c25b84cb04f60a2c2e5858b07361ccc35183e7061e1b3a816c61b0e1a1a14343902d0bd61a9481985a50b561ccc36a83b5073609d47a5503587e2180c22c840ca067172c39983b520631a6c817c247073540b6386861b0d9a1b3c2d583bb0b96133c39985890a6e0c8418a83e72057)) (q (ReplayFast.packedGroup 6 0x21243f1874f0dee39f48308da300be1bc473f87c51cde180c012805b0ad6103a419cf8d07a5191e73b8cef00be192c37886f71cfe39f4740834b1ca618ac024834d1fd619142428fff1b4605d483087590fa220cc32685ff0c0639e4737870d153e0dfc847434b8c8e0d2c7f5410d821a162a298c5312129430e1f8840e8407073c10150bb8c06193213ac65b04e942be1df839aa10b153c02f86f11cfd4186010817500b539de02f86fd1ccd375e0e790ca9ac3180c41ec6270c991fc606b80588f8b1a8431090f08f8319642c547918e1a1a1221dd0850eb10726829805a80bf39dc02f863b07f60724220843a8eff11047f2443d87f6153c21e405f9cee1dfc677823100bd1dfe739845303911a561308609093e3f122a4c5490581017e7398e671cee017c0e484451cde39dc30b84410ca51a4e31e86528bb3216c3e283928a7f0eec19744298f321f4441e869486731a6c2f886e880bb184c02e420b8be21a6a0e4ce77041633bc29f8339041633bc73b82311ce6176473383f301a6087c1178e531cb6073c02686350d2601d423d864f085239fc6b081c908661fc440c879704020a7c87241c98212394c0268e5b0a8205a419990f70f2221243bf87c11bae05f41e8836d05de156c0e490a09ac3399c7298635009a0fcc6d181771ac210cc3f888190f2e43dc1ae8361152e3d2c53d4d619cde368c291802f1cce05dc72984291cfe013472d83f301a615042ad86fb1cfa375c35080db07a21ba46b0833321ee1e4c3c8884b10921f8c3bf840b092e41940e4c19303911a4e0198d6101b6375a2ecce731cce087c72984291cfe18e42ec83330d261a8451bc15f0dd11a4e8618e668bb310a473f804d21ee1e643e887f30df639f4740815d0d4243aa19cc20b19de39dc19c853f87f618ec23a843a8a7714ec2c2853e885301343494339841633bc73b8231067110261fc84288673399c19c817d1bad0ce620485fd1cce087c1178e531cb60ce4327847b00e601c4737886110ba182430686f51cf239f473f86a10bf6195c32d8e7b053e0acc4d944099ce610242ec47e58b5e06a23d4c5e10d351d5e2c485508bb3358473383f3043e08bc729804d0bb2193c23d86511cde1bec37a8e7d1d0239fc35087570fca1f8440c88490f2e1fa4874475780561034207849f0a3e442c73c45d99cb6358473385d91376060c6d18dd7032a0f444e98a030d3b0edc0d345d980c601b47338e5b1bae0f4454583e71e960edc51b90a1032a368a02fc63900bd1026739821f081115263d487908813394c31a804d039e00cc733822f1cb60ce423d80730ca201c473786f50df639fc7408e7d0812080414f90ec88131a8431a804d07e61e4c3cc884b0fa21f8c3f984330ab615544e289c1081e1024395802f092e1b3c6d1814720c90ce673386f50df639fc73e86391eb1082e73b820b21a241842a483390d3a17642e9821d1ca6012402d875710321e5c100911b1cf2182488850619cce375c19c85490d3a038472d90bb0432016c729875710321e5c8308e7f0d3a18ec1fd85d90ba6153c21e846d1cde183473e86a10dd20ccc1a98e53009242bc10147af87f200fc8624549a1a239cc2a487aea19b0c64186839a8a930ce42e982191ca6433c2a44693a1c61a4c83045498096034c02d90d300f6152285dc0490432394a830c1cf20c13f1632a86708c631aa41cd4339867201247e28e528a93358406a8dd6867318c4739869d0a9239fc7e28e530c66073c6eb817b00b61d5c40c87970402080c19c8e672226446c73c469d8c760fec01291028c63433c2a48e7f00963f1472981cf0c62034c34e8e5b1bae03546b0807b21a6016c0b5817902da399c6d1803b219a042486a90bb0fe143561f984330a8203440b482a7068a0e6a869c1cf0eae42ee40c8797040220a614c80d08d2743643f845498f5e0864729822d1cce1a4c739854921cd1a4e3d786392176184c1168e670432394c02486530d26435402490d28d271d443ac875710961f4440c88290fe61e5c3498840a18b132421350bb9cf23f147298049218a39cc2a490e71bae399c0bd911300b515261fd8639003a009485d8e6f0c2e11b421e84270a92131e263910ca1cf01240bf910700b543167e28e53009239e434e8e5b045a399c862817f219e016a869d0f300b543163ab90e710320ccc8624fc584321ebe72d869d81c2375a105ce7704161a7213ac2a704ea020412942c38096438a105c5d90ba6440410582c31cfe1ebc7298049221e1d5c40c87970406080419c911b1ccd1ebe1618e7f043a1bd4733434f8d4a0e6a161c5d3041617641618e530092443c3a88757109620643f187972212080a161c2191cb643f40bf80010eae20643d7875110961f8c0ea85fd2202082c31d83fb0ca611b473780250c1a39f435085fb0cae196432d90d3069e3f1488282990a920b0c393858b079e442c38685a30e650d3e1a7839aa1a717f42eb87150d9e1b341dd851f0d16125c205420ba23e434c73991010bfa082c72990ef1cce43d473783f9009617f41168e5b2232016400e90bb0992435421351198bb2174c3ab88190f2e080414c9118a1eb012c012860d00b243d473e420ba1fa0754739804b009e082a880ce790c1239bc1fc911d0c76440288ece73223a447e31c90d2a23b012c73c86071cfa44743ac87d10fe6) (ReplayFast.packedGroup 6 0x43d47968e8521d63b5409584410896111403a8f291e1a060c30b84091b8e39142078d8505221f9412e80db032a272a095c0371e4243f487a8f2d1d0a43ac76a84290bfa18443078f0d1e6611ec88c8f5700ea087c2048dc702d63a9c28f802d1c8a196c0ef87850f161dac0958195105201ec6c2465b9c8a095412e8d85081e3ca407385c521162852214d0f51e5a3a1432d910508523c3408480311b8e444c3f3874103ca0bf4884465ba1ea3cb474290eb1daa0bbc32d8183030e371c196802d0c2a07943c2878d104e3fbc8898f0d08f6087c3518ea71e62446e02686351bad444e29190c28cb701d410f847b1d4e3c3402686350062079432d8784885344743c987eb220a3c34018911b0fce1d040f29113043e3a9c0268635202210a421951138306061c8895105a1d63b5423d8617223227ac72280e701b64414794511d9f6a3fb488d8f0d08f6446403a81e5030600b46e3511b8062430c28f85231b8e060c0a8511988f601d4118818322273bc417e8dc6a1eb3a1487481870c0a1144314821b1d4e0134326882d0cb741047cd8541086500de8758ed50cb6007401c8037006a00cc7868e851b8e3614291825d0fbe097488c845d22191f7e220910c8cb70fec87a8ea722261104237847508e63c347968f290c0618ac326865b105e36147da807b21e21f7c7428dc703a63d4a88ccfe71e5943d63248fe504363bc423a90f4a22701d40c38ef11fce43d2888c4e9137d1e663cc8432a21f18ac87850fd844a08a487e510d8c2240fc7d790c2a21740f440b510984623bc2883c605207b3fb481e5105881e3612881c46308963cb47f38f20a2033fb41ae81e4a1fb43a479650f788ba3cb422b84451e523fa479050f58dfa3cb2875c22f21d63cb2879c139077a16cc0d550f180621814326882f1f6a3fb4821903f092e095485950ef85560342876c2ab20f543ae11590e98dfa3bc272dc0312186079428f8e5aa1cf1bdc79950e58ea21d3c7f6882703ca40fc1008203074e0bd412083cd0eba427e3dd833e89af012483044d189a2161c26b4f9b904e20a48088011213d39be31a804d053e136c73748298c6a0134413882904013cfe15886431fad399e0848e668cb73e6c79f407d8cb601f286ec79f0ec9436612785faa1ab14cc21550d38cbe01f603e8252a1a315c42ad8abea19f18dc87c50cb8dee398281ac499206943162d38716a17f0d140b450bd8c823f3285ac5a30a6d270e2b8855b138542c63908e5ea13f0ccc0b44f3f80563cfa84bc60d218542561db81aa9f2f148c7cb508d8c2e1a8a842c5b30351414686f8432a03314dc7eec589099d3d5e2998f569f571cf43cb4fa78936410a7cdcfab217512d603f84b51fe93e5e85d8603005e20bc7da90c2953b156c2b88a9c9ec718a42184f418c56080279fc49b20693a0601385230936102a737c7991081383630e84269bc7027c00d4a138e5e0fba42dc5a903511e663f987990401214631d8436909704248464849809242c2360c1cd0d81211e1d68f3e908718ac737440d87e2103241fc3af213d09ee32b827a905707547ee48239c1a3e5a410c1b71e81103e1fc840e90330fe485f4817839a378a409c701203112ae2559016819313a4064419f831a067a408c5b314251c2e380870a83c307340f041e7839a079a0efc1cd03bd07960e681e4834306340d041a3831a068a0cdc18d033506760c6819c88170fc4205441187e21042407c3591ec510ce1f984328403073c1004809858e3e6a403c7011f4d1c1e38087068e131c0438447df88ba3a02083c7df020d1df63ef877c8eb7208c3ad4079904601e23fdc82310411f4641187fa8eb31f443ac473d90321cf239ac83f0e691fe641f87f88ec720fc3b147b5908e1ed23e3c8510f8d1d76428875c8fef21443fb47c990b61f223dcc85b0f711f3642188068f07210c3c1475f90961d7a003c849000d177641585dc8b07205c2c147cb9026160a3e4c80f0b051f1e40885828a23202428843938f9a0e4a3b3c7c907251d963e583928ebb1f1c1c941078ece041a3adc765020d01e63ae80788e6b1d6c03c40078e6a001a39ec73d000d413e2f88686a023013487b500587f642d2161c45305853ff60e9909683c7182c0f14841809a21027fac3fd1ff93fc61fc90109ce7074c8024e5387f23fd26f3c3f91bcd094e0eb8252892b0ff424a41f783a607da212c3f9084910ae1fc842a85db0764176451d87fe14723a6c3b10e99109e1fc842688470fe4211443d8c8a10f213ac1d704e91dee1fc8ff08d1f16c43bd440f897a109a02fc05f1ce6103c026868f1ca539fe28985509cfb055c00d4e678196006a02fc05f0dfa1bc437b8e671cfe39f4807c54f201d0a5e08490dc85230a441cb82969cef11bc7f248158b060e4c73b88148fc711743f14e81805e1f8a73dc6411fc939e632b86848f5f18743d74e7790461f3272dc2ef02a11e663e8879888530ccc2a08168881b00ac04a840c881f017c7398e770d1e394c22886f11cfe3a04207805f0e4239ec214822b1cb510a60e78629053e39bc10085d50851048e0ca81229cdf073c14f90509b47413c3264cef80220342347ce770436103a323c5b30d1d103e677805f08d2103c84286468fd317fc32647e387e2180c85e440f9cee191c2a08cef00be39cc1f98629009610cc3f587e91096))) (q (q (ReplayFast.packedGroup 6 0x3c341318f21006e34e4012844102561ca403d8481223e03d43a7882901a20ac475341799e1a098c79080371a72009403c844102561ca431b8213044e44f47538ef10e9e1d4c31a882720821e0c100843305320a6c14e869b0be639140bc80e107a207140cc8d8500f620a407a8480833301e41098ea7044e3bc4413812b0c6a080c19a81cf03a600dc69c802507e232b465781950332371c1c980410212006c03b80070a861d6a131c0371a72009403c84410e5218dc1fd847122ee3f3479487511f6a3fb48638f3304c63a142468d8509363a042058dc70a3e010419281090da23ea40a9448d83a600f403d82c582ca006a131c0371a72009422090c71e6601e432886111f4e079488990c31b0a0bbc6e3851f00f61b4c01d85f91ea504ae39480790c6e00dc69c804900963a9c79091751f9901e601b8d391e5a098c742913b04c63a1479691451e5a01e4790812b1b8e1234794911904c63a1439486410efe00dc69c802122ee1d4c3d6874f104e3f3473d84870dee1bf40228f331de2083c18f8ea71ffa18ac101825506660b141e7815f0705123639486410efe39ec01b8d3908d61232095cf2d21d204ac1318e851e5a01e4790820f063a3a9c31587bf105a209c3b447bf9e5a098c742820f1d4e18ac09580791e423cb439486410efe098c74290bb0c9a3c343008f330a6604243c747699e82080c14c833307061ca4320869b1e6e17c432f83e1073609f608582ec82573cb437e81851de101e61318e851e5a00dc69c842d00f200740128021003e3c346e38d850c4a439c2049153097a1212091c1f7017a053a03cce451e5a18a401b8d3908aa098c742913d0e9e41042198541104e440c753901106661d443b487530f0604ac0918ef11ffe371c1108ed504fa361403c807b1ff612363f18f0c80f300dc69c88271e820a6c3148455208210cc2a0901106663bc47ff8dc7079a073c21883f3195a0404003848d00f21efc19f82df0aaa049a13ec195006e34e4070855b038d048e4138ea720220ccc01b8d391e5a098c742872906ae1be411d8f3321da188c6c281231c8a03548988dc700820c940fb827104fa456a898c19506c20712091c0110016040408488291b8e0b540fb8e4505de048a881c263226e3a12095c54104c63a1401b8d390256083c881412b84c63a1401b91311d4e08ec80883331ffe04aa89ec0371a72016402d91312279441630280230ea21d3c7f68827102e07947a083a7048245c2131c0371a723cb48828f2108aa18a4025802322f236148bd914b1d4e098c3c2878d208242dc21986f300b215040b580d31f35452e01b8d39009611548bd914b1da945ee01180d720aa45528bcc0371a724414790804b03b63cb4394807b21da08dc15880d101a60a02882c1db0e5200dc3208fcd220a36148769175046d45de39486411f9a00dc69c911f00923a9c8bac1671e7d447e01b911f1a714416394803703b6441415a823d046e45ce1a48f3ea20b1ca4320877f006e34e40118ed522e61e3485b86f3223a3bc410a8ea7009244128b9c7291daa3cb4320877f04c6452c75346f380b61bcc00042639e5a00dc69c8023102e095c131860503ca1ca43488cad195e01248b88797216e44128b8c62b00923d04101916f85be0f348b6c2a50f4e1d928b5c6050c9945a60bd81caa2cf072486347e38042418482987e2a12f149c84b474789c21d1c3e551658bd6082a8b1c02108be444a8b0c2fd03bd450e3129142a2bf183c181805522bb1e1c0f24e5b8c22396a8adc39b22b31a941765157956213a456151558c0a3cc28a9c625008a10aa8a8c07f1fe90a06314845500461814140514f8cbe094a8a6c02500b5452e10a90e8a29317c42f086d2907b181441e514782120c740a85145a28a3b5289bd1371e5944168828058a28b1bf41108ef0a28701142045141803e189c06c82818502016289fc2a920f544f68978ed4a277012475391378dfa44da89cc07b1ea544de1078ef0a26b05fc0005119806e446469c513380f604247fd50e78a66439a898c221223a3bc2897c0e11c8944b63089043207e125c12a907c881f185c23b840e9eaf010c7ab440f807e103a87bc61721ed375e3178dd6825704ac6e3512b84ba0272894c0371a72008c1138e84a24b0bfc89251278c22410a892c60f03c9447e88f805a9f4f18447d351238c5a007c06c84db209944862478662a23f05ec722511d806e05fc69c511981c63912884c05920b60802882c0d51c893a067f48e811e51440e0bf8ef0a1fb00dc69c844f08923ca48548f0ca1ef11b421350f5889a1932875c0f1211701ec414503d87a20b12798c02904ba40fa526c02f05fa0792479c3bb109d10a60a08f50806f00dc87e8e84806f00dc8758ed503b610a407c80f11e523614148802904ba3cc4790844b11e611ec7968605102e18a481e48f3806e03e4794842901e243ac0ed82911daa361412e8f311e42112c722803907f223cc0368a4d02e2399c6e34f3188de3f9c7948f2d08c62d5a73bc6491ced29367949103149910a67868037085203c46c249cb8062184488982fd0cb71f9c3a081e4885343ac76a80310c2200dc12e903f0f1a3fbc87b9043093603e4794412b82e2391201bd0eb1daa00dc79090fd1d0a04ac00e8039006a00cc7868dc71b0a1114291825d221904ae01b8f2121fa) (ReplayFast.packedGroup 6 0x200e2ca81b923aa0e1e40185c684df02e40d7426b84de0e1c13551d5875a02440d051d3919a06e443651d18a1213428e7c3c50e35461e2da9186a36f16d48db51cd82720cb28e3c3a1056e471a8e5c62303ed46ee2da91baa39304ec3f2519b877a466a8e3c24104d9471628687c8a3871d0c28251c18b5217328dfc7430b9946f609d85369edb16a47b651bb827246da8dcc0b31f5146de1e281aaa36b02cc0d44c4d8d721af462651b38e5e46828d8c72f1ff546be2c98806a35b0ee439683eca357090415c883ea3531afc18451a787721c728d2c5a923471cbc2e651a187660df41f5519f8f6a0c1a8cec72d07d5466e09c81a6a18f0454863517d8e6245f28ccc6a70a39465e1d983eaa32b1cbc2e75193a3123e440d151918f421d240d1518f8c46187c38f518d81663ec28c5c2cd07d90b461688a18a31319b42ce870aa30f0f1438e48138b3a204a3fec74b0ff946161e283dca307122c253518180da45fe1bf818aa2fb1c6c38e861b0da617c4344473d8dba0cfa2eec73d0bb945ee27f8d84a2f321643db517785a60dd41f3517585be0d7487e511d8b4e0f0c395871d0e4a1c9c33c911ca2e313fc8445169815a028400d44098c3a10228adc7b922971b7440751459f161c1a89ec2df22771afc87e513987aa44de7b28708a263169c89844a19b8e1282899c0b501fd44be2d4912ea2631cac2e6512f9fa606ac01d80a5025a006a894c2df21fb0eac87e511f8c42109a881c3c12205447631f8154a2331cac2e851038b5232b287ec3090f6a214c38350ed83d243a4386828ea1d307a419450e7876a0b241f650db81623ea2863c6af0655430605881a69ff7096c2e84f3789161382799c5e308152f4e35b86b917a534e61da8d389e6302d41494f2d8b32201a12dc25b076a0b5c69c4f298232067a790c6130d0a17a43294f0d9f420c2276acf4f100d3a9e28985349d03021c0d14d398e5e0fb212dc72f04b52e7e2cc86b70e0d1ede35b874c84b73a1412d420ba1b618fc10544a5828e06aa12dc4a504b51da63368b26894b0ecc28083eb06fa1da212dc4ff04b6169c39883b90e361c7430d86890be617d425543778b524252131c2df0bb1096e74084ff0a0213943978ed504b6311c62c8b1504c62fa463e866d06ee3a14638437788060ddc72284a48ecf39142514377874e165c04c81210345096e76a872f1d020ddc27f8d3918162c3c5f08c6d05be06341d685a106ba1c0435c8ea70f6e1ed43a488530e163c340d1825b0ece0f340668b9e9e1b0484778ce8518c13a9e1d6830902322aa41c082d907dd34e676a8e8106ee13942458d39074e3a9c60f8aed0b3a19b435c8099094e371c3854d3989162b8c5fe859f1a713a9e2458ed50e5e3a0428084e5074e3a9c62a8b270b3e026416c83ef07022b1c08c81a30ef21fe425184031d0a321a76ac72f0b520edc0d680fd07d93a9e336859d074e0b7c397835d0d721c2c42988550f6a1fe418484a709420454043809910b62c142018b1b1d0b168c2e64e818a021cbc5ab85cd0b4615a45b44e458ff21de21bbc2d90a021cbc1bb4dc78fa2215a1bbc3ef06ee17342d187689b0b12542c54d398cda204c04c8caf90aa1fe42534cad816206b23dfc24b0d091eee0218e0c8ed31da454f856915711da62b98f86881717c4342436f86de3d22131cb6318b2026458a41998b5206b20bcc04908a618d402d904b086504ae3088f3080f305cc5268787000100de394807902f239ec790812b0c6a3a9c10c80371da904ae3df840b04c61ca40bc8e7b1e4204ac03c8691195a32bc0cc87510e9e3fb4413903f03ca00dc1d38ed5043208b48768ea71de23614808820105e2095c19b916c806f1ca40bc81990ea23fb47da87691b8e04243df87bb0816076c131812b00f200dc69c82b5038a361401d8e451e1a396c0c2815d1e7e08ca722c03b0c2e12d40cb41998f7606647228ed483331eec1318079045a06647784e4584c604ac01b8d39225e01623dfc1790e5201e431b85fd0ca51da601b8d3902ea1ca40bc8e7b1e4201e43dd8263025618dc01b8d3900b61d3c41387690d36178432947bb8e5205e473d8f2100f218dc87e440b9d0a1ca40bc80790c321a8a131c0371a72007401180250042007c7428f0d1b8e36140e983f92271065e298840882f311040958197223e01e40bc84771e52110401b8d39004644a47428ef1044605fc76a81c781ca00020cbc179006e34e40cb80230042007c7428dc7226636120cbc07902f211b4790874f104e1d4c3c190410ea23fb423b8f29088204ac01b8d39195a32bc1318ed501ca102c778821d044e3a9c7428635202221041008433066616f426c85410a863ffc6e38e4502ea17140e581c7056e065c0ef87c70f76203a3b4c12b0e520a641588ea7091b18d4100440b806e34e403c817902fe11dc79482631daa03943a987831c8a0f442e281ca853b1b4c36682e3215d098e3a987830e9e209c03c817908ee3ca42368f210e5200dc69c8219045a3a9c778901121da361472280d90b8a0d848b4417980f2194422087290c6e00dc69c8f0d004a05e476a82ab045a088c7788e850c221a6c2f881990ea23ed47f690c3224a079428f90c11e65066609580371a72447402d4179806e34e409584411e1a00940bc8e850c2207140cc8d84838b3cc406b90548333)) (q (ReplayFast.packedGroup 6 0x4b94342861b0c26208a972c24707760a3c0e981f51eea0b9c4d185faa5534aa45fc52898b56104c9448534a5c70ebc2d092851f221c22970c5b3035d4b7e357832ea5bb0504955529d8dca4a72408c8110356191c099801aa5b71b9437090d8a5ab06ac96a81aca1b327e486c839aa5b30aec15e8b32a5970f2c96552d78faa3d3c92c52d58076030a969c1ad035600ec83e52d19f1a0e12967c2bd25154b3611f8294a5970f245c352c981b2352a963c2e707352c6658c925118bd4b162f185df0dd14a06940832ea5870e6c4fc824b0bf54b0615d8e04a57f00fc21552bd802205a2954d2a9187d3d567aa81e49d9f141c76752b78a0e38ea954c357074a4aa433292bd255e0e143ea8f4f0e1216842cc92b6a57b19941d283571ef60e143ea8f4f0e1216742d08c691e8a2c8a7bdc3a506ae0ad415d8bb306e2306c7bd83c9010e0f5c3ea87751e9e495c384859d25793dee12383bb1ef60a3295ecc69017a2c8a954c73325514aee16d8e04a5530d5c95492b9a55e0e143ea8f4f0eea0e945b89285173e4ade59184a519054ad60408252a55f0af45b852a986ae491c1c287d30faa1ee43ba8f4f25520dc40f492aea5671c9491c8726a55f09541d2844117660f2c5cf8c830e4a4abc63484132563389484b8de0a55f1b5c5cf8c8318360eec2ce92510e0e2c8c3578147065e4ab616e833ea553091c16392a8a557104c29d52a987760a3c185c30b0735491e1dd82b505762ecc0f49246a54f051c0d752a598f231a4283866d09d63b2a951c6990bf54a861858294a53f0aec80e529d8dc217ea937c5af24dd4a6e1b58e16a53302548c1c4eb230549f6336927ca52f0f247c452958e960f5a949c6af0a754a460f28f5504054a3e1e080bd05254a3634b9120a5170e94409883f10b20e3c3a583d8894b0ef425252898b121332943c3bb028e02f40d752858b424752941c2e321d14a061cc829486230c4414a527f83b609aa93ec09504d91f463e887a0a4f30ef40d55247848e0a3a091c03b0245457e016915ea433057c93c4343888e0d0a3f4c62b0fd1481e0249206a413114c90452038052480a3f1c45d0fc543d631490f48c8f002432351ed8c1e491a8f4c2bb243110c60258430a3c7144c8de516189d2478a889c1b523d944360e191e89e530ea479446f3803e1bca874c3bb21d1135e23484d6a1df00b48b050d781f643ba7d3c0291f4d42fe018910c805f00bc8894a9d821e42fa3adc03f21ad063e2b68a9c820f063c0834735831e1d6a288c3f70a2106460c88734a4ef0b1c93b51fb875a47ea92bc3b124ad449e0189126891b0134246519d8772467287fc45f21fd46261d79188995b0f0465644a58b5e12927b7c3a51edd49ee1db83dca0a3187c828410b862a042a86ac62121a9473e2da91ce9ffb01147fe52798e4e1c940ae863f0dd149de34c82071f3d47460d78f5723a147ee2cf91faa4eb167c41991faa4e7167c1eb8f8d23f549c63bd87af051949be0d581ad00f604d2863c3b10b421dd47a7819f218e1d32936c59902360ec40cf526b877e0504365832aa4d30e8415e83d2a4cf166c8ea52518b3e4942897c3c1225d4996058919aa4c702cc8e452618e661c9a92fc36b0709497616b83ec8b07122c2cb8582872b0e641ca81e9051d496e03d801aa4b30e945cf52578b420682204c0430a62102292ac5b30359494e3419012a4a3024c0d05211972e309415d8a16a0a300f414481f6898b12cc262858a8717186c82e4343804a180c314834300b61d443a78fb52082484486143438c520094301856b0ac24144861434186860e341a0438987160e243e5410b821645627a0c0491e81396e7da8fed1cb5435602190d4a49f11ec7f3524d80621844861524b8212060c0b452498ae615c42b08c4ea22b186c88a524786060792922cfb52475368e6d182009f2f11747cb5243870208ca84bc611212d196e30880310cb548fe05a8684a12f00c491f465ba12e0c0c32d52418062184481f523fa0863ebc81f520d88ee483285cca4d02e642e43c6521789b6485a03cc61100f129363088a4ca47b48f44da811b139d48f6090811d135d0a060728280a477180c82152398c7e1a6a91bd05320c148d62168482a41f14cc907523393be02644f652319eaa40fa218c449086148be308803120ab415481f522d80920162915c5a107621c228a0c4670c0a4502914c5a10e11489e3cf87d8a44b45543d5c7ab0581448e22791228a930a7c2a48dd6a447190487c522180621844910812aa417187401c8479241548867d79042a20f441c8aa521f88de39ea90ec6390e51486e4f28a0b24330adc4f052178c5a4132908c5552421472e02091caa42b0d2411e428180960a02909c043214148460258432a41f0c940a9505d8cae4172906c61d241712ec21352098096481e0bf805aa40b1e1c02a520383c61e3485b86f2a40318dc85451ffa086414c02c47ab9fda1eaa8fec0491bad42ee21d90baa04b16b41df9024a3f702640d051f98aca28828fbc61d0c3614d28fac3c906760f5c8f9c7bd0fad47c632e858aa3df16bc041858aa3db165479451eb9f5200ec8db51e9837607044d751e78a2614da8e5c325239547961fc83fd0999478e2c89182a3c31b1436485faa3bf17ac2ef86d2a3bb121c24091db8c763f328ecc595037247528ebc4f10b76) (q (ReplayFast.packedGroup 6 0x4b8493886651ef64a4a0efc0d311e60bbc0fa8129048e37cc1dd81e9058e0a3c59c80bd016e3c8481b41299be60eec47982ef01a607d40f4812905c60dc48748327028e4bc41d280d303be21643a5929f218e0e120efc6af0e0e1c142c6859d0b32199462f80bd23a104a647992ed25964bc41d283d30faa3d3c0f480d311e60bbc0fa87011be6064c1dd825519ce1ccc5618ca71cca4d3428f85af250e051c9538db5016e00b40ef878b0ed604a4081875d047e4a4c706828e99cf034c47982ef03ea39041158ac325ca1ccc67352e580a6314a970c3bb25c202f418e828ca5270eec1478665074a0e143ea8f4f25ca1c140a39292a5cb0a3414780bd0cca4b94384534f816e0a329a6c57324b23122953c5af254d4c8e27780ee9be737cc15a92f1248e323c5918247167219941d29322a6970f241af83d6a5bf3dcc3a6811525bd37ce6f98f678e6638126f9c2c71be5390647992ed0e66385a6f9c73311e638140f48de104aa0bbc9a58357042a08b41b8822b070a37cc72092cb19ce1f4c302862b00921e8c3dc81e10f0a209c10082030e4e1c9434886d71ecd4d2e39983bb1c2e4bb486382e307960e6c11f934b203a0f641d18b24a6971f4c3d187270d220a929a4c3a50e0d19d637387288ce7460c63c45d58cea1754339530995d60e8c984534782820cb29a1c6990e5143b634c869725cd1ea631f87a891e743b409c91b711e54cfe2758c7891e723cc6474c8b85ba057c39e8c8aa64f0a9c1cd531fa5e23812989d2a924a143b60ae90ec82ab3e040aa50ed86fe43b2935c0911a9543b699f90ed1c2e4cfc93552b183de0c9a93fc1ef065949ae39992af070a49ac3ea4fdb8d323f6c1594b67822a05040cf819b0b3602445b3526b8f3a1dd41df92af16e22c8c9a0809125621b2c0a0927ea1db49ac98990ed248e268c93b86790cfe4b9a876d33f16460eec93590ed2626494c1d18c1b18d20f244199250a62723cc93590ed26854bde33c867f0bf543b639982470776034c1639277167243b41ca81d905ce1a0c33c870d0cfe17ec9898015018149ae97b88f301a60b6c935837f25e24b2c9939347263e2baa9a3c3a3255240947598361168e499c609534196e2499c6415327a63e3072935c37f24d54ac62d885ad256149ae06982db25e24c9c39992f125960e8c1ec87d50eea1e7493593070b624d02935d2cb25e20e8c1ec87d50eea1f4c0c68733268e0d845a3926723aa0904609857924d54d1e069934585b637d29a0c3bf16660244933819b17560454365927f8e3e0cb4332927ea4d7176416e926aa5ef0dfc97b533b8dba319297bd33b26824bdc5755341a6760eec97892cb11e60e8c9a192532682385a9a1d2f718394d061b092a926114cfe1b08c1aa6774cec591533d852a1c34196533ba5964bc41d183d90faa1dd439981e926760e8c97883d90faa1dd492888f31f794cee1dd868f0d061b2c99e8295010e4cec0d0533d87320c9c08a819f2677166c64153398b36208299bc13d064d4cd61e9926907462b2a958c3a3163249449338b5c962700fc29b48f3962623cc9584b1382ba23cc95783a518360f241ec87d50eea2c4a999c24d07354cc62c2858909a94c6e3ba82bd26354cbe133932d83b60cb2995c1d910454ca68cd80a5016e4c5c00d532795d60d846fa525b96722c0e05b925a91e723cc58183bb13f24c5c8cd80b713464ae2992c2ab24c123ce5818247074a23cc15a924716462ce433293238b42021c990c7091f22495a479c8f302ba0f2460d48f3874a0f643ea8b0326422c8c7a787750b42495c38480870cca23ca990c2c716054c76125839aa5af0e9496b83d89607057498e8b03256343cc9584b0381a64c7416d870305de07d45814b1396e24a145914b03a5964bc41d283d90faa1dd458180d30a122c4c2778dfaa63f0d8475952e1817a4b8298ec0d3263a0eec38187330e4a48e432b81e920e14c763819260a6371f541ec4b618bca1b32589cb61250a2c4a581cb03250a2d52856c51321594c6616e85d8a62f0b947ba53158b420ec4987819ea62707cc09e832ca623204c6e38414a61f3e443a6530d8f3e1de2985d07f23354c26575925118114c1e56a925117394c160f99064a607104c8f3530187364bfe04080d0a5fb1b3419552fb8266050c00d52f98d9a0cb2954cf8d07b14a661b58d4c882b1674336929883eb4aa45fc84150e661c9c39981f518364bde1b08e1683eb4bbc31f873305c61b840fa50c786d6299a0fad2f1176640743ea87751e9e496464181f505b62dc49588eb3250a0dac59190f3158507d61dd90c707362c8c125814725d607d419352f5810e471a979c49101a14bc615d8bb2a54b177c3d447a7a5964abc3488b7117664bac1208657254a0a943d287a70eea1f649429269164643cc97652e98736092c34d4415882a498295cc0cf00354a6e83b8168882b2fe495492e90e664bbc20a92b90e664a6c96e8c830d6e393294dd29b15854ae630a8e170dfa390220ac6970d32105497586e118360d8495c52ef8e661c92356c2e70d594bb660d835f15854bae4d1899f0bf54ba620a92b1a55e31a49458b70882b1054930482385ca006a20ac7331046095497481f5082a125c22092b0a5d31a5c34c89a325cd208e1638822a5cf0eec7ba89f905ce17ea972c59d0b32317a411c6970d32) (ReplayFast.packedGroup 6 0xdec03e41df83be2b2c0498b5c961b02048a743e59a960f946ae4b0386fe01f251fc37b0f4125be2b58c7e907f16d48c393510cae1c9a408c5b1202619dc9a841df81222c3203ec0d303be01f483f8fa88f4f0ef40a192b0862b0e841ec407d80fa1ccc64781df077a27e403e83cf011a2ecc581921d048220fc18a8fbf0ecb12941de85b321e6204218acf810b6625ba03ec08d0eca077c8e79187077a3ea403e91b7062a0e6a3b2c08d0eca1e840698a3f11e60b6c3d38c3515891e9e3b2808d147e034c16d87270e4a18fc0ef83bd247217c42f0865f07360b8c3d34c3586d63aca58cc3270c460caa51fc765187d1e8696c90c7171d1d960ef83bd07d50c361d78b9e83fb19b472341df811a034c0ef8acb15aa0ae451f919d03f9077e0fe83bf24b60234069818d1632327486382db03be0eb40488241186a0c3416e927f0e3e199413687a10f3e1d248ea857919160f2c3b2527f848202441d690c7031a034c2c685b1104203146488c8a83bf2c640ef50c785760ae45a64c9d963202340698b8f11e64b6416d90c71be92c660fe872d011a2ecc0fe83bf24b6409438c871b0cca16c45b883ad01220ae41208b19261a09b251fcaf911e628fa0fec1fd16452d9e0a0932c8bbb04f493f41fd811a177409481fd079e23cc56280d3253117762d081fd176620840fe83cf11e64c220fecc3f16ce063492d808d07662ecc58181fd16e604a456283ad04820c3461a82dd05c64c3c60e41fd811a2ecc58183b324b648740488241193a0b8c18641fb83fa07ec2ee530f879a0d8c64b85d8986b0eb43b9879b033630d4133430d875a0ca419581db022a0c3264ec24101220eb40468b03031a1c0494287730ef21e7c13381db18360ca41e69318861b0c340cd4c35822a4cb25b3d25b011a2d9c6208b8f169a0ebc9428091057209043bc877d0f3e216413381db065a05043db8c3499170b7417185d9079a2ffa5b3c18d24b602341d98bb3160648741d68241261e2d9c16e82e30f724cbc60e83cd0bb2322c37d8c9ca65f09043808c1b079a17625b3c091075a02343b9879b16ce4cba987c091075a0234194832b03b60c345b3525b811a034c92d930f15f223cc96c8a3f947e0dac9a2530fa4b60234069930f0d960b6c0ef935b187e4bc46fa90c726724d4a0efc0d3011a0b6c5a688f325e2077c52a535386d62ada9a6cf6507b14c3e069925b26b61abc98480910ed62b146209299a0fe4a62984c08d05de034c5a68a5516e607d45aa805301a2002403a836b19ad4b9e7b2874ca54f126489352838b56133281bc11b206d496e8ce925a96330eb49338b18a4b71abc90e9179a2f2323a90ec08d16e11cee39d805aa2f31dac5914b0385722dc23b5d30f250919ce0fc8232861b4c3413341478efa4a9a094cb7301222c92046c129011a051c3398f75061a46da339c147011a19cc87489a305ca076412382c724b5051e09483bb011a16d433981e90ed60dfc7c089f916060cbc0a3934c96070eec172830d160606ba3b5c1290776023433981e9239a43a4171876b25e24bb49ae8df48ed719cc046812907764d748bc4673811a04a43398129077607a43b593630e1a19e47bc86c90d8a1e2c90e88f325da385a90ec949128e49dc2fd476b82520234339876b2439491e1b588b88ed704a404685b5077627e47c0876aa43b4d4c9aa812925da4bc404691b71f5237d418a82728ed70b8c1dd931d0ed5212e31b921c8d8313ac0764673864246da046cb230252491c33c867f26ca1a3c069808d0ce616b436092771eea4b9c18683ff07f214f2360c3bb048e07a4163828d06624192339c129011a491c33282c70776091c0f4828d010e4d4c9b2868f26aa4d7c3bc87f918d2167c339408d82524d94069878b26aa07a41dd92830b5a02341b8884b02d2144c2c5808301a1023609492830a3e4d4c97883a326ca1a3c9aa81e90e06095417790e9065a0b74171811525960f643e987d50f721dd4984925103362a9c046835f1c263744360869f067d4a0e9a9812925e20e8c9b2868f26aa4a0a923cb2326ca04a434783bb0e3e16b40f4936326aa4d4c92383a325074d7c3ba87d5070a0f641ab928325954d96094936526d23de4386878b26aa30fc9768e17061e3dd29b2cb2302524da4341878b187e4bc49b25369877607a49b180d320e11dae17186c923c24a743b553679f1a0f5a9b2c1290d964d541d1935f0eea1f541c283d90796431a9b1c247058e0a3a9abc59b26ad4d7e1d1935f0b362c629b0ca9515f20c843658d8f023630d29afc3a31632067c928811b154d4d762da8fa905061c7a9adc8f3187d4d662cd83a326af046c0cf53558f1623cc9a9c78b187d4d4639287270c7e05529a6cc830ad62b0a990c3bb0d9219fc38c419d81260672972c3b124a1339e1d88f72825304a467352df87624b7a970c3b10b424c82720c0871c814a9e42c870a82530dec094529394ce15845d752878776050c05b81a6a4e30a7c7244df38d9a0ca2094c1291be645e28e8c03300e945e61dd83e7187d40de1d88f730efa45e27bdc51d0b153c8687c90709c831d2492b4e0d877607cc0a183269be70b4c673c129187d329e1b18a9498bf002c0b4478b85a63d2a094c3cf0252323a3b5c20906a9077e1b58df4825304a41238df307760bbc06981f503be0d5c0f482c7051e))))) (q (q (q (ReplayFast.packedGroup 6 0x4a41f2807d1f560af46488bf906ce024415e83ad070a1f543ba91d5033615e408b811f18360f2417981d104860b7c1c287d30f720a640af880f23ea1b5c39486991f9a29541558df894ab0fcc52a4c9180fa034c1c18ca7192235341c282ab21261f643948033007e1d8c21f80ed09ca120492d5183825201f47d58bf9255e02441d68367070a1f543ba819b023243760ae8ac29f5704a461f4f8f88a618d44244c918706329c6fa4b258882142257cc36706d22a521c8c119033504a6094872d07212b562cf9182872304a41f283b923150bce048818d164a1f54934839105e50fa61ba83e88f431af418443e587ca2dc2339c6af26a90f961f287a100fa034c16d867315c22b5457c824107960d9c9348df50fa61e8c3dc82a50d221ca436b8bc306f2203c5754bc3869a0e0a339c07d0ce62fe2408c361178519ce5d9809107ca034c16d87a10ce620441e583cd17fe0de454a8d4b02323e3a408c35704820eb43d088110faa0f4c61f481181221dd4592857923a919ce1f280d305b61e8433983cb187d19ce1208091031a034c6fa867305e702441d6818d23aa066c2bc82f28ce709043b983910f46324484982a3007a00cc33942f385fa0bcc86e826687230e9c1c843e596e22ecc09483b90e5a27e44088fab05720f927d5d19d02512d3602780e8964b0eb40c687750f3a1d740cd82f585ea099a52ac04d1f561232094cb4d16e6295462082bd164a0eb403e8bfb02521ccc1b38725070a1b5c3e987d50f721dd40cd8119158a05744078c1ca6d73ddc3ea936986ce0f5a997c3b1265d2d3652a8b2326a616845a68367100e3d949578385187d4d9628b851505d94d8636282daa6bb0e6c586c2af1619295652a8c8e9f1f4d746c743918ee61de42ec879f0721295652a8b231f1e4a143be88591ebe4d4a7a6c205059a3d321c8c39105e2099a9aec03b21253e3e03e8acb1682168440388570e9205747c751798e4e1c945aac3db247129569ae917900fa2d045a382df1596168435c835d14aa057c5b690fd0abe045479c8b54a2f345e49a9535f86d20d74543535da6a60d5c1c0837514aa45e635c917894ab01f45658b47168229541d48f8f02320b7c35c81f0a6b70b7c35c811906114d560ed8306a6a701f45fc53458c320a429a0d27f0b12408299cc77d10b23d7a999c5a114ce05660ac8f5ea65f1dd47a78f7306021d32993d327101d46a609091a89f1f16847c75327a3e60f4a5c7cb8f25964b6c1e9530d8752166c090819ea5b73ddc3ea513b8b42048489d4b4d947e2d32923c7d5243b0f241eb48f3876216843ba8f4f11e53e3e794928514a93d563bb877d0f6a2164182870903b619941474a3f8d721daa479d2571f1e1c22364c2f9010e19942ec823f05251b1615587268cfb055c176436f8eee1ed418242e787a63e1418341f58c2a1b3a0f8cfad0611056642b87491e51051e2d090fc811b16841d8814724ad01f6173837103ea0efc04685b500fa0b9c171839b049a27e4102836f06aa1b1433e832903e2056233ec2e3040a19f41aa46c5a36e04cc8f591bb003625249238e16811b0b9c1b8808c8cfb0b8c1df86c90e1e05667c092da811b07d41df808d00fa0b9c1719326811b023403e82e706de4abc171820506aa056406981f5077e28fc6fa8d4b26a61b1419481f10cf91b1617183bf0d9219f692392da82b301f40fa83bf05ce0b8c7d1932d11e605644a489472666006a173c1f5077e01f44fc82e70b6a46dc8f58133267119de069934485cf01f414c808d05de0b9c98692af2682329c7aa921d01222c8a173c07d03ea0efc4fc808d01a6031499785b1261a4d046539093255e002c01e803b02d24d54362871f065e19f433b82e70bf64a8c9ad46c5877e27e436286c9061e4a8c86c935b8dc61ca29aad093007a00cc1df89f9018a20449978df526aa0a9c15482ab0e1a448411c87290c7247829aacb0321253d566a68d4b04420854116822b1a8e35246aa8f5519614d4e5a6809115f14d1628393351c154c361bd930ca6834d6c0fa837d23394cfe1d08268a5471a5c9514d6b98be030a0efc1df1ad54ce67c092b89ad7034c28393351ad54cde28a858aa66b4cfc634532f802a003c05f4a3f947e0e6a996c1ef266d4c661df86cb0b5a1c7a0fac07d011a07d4957930fa4c20aac7b341f586f607d21f2c0d3018a077c1f2530980a603ba7e8c42102923f42976c5ab09aa162429e41f5991e01f404682ef01a64c3495792ed03ea14249928dfb24b7496c63c52eda61a30fa653cca726110dbe166836e9eab3d0430280231ea9329e9768ca6a61b0ecc03e82cd07cd4c269768bfea5b319b4634470584b21c12957d2af187d4ac62f885e90dd14a66289927f88263f4292dc4ef18a5453e0eb81d50565431e28985ab082614d261ac5e90d0d2d760b1801a960700ec01e832c947f0e6412680bf00764ac203ec07d06e2023403e8a3f05de034c86383bf16ba0b6c61a8fa91a96077c2d8914f19aa036400f8dfb16061c7c7008677097637dc30692b50616373c0f2878d1fde43fa8a7c08d00fa28fc0698b5d05b608c46fe8b030dee3802581c0d316ba023416d807d147e2c0c8638c351f520d5c365936125964cd43ea877526822c8a863c08d00fa28fc0698b5d20270b6c7b34c9d8dee338a645c5ab1ff130d6069907e96bb) (ReplayFast.packedGroup 6 0x1a641388129048e0f9403e8a67154e20244d3807d1012204412380d30e660f0c262839b021e456435286772572141c99a8383030a07ac71b8d9500be0c0c5fc4809848e01f49b7815d02ce1ccc1e1839b153a202433b8ae195f20dac53c46778cee268c352480980fa2f2c4a48af90d4a19da262c24707860e6c93b82c70e523e7c35480cf098a0bb400580c125ee213a352c3c30d1e202435292a294cf1a641f287030e651ea60f593748d330f9403e87250d32299c5fc469982ba034c03e812904e21ea455386990786323a34cc2c7048e1a62553c9f9078626924d3c9a726da243e1e1839a8f534d4c03e83e50e4a44841d286d70f52306c407835923e64872360c3a926d509c659186c1025209c41e183e50e651b267bb87d506ce0e12360c3e500fa1b043648b7d25822f2a364c6c104e204a41f2931f0d911ea6392815d14cd1b261e18c4100fa3d5435c90588d8301f45fc827102520f0c1ce83e500fa1b0415a87250dae299c0ae92cb09aa3f6c60e46c184e204a439387250c7e0f0c1f2807d18821ea47ca815f0dd21a8435c8e4c89ab0d6499342f38b56135463d84d284e32c8c89083a304e20f94094807d05e61b245be8ae117be0aec36046c987461b2498383670eea1f5497883848d931b241d183cb05760f643e987d50f721dd49288367121e302492d82df1825243e15d8aa68d930e8c36493070efa21647af8bb48d930aec1e583a307b21f54364877524a231aa179c07d17f227e489083a304e204a403e82f310564b2c5c7890f170e0d6490e87d50fb21b243ba8763176a4c34341868f0b622eac35792f10d8e1b0c73582e70bf6076c4258291046e021c5a64b8f971e448417983e5025201f406982bb1f261cca735c48f26f24c72364c7010faa3d3c3ba87d3031a495c7b9874d0d9248a25c7d12105e60e8c1f2812924a639ac5c38bb506b24bc45c74e6ba24209c496042f3a2420f9409482f30e664bc455342f3892e4484138812900fa494c392901f0dc24b045da8baf05e6168435c8367100e0de477a8e0510ae423c367855f0e923b840f69257244239aa8bbc28d0cae187c34241f1875207c27a6c1db259907c60f8930c84e32c8c03e827117f11b06360925084e33d3409482b507ca01f41d4912122ee4b2c92d82711022306c1e982df0fa61f543dc877524a2304e0af933b067d09c609483e5056a3d34890917724b64b2c1d4807d07b220443e987d50f721dd4986827118260b7c0af833f0dba31fa138d121056a04a41f28f4d22ee01f42d88f810d1e09c492dc07d01a63e4c40883830ced3e4e96583a90d061a3c35783d910221f547c18f92a2ef0ad4553c15d154d41c64fc91770e392a9e57c8167154e0f2c9494aa782ce0ea406983d30faa1dd47c1925120e22a9c2b08c64a0e31a0c34786af1f274bfc7c9907084e327e40ab9159073609cc124827120c604c40338421008d44861f28c3e9e9b2c8c03e8bf91e9a0ad41f283a922422ed46208c1d079a0f643e987b90e661c9436b880ea2430f947a6873307520ad41f2807d0e4a1b5c4088b8f1fb60f3416f8f5f109a1ee419f4fdba5b62e1c80e8bfe9f2b299c3924f4d80fa2fe41f287330f530f9403e87270e4a1b8453383790f52323a63dc4130a111ea603e86b90f523bd41b38c3e8f531ea43674a6795f22f0c70b43e582524d441f246999e9a0e6a262c80922410f960948a67076a0b247ad83e9164601f45fc824707360b7403e83a926be0f9434c93350ef21ddc3be87f90f6a21647af937318f631ac08c848b0b3e024c1829313094d0f969af83e524b6021c7ca84c487cb4d7c1d4839b05ba1ddc3be87b510b24dcc08c83e5060a0c2426281db26f62a1a7a6d36d048e3f6c39387250d2e1aa42fd82ed101207b4008800b01820a321f4c2c9076a0dd49b783e90e423d32533c12914ce4d46396906ca2ef19e49a84a67825245dc53350598e4e1c9476d863f0d421a6c7d6c5e10d9d299e5338b22958b14543744a878d7a3212533cc8f00fa2fe42d083b505a63d6c53383b505a63d6c5628a8697cf19941484263879a098a562c3b505a63d6c043925b0eee1ed49bb46c18ef21d8c3608be6898b307416f8ac526be0a4c146839b0d02076c0f5836f0b1a166c6428fad26ca131482c853c9f5b1a943674a6794ce4d6c7d0cfad1e512a1e9af8f95047e168438083a9031a4ce45438f29079a0b7c3e7885926e53e562d083a9051a0e6c0ed82dd06de1ae49b98fa11f290dbe1d4811906de3ca29bdc5ab07360a3c25b9379a6ca162a9add35f0752299c9ad8b86a6ef4d7c1d48c1b26b62b0a8bbc129076a45da9bac0bb05194dce7af8ac48a371aac28d82ec90234dcc4088bcaa6e70d9c1ae8bfe85d70bac1aa537185be0c1a9b7c2c7040a3e7a570cae101262f7a890c247040e0ac42fd867b22414db62fb801905d94d56008800b01814cce35f8599023a43f2989c66503b64d8a34cc3a924a231ac34c8aa6a4b70ea492b819b02322b12543c3a9183a1a6454351f58576462e1d1931285cf0b7c1ac82e6a3074c347c88f2ca1270d949b38f289f57074c0ea82349eab4bc461f44e1891613ac27041f1824207c2648c1eb01760a4252ac03301811a6608c8f7287cb0ea42d08f551ee50bce9998bb482b316840ac412982522dc20e8c6c51c0904a659191830122)) (q (ReplayFast.packedGroup 6 0x190c11b4fdd9fba14f26d1c62b1b454d7e0db9250a6b70d8490e5353804a182486150458c2241123c3c25f0f0d4ba61dd8f7525d11fc600f87f0a6a3008c02c483b8c6a20ea9a7c62d0e6d4d3617f8f06a677033434d52a99e7606ec95453358b4614d2993ccfb088a33f298fc5890b0e14d2989cb690cda3182983caa914ae0264520530582f6383a2b1cab91586158c54f52a18b5614d2822d04508213cae02f8f2b05fe3bba7d7c031224a3ebc208473187721c6238dc7310e353d462d18f50a5030eec0f49280a3ef0eec1cc92a08f8347dc3e08684a5fb055c95c52f786b20f52978c59513b94b6e1cf9368a5b30ea40cf419d8b3e06728dec5af23790d0e0258342a413008c9044b5187462d422eec37f0bb94a36127928ca3db00b48f651138752444a966c02300bd439601690e4a2fb169c8be512d806244b293ac3ad24e94b261d192c8a5970eb40d04b51875a2d42964d36703413e467c88812a0b300fc213466389924162128c2510cc54b0e1d18576a58316242c385389bef352c6ff849f1bed4afe24f8d529fe3074c7f848a183862282957c3bb051e4c1414952938b6a1c7a5a8c3b116a149ce2b68571137549761d69272a1934bec0d55033874606827f8c1d7051d2c0e581907c9fb71dec2118ff10c420cb27cfc61b21921a32770c0451fb5335666a80e79dc240cc06e80e7196533567cf8cd4a4b70ef4995832b0652074c97d525583a6075411c510d83a644320f7c1ef008d494e1bf81411e7130862b68c20815f02bc00d52298bce17d434651e3887a1ca28cbd053240d45be1dd92c2a243164c2ca858f163944360ea8232a1af37441328e0ea173187421150598c3a4afa175c6e105d52b3e09e8046956b0e8c1d083a5159d0c5e2b8855b0aca2ad2185c317061540069628fb893a316fc886901513a206d44dc4fdb877600fc02192809f3f3e7c6a980d719b93e7e06f80e519613e561cc8397065d33566fd92c919a930ce2ad856518653e4e2f5851c90470ef44fc882307353dde7b283849be7074c0ec8df29eab0e949a693489e4302cc92a4df38bf2179c6f94ecfa4b20e947c44eb380f600cc0614e6b877a17c495a92c69c1b15c47064c638b2616442c78c629c1b15945484b1996324bf2450c1bf114135fe2d78cac9aef47ec7c6831499f30ed492e4be787621dd47a792572452021c5f341f18d7a07c20a3c6b9028d330e2b08c88996b16d40aa4bcb9e822e3e82d84d696c3188c3674a8796c22a1c5fd4b618d722e3a57cc5af23c51e9e01290b88f0f016c3c3903e86a316bc0d6412986ea0dec176410f91be0e6a05dc0bb04e604a434c87270e4a0d447aa92af0d2e0abc1e08f4513f20e6c46f810f250e0e5473985e50d090d461a880bb02521c94393863f01a6268c70287a702be055c1ed86e90bf239cc0d480671a16038c76747a7825202ec34c8e05187e06f45614351817604a434c872506a21e9c7aa92af048e40023d3c0bb02521a64392835102c60d340ae872713463acc26a83bd0f4e27e41cd865f1ce520fe0f5934e84e70f144fc883e825304a439387250176034c139936107822be44fc89a307b639cc570c0b7026e069a139c1290e4a1c9c31f80bb01a62b841e082c716c2329c79088df07060e6c1398e17010235dc86b80dd1ddd2d8657c83c113f220fc39387250dc20d341a8839b04e602040d681a721ae16bc5e58e0d21d22d845ae4bcb89aa054470b803519692be61e0810f021209cc0d34ae18252034c9b048df86a239aa26acaf915c22f2a0efc3c909a904a605d83b707d60dec39283b707d60d343938e6b07360b4c58640bb9afe04a467c894911be40540ab815d0e4e3cfc0af87250c7e077c06983db0dd239cc2f181eb00ce3dcc11b81850ca602ec8ee803f198502ee28390a90176011a770d0331972036c67f4d7f825233e480a87250e4e1b145aa4cc39afe34d406e8cc29aff038c06a8d7e996b3b8406e80e319693c860f48f209dc335c406a8d10929323740db894691bf237c0db894899f341b40ef4b4780120342294cf810a51077e0698ee102524d84393901502ba3cfc0ab815f0e4a18fc58692af168e0f6c37485e30bee17e4354839b077e204467c81871ce6077c01e8ffd044e3ddc7e684830a113dde8198d0a83bf3b8409487250e4e40540ab83db0c7e05740af86e90bee17e47398b47255e3cfc06993610bc62c34354839b077e204467c8187030a1a8411b86531f9a3ddc023841703bd3dde062803f0b62120426187169ce74ae491c4cf99ee639cc033803d19f13dce11a823300e6194a770cb4707721c94393919d069a2c341cd8c091cd7043c63d4b47968e34040944e4d86fe07bc03382329a0330fc0db8b2298f71aa41764b4798f646845fc8c8f18f60e04680872502ba2d1c90c86a10d720d7477a4d0198f60e041f782cd056a0eac3808b231766063439382410d2205748b78c1a98f704a459181b115852d368db812d169906a62d98137035131ae1d283591e5a304e7b2884498130dec8cb4b8f8d6e2fba570c3cf15c12e1e1cf8308835302e40d44b4da3d64ae2553c3a50e11299e7868676934f34042288cfc90130a6c19d46a584820e9c3ae4699876e0fb233bc3ab0e150bde1c083ee84d31e743ae82f704d1131664792d916e10f961e1925284e30d949688f288253) (ReplayFast.packedGroup 6 0x3e9e7f285e909293e3e02491051c553da691b916295df2bbc66d844519b12bbe22f84531c31280e7b48a8b140606c457744258072109272dc109030600d472d4f818da2423c29b4f3d97fa2d0c3368be09e4705fc7c74f1f8c261a1a777cfa720a64db2715c04926a1378e02480231e824d4440b829901a6400a6eac62922d53136304803104be442a5ecc035030601d25e9cc4d17a62f62627c4f11e7931260078293051e01ec7f049a3876202648c9498587320e5c19340af84ba4892051c00f014602ba4a9c00f0156378a4a7cc4f0aaa3122175c00f05d64a8a472c1151e7517de1d1935a801f003c2fb487b873e0d941eb45f790f617da45ac3b51f4522c6058828c91571cb439348a1875a4d5a443ca9d073522066a88dd504ca38aa430c37d2399003e0078f1f0e5117de45589a28be706d49ab45ed9e463c9c37c8ee68bcb1adc6c145b782520e6a260c25f212d0ffe24d84991aad0ff61e583d887f71cb41f243f99c364afc7194015875a09840d0400f90f6268c00a800f23ca22041ff8f8107f2130425f88e503720ff21fcc3fb07f2120403985e487ff17cc2f6933a801f220400a887b0be617b400788b50d35003e443887b13460fec1fc848108fe01cc117823100e2003c4c280191142253c399886106d63bba00cc3b707cd003e7c0887b1346006400785f707f227448ce8f4b0b6e052c0fa853a802b0ffc43d89a30aca47947c085b10b5600522f2c87b134622c42d58f8087ff21ec4d183ff0bca254c443c4e510f6268c1fd83f9090201c444345e590f617b42f9869b0532179445ac0cd0a0d17962f685e5116a194c7188e3b0de21c8471c48b587f6389c43d89a307fe0fe4240847f00e622d410f85411bd21e6631a804d0f314a562dd928389d2171a78fc15d1e3d22c62b8856511613b5676a881c908f16540dc8846a3cb16cc7c0453d8b5614f245ac5710ab622d28dac3670d720e9440390fd10b20e3494a51458d9e1ae4700504585da4d727c8c25d03453e3639683ee835f0f140d74f8b8d361ca278fc5ed0bee28da785c7331de93be62d991b4964b112466f49ad874a45124c9c3ab1f163cb24c7c06f031526162da8f8092ff0e54874495d9f1a067a46bc3a5269500564c9801511ad13862708fbb0ee522fe71285231b3d221e44384f1130921ee43d85a71f0122a6280865290f70ffc4ae83fb07f222a44bf887b11ca17dc0db81b1129e22fc4c4c72f243122a645489ac92ff221c28080710901246e39788b98b4a1732440c95d07ff11042f685e50ca60ffc45c888112fd22e648d856d0ae622e248dc91b00da2c941ff497b9d8239641328d6887ff0fec1ff897b088a117422b8f1292ff0fe44bf844508a23c2a4bfc3fb07f23bfc22e8f1e92f70fec1fc897b1df2118c77b497b88a2112c780496b8562034248dc3f907f6246c1ff896788a611a422f8ef892c711142288d1892ab00c4822491b8bca17b422083fb12aa111448d49558bca17b422083f907f6345422886531a31249622e8d26923711743298d2691530054472887b8b523e0243ac5c90b15005600a83fb07f20ffc43a8e1908a2387243ac015088a00541ff83fb08ba38a21ffc4410bda1794329408d9f2247ea00ac08d002a263a046d38110e900561ff80150119149e16a81e90521005600a85a110f6246c454887507f220743ba8f4f0a4e339c92b874d2456045404386af0cca4bb44c7491b90ea246c40e87751e9e495c24f922a923700542d0887b8b8e16e42dd897f0ae221ea455c571117d1d9e049876690eb005443a808d076216841fc89850b76171c40e87751e9e339c3a68b9f022a1abc29d898e90f7057c45543fd87fa0bcc2b2887a9153156c2b8896b02be22a243ac875250622062e48f8090ef0454673487587f2386a046c5f30bda17942fb92ea802b257404684e507f20fec23f848103261c0c2f28019001e17dc039823100e208a400a888100fa21dc367814b230614ec4c4401589ca064c38185f30bca006400785f7002a0ffc0a686cd065a249434280c110ea259c8c1891a924b16948f24875a66a21d243bc88100fa249243ac3f910ea127624e8e1e90eb0fe46a7408d89ca0fe41fd8481011a15942b888b100de2552046c4e5011a13941fd83f9090221d44b184f510ee15c403788aa90eb13c427488750ae201bc454495590f613c44bd495392a613a44aa53358936126497045278eea3d3c67385270e990ffe1fc83ff0b464cd429b93858d5e045498a533587f20ffc99a51e587fa0fe48f284cf0cca4e0e04392e0a70314842919314a5070fe4712408d87fa0fe41ff85ab0a6a4a0c26786af0cca021c04647878c161e1a82ac04b004641529bfc3b724dd488624d922080571824015537da6fa364c2908d9aa6fb14942918e20a23f14dc88f8538a6cb182c9b2471b8b4e1c6a7c4c3b11f1248aa21dc62b01ca10ea6d1c0491b454dee14c8f40a6d70a7c7a0510981ae0124884402b80564daa925c3330a82492a80ac04b004205cc02d49dba02a27444e28a090366276a9bcc32520a1451e0209146a45b180c23090fa8877193421d922ca6ef41fc66a5375807a09fc9b9c0f320f907260e490faa41f0114907536d803e036402c536b893e410a8a6c46122994da68a184fb22a51c6e1dc871aa6cb097c81f5361945619b450d46438c6e))) (q (q (ReplayFast.packedGroup 6 0x23c1b8837506f201441a380be83bb034c00680130666023c1b8837506f2014405f81dd068f0f144fc41dd86e20de46e686af01a600340098333011e0dd402880bf018616cc6f681dd12521adc48e8573122e104c2b085350a2624820eec37106f237341ba81d306661ae435e895113220af41a38b8f045a27e40d281dd1bb21bac1a68dde83bb125c0ea81dd060633146c68d970092014c315895f0406104c3c992451b252e3e0e98dcf0606363c0d289f8868f075c0e9822b0462373c6fe83030dd6363c70181a5068d01462f385f9171e3ea43678d5900a237b647586b9120501462f385f90d9e35646e68e1f122a37b415e80511a9608ac6584e1f8d72254415e8d4b045a37fe37b8d549b9b225435c88c0971f07546a481d31a8e003400b814b1a8200b438a8ded1b9a227415e8d4b045a08ac6aa8cb10c5601245c782029bdb07546a481d31a8e245415e8d4b045a08ac6aa8cb10c0a18ac02492909b9b046446682bd1a9608ac0ba8cb08e2b23ac44681191189023e04780d300260342047c8ff0122021c2f381d5001a075c00b81d3011e233c15989f91f4a05747d483bf0e261c540a58881a1462322047c08f11fe22042fa85e70d0e1b14669c71313f122060e990d705563dc2047c08f11fd1036446836b11dd023e1ab81d503b20ccc0ae83552716074c047808701a600342068075087a22046e6826519a622ec02989589b9b0d5c2f781d503a6376c6f690110f263fb48928e431eb24952206c1d703b210341cd48cf8cd6376c12e8dfe8cd709941308dce881b11040488095010e034c0ea81d300264d8446788e1077a0edc9c68413087e220470f82651b9a374c414938f0cd61f84206538f918224a41b289509c3f07540e980131bb637b470f88290fc2449a9c6c00d002e16cc6b348cf919e22941de83b712320d9449c538b82ba02442fa85e70d0e27e49b0c3bf078a0ee4464936106ca23329c4c9290d7a26429c3c6b712394e063438e42a6ff0edc4fc536191160244446535d80ce07ac11944298d9610a29a8ca1709ef13dc2768a1ca69f13c45b15335a6c2278297dc9c709e22ac28abc5bf22ae2aa2969c9631a29453e5138fc389d228722c4d14f22c50dce2d184131f86162429b432b85c60dcc195528f836e167c04992c8a00f1a0c94747f787960adc6bb44e189c24942253c7f7200e2a248e48c15094e4d3c60d528b87964bea803c4a726691fde2538c1b26a2300449a87f70382070c54489ff0156027c73e47f7a00e2e24066935d0fee129c60d900717124a2c60580b9126a47942b88a88a517125c4ff935118022d249458c1f0b6a0f14969535d8fee401c5c48c0f094e306c0588f4513fe141c27882c71bf51fde8038b89181e021c2538c1b26a2300449a82b526fe27fc15e8b4907823d141238c0b0b22313c1cd881d0fee3d3c8b08665072a2f149c08c1f1e5a4d729c0c5b5236e042c38f537fa00e4bee0668b88a00f4d44600900705760adc4ff80b11691401e97d8c0b200e27fc2538c1b181e03d407984e91bf5401e97d8c0b26a230041e58087094e306c49a84f5254603b48db8763183e1f6480352fb853202cc05380d0a57f19b489b44a7a6fe306425389ff126a15845448157257e30548e4807b003606a497d8c0aa6ff16a48988c1f126a057c544937f182a144c8f78135058a2c4c3f2537fa6a2300492c88590e96129c4ff85a9126a06f41b58ecf070a4a7c1c682bd17124ccc5a480cf178a0f048645373856e2112253c4a7151216a42e585010ae6300a253d10316924afc60a83dd2392498c1e280871816307c607859d102619b424588550ff2129c27286d49f7318547dc536d859a3d2a0aac1550e494d4649a936d26a2306a9b6c3b70b52066495181aaa6a30edc49a935126bb442c60a5351a6a2159c5445351876e0f7460a934f82be154c60c53358ae2306a995c6e30dbe17ea89bc3a5226e0f6298dc3a301224c6c965426f878a16d40a2826ea6531cbc39252fd822a1dd467352138a72484c29a52fb8b52173460792fb16924c443958c1ea5f71ffc60a92bf82be155460c52b983660e7c2d09092a54f01b40c552318b4e1c940aa87268be70e8c1b593670be53d8e01180492462080a402c0690035113622684f9100a3d8a8ffc02508b601248ff52a380f600ec007513588be44d28eac2bd25a2475294ec5a7078a06ac0cc91eb00f6003a0aac63f0e3a195c0aa46c382320d94968819a87170e2c32b86c30d1949be32b86410bf5496e1d28b9f1eca235a2e7c5a509fe173a91bc0f520f93d4e82f86e88cb3196403f8494801f003c7a95225801e4dfa8f2c00f25f9432600790c8a3c3003c92d516f801e45ba8e6c00f265539ce0078e729047003c4115193801e4bea5aec00f16b939f60078e7c969b003c5a65169801e4a8a3b2c00f0ec9458e00792b8a1db003c87650d9801e4362897c00f26514476007929ca217003c937505d801e41721c5c00f07154416007912e858b003c1624131801e04c2880c00f23c104d60078134a12f003c8b4508f801e4472733c00f1ccd418e0079062a037003c80d44ab801e12aa2fdc00f0bf5006e007801aa0a7116c953500387e64d3a7f0c62b0092008c7f0820320060d8c02d50038c0a44043a84fe18092181401187930f2e3fb485b81e506d2016a141c28326e5) (ReplayFast.packedGroup 6 0xedc1d985e7001a005c2fc81d32486132c36788811bda37344738da904be36d2473c8e704be37840b68cf091cf38140b68d0a9103074c76d8e871102372a46ecd8f04be362a462c5e507d9220612f87148bcb075c0ec85e507351c2e9c483018d724e1a0b7c9f91b0605bc18085e587c24432180d24311020edc1d985f50bce003400b85f902960c0436785e51192218c44588e70b9e1a346e2816d1a6d17961d98301002e0edc006814b11020fbc1ab839d06ea23742f288c511d623046e688990b421c2c16f88530f6a46a474288ac91d717d42f386870232179c2fc86cf001a004c6e28daf21ae362412e8d428bcb179c2fc86cf002e00340a585f5002621a449488eb0b9e05a434680c712323d4404c85e51239237600b800d029617d42f381d30026299c46e886911d6173c34680c7123202646b14a6783a6179c2fc86cf1b9a3a1a46ec5e70bf21b3c0e981191b4e369486b8d8924510c0644083ef06ae0edc1d9839d0bce17e4367837511ba0c046b985f50bce1a1c79a48dd924622dc87d88dd134a24cc08c85a105be299a180c301119135ce6e681b511cd0c060da889482df27e41d983b71b0622041ce816f07c20c041ab800d002e01b41ba84cb124e179c2fc86cf13f20e742fa81d3118a35cc6d88dcd11ce362408c868d1b4936c60e98e86918b2314481871511da168416f86b914cd35ce2fa85e7001a004c6b98dcd060636d412e88e71b121a346a1c0c71a8536260da85cf21f535ce2f385f90d9e17d46b986871da535ce2f385f90d9e09740788d889a8b046447043018bce003400b85f903a6004c05f886310d221941c084cb10ba1b3c86b81191a8a369c12e8db082df0034009816f017e218c444922b10ae1d242d0886510d217d42f385f903a63eac34381f51ae6435c1804d739cd23abc12e8d7282df17d42f3800d002e074c0b7806d0d0e052c7348eaf1b6e1c5412e80f11ae505be0b78faa86033b4c74182fd1f2105be2fa85e70bf21a1c0fa806d001a005c0a58ddb03a605bc44a82fd06023a0a6edc1d31bb605f444a4881910249526edcdb71b8a0bfc6d24881876e0ecc2f3800d002e17e46ed83e10996491c36788809bb700340098fab1bb603c405f5247876e0ecc006801707c2132c948892911d6491c97052918bce17e436781d3214549561db83b303aa003400b81d3252223ac46282332486132c92a888ca5230edc1d985e703aa003400b85f903a608cc92183e109961b3c4409247252122060e98880a5234b8446092551251491e2fa85e703a6491a92ac5f50bce04643438d98a48f1a1c4674d8393f2360c923524383aa074c9214ddb8bea3c7c6ed5247876e003400980d3017e0ecc92a92471f56376e2fc81d31aae383c6ed88cf03ea23ac17f8e42a48f0edc1d9800d002e074c1c084cb1aae366446787149b0727e41d983b7001a004c06980bf0bce17e43679255248e036c88b8d82a4ab17d42f38686a48f179c2fc86cf248b445c76948e78d72239a8f0c1d703b20ed41cd5117924e1ae44d450fb92461ae44d250d791121ae443450058d060f0c7f84f719ee222527d2cfa5038206d44664fa591ba06cc4a34f718242222a663c17102f605f466348d38232234a70fc9510366239a6fec86d0366218a061c3c1018537666f78dd9113937be0de81b1119937660db888a9b830d646654dbd8bea179c6ddcf4507821a147f84d8d857a23fa6aac0cd0d361c9a666c06d2219332e5f39246971f0f241e58906922f3cb47b2887a8f87046c08e88c8881b10343e18dc108b636ea3e1c449089e36f2206cccb1992110c666436d84ba1c5214ec3a90366424a0eec1dd06b60d6444e41dd912a0d7c48a41a58b2a248a047c4fb0ba1014606985f50bce00340ec81d30026023c02881dd0d5e069414e832923c20cb41df83b3017e060c6a38d4d0d0e355c206825f1a9608bc37c8d54853b249c069800d0026074c047805103ba0db405f81a5053a01cc1a380c305de1bac3ca80bb0ae237323cad37f0e651bae27d908686db351c17f8d4c853b0694069800d02ba01d20d2c1d303aa01440ee808f066606946a38d491a9a32c430782ff004607943c2878d104e42dc80891171aa2356c21e8441240d0696069805103ba1abc0068013017e478449381d303aa08cc0068013017e0d1c0d2937f0539069635c85ef0bce17e40ec81d3059a25441b38dd121b20c0c0d28d90853b07540e982db0465077604780d3001a004c0ee86eb017e075c2fc85e7066601440ec81d506aa0e6c14e8d4d1a92074c6a389171a820bf40bb8b8f02c23ce40c590051aa240443c987950dfa3fb43e18d5521de0db411782bd1a952e3e44a888b111a1b2c3b588c0922f147c19185332142353c0c180310c2232c422f919721f51bae0ea805103b20d542f3800d03ae0764009882307360f1484841dd8026003402880d3011e356405f8013001a47849bf81d31bba384c0eb81d902ba0e6c0d28d9b05fa24541b5889480a3023c2f381d50bf20ccc1b8837506f201440ee86eb0d9e37bc0b38917045a08ac71e8ce30c5601241018827105a07546f785f50bde179c7e686871c5a390c22a87e8922f074c6ee80d3001a004c05f81d703b20e6c0d28d9b005a38040ea8def03a637742fa85ef0bce3f3471690110f263fb49b293808dd7034c00680130666)) (q (ReplayFast.packedGroup 6 0x252a060c1d703b2243a05ec8ff23c202f447f894b03ae076448780c1122224a615d888281830ad40e981d7116224a4470839d07760c0448883cb135216844999093127a22ea05ec0bd11fe47844a540bd91fe02f406683cf1292064c060894903260f3c0eb81d3056a26a42d089750cca48ac42b874924ae021c14683bb06023ca445d497583ae064c1e7814d001a005c0e982911e8e021c0a5830124ae1df442c874d0d5e1ccc851495f81be02ba4a4c2b50bea179c06688951b76238205ec8ff019a02f249ec93506f236a205ec3cf03a60ad405e80c111c20e8c4d48e0906ae332c743493786f221aa499c3a31b8124b61bf8db0817b0ad40eb81d307820a3405e8ff10bea179c44a868491630f0445848a98bde179c45449298bea179c0eb81d3051a48fc7f849238a02172a2e7c5a7112a17d42f385ce8d13267c0dd88e08b9f1cac38e85cf0d1124862f785e703aa074c03682371152172a489c59f2591222e4458fa51139240e2f785e71f5636bc88648f5a3c205ba476c5f50bde355244ac88303130d1c0c4485d86b20b7c5c3418991c244c40c488cb03ae07641cd83c300a2034c0068013017e0e7447680c103aa165444a885d1a9206843ba87d5103a0e141ec8c4f066e24b242ec5950122217447a934f079216ec2bb432383ae074c19148eda26217bc2fc85e70bea4baa465c94901a6070c8e948c987464aa2460cf1f0709211e15c8846913323848ec88fe912b233447791d712792176465809111d907761e481dc8f870ea4928435586d60d9c44a40c1801a004c15a8355118a401406046c387461b0a29fc92b079a24221aac1d703a60ad41aa88c507860a321aac1d703a60ee4146816e86471a0c14a431b829a252a180c30112290c667578df3076623ba180c14d124624a447088c9222e0e8c6a188590e96156c9ad892102ce244a0eec15d126505363e1853f11c20c0418c81dd029a21740ea81d906360c8c1aa485d836606dc6db885c86ab074c49a83a3079248747348a668637059c6c1414d8bce003400b85f903a6053497c41dd83ba0f3c1e389f883bb1f0c29f83cf06360d540b381dc86ab0eec4fc431b86320c043e1853f11c20c6c6ed8eaf079206cc0b388988637179c00680170bf21b3c0a58f510e163a0218cc9f911c214fc3e1830111820dac18d83bb0632240a191c6e706a90c6e46085e7001a005c2fc86cf029624a47a881190e1636e218cc7c311820dac1e78e1f0a7e24dc470925d133225d44c885a50a26162c191857312bd0c063e188e106320c040d981b71b6a2172180c30106ae1f0c29f88e10bce003400b85f9118224dc4cc831b13221b3c0a58f50926f0f240b3893692331abc48c431b86ae23044cc89910a26168c0eb89f90b16433418d92c086331f0c4708319036622ea18cc7c30a7e2384006801706023cd40a5831913f13cd61ab88c11e6a26442f385f91ea21b3c18d89f89e6b26641e486e7126d0c063e1853f11c2179c00680170bf23cd4367814b1ea20c0279ac9f906320c6c7a888bb206e262a704c5ef0bce07540e98e089e3f0d9c1b089129c130ad47b947c382be14fe470853f036e38242f785f902ba1ba46da88828a7f38244d488e10a7e3c7c2d083cf11fe47543e188828a7f3c7c29f83c91d0d14fe1d18ecf14ce262c3579117028214fa78fc3611d0d3abe1dd8df29d0f057449a4e09917623844d489f90366056470483bb124d382647089a903660dac4fc85a107460f3c00b81d3078e1f0c46283850faa1dd47a78ce70e0e0454357832d06e205a23e1c5f50bde17e40668db526763f3444086e9069a37d47048e1101e603ec07b8d4d1c16448c66b430186021f0c98a4e818f8636e229fc1d903a614fa734c6af0faa4bf41964df383b2074c194c329064f4e141934ddb8b420e8c0eb81d903a60eec19483270d5e045438389ad10ae0ad43a48e81051936c60ec81d31b6136de2fa80130b46144c8bd86d48647003400b841324fe4c7c191814a9b6b17d42f780cd1f1536c619381411be536be03886529b53074c2f785e703aa3dca6d2c00d002602fc4658d8910d649ac47648699246070c43448c9919206ec4914d8990d606dc465436d802e00340a581d31bc238146cf836d1ab9222e7d2888b037622da6c1c93506be22ea6b9c1d31bea374412f85f51f563c7c707466b8cd635ca483c3c9079603344834d739a8e097c6a54d65918207044d24d459a8a06f40e0887e922f245c1c693329ac70b7c9994d4590ba070c45b4d438b264d22678c2b707a5299e97383d693330e8c9b39358932b0f2c93a491d932a24844cc85930d724d2248cc1151ea1236646586dd11b111fe240823108fd23ae2f785e703aa00340e9807511a7194c11b48ad8b263d523e1c7c31ee222b23e1c7c311a62472473d1ed1b6906be2da81ae918b252c6c6888283bb0774489892b06ca2262440c91111fe0adc4a544cb899623fa1f7c5010da905be0b7818983ae07641dc839a82df179c2fc83ef02de27e41d983b707c222043678189222e22ec6e58d45124d22061c0816e8313003400b8189029505be47f816f07cd132e4d4866d12e105be1f7816f07660edc2fc8fab03ea17bc2f3800d03a6004c88b8653099601c405f45e586d204646dc44cb899609941308e608997359412f8d6c87df05bc2f288c507de) (q (ReplayFast.packedGroup 6 0x3aba080c4c31bbe3fdc71781010446380a080c4c31bbe08a467282131be236740ba80210092327c650817908a615042a2854300b61d3c41391fd2022392419981011c7211dc3bd8227097212b40c5929a8203012402d874f2082210441390110666123414d83f3056a073c27284d9044e062c0b48f9b020203fc39d8087096a064494d858d0f95130e6ce84c31be2086470185491c72103c7f48d5b1c5e18bc12e802d01ae05d402580550ea23fb4877863d843a38522a4cd9d098637c42a482191c0618f4317804f01ca11940ba89bb043a062a31ecd9d0a920864701847b19ca03940ba821d1e72271a2a4c4e50432380c31e81d5005a185c0698549088211ec2368ce501fe38bc0ba804b242e1e1c8af8e49006e392c32b86630992406c34245498432380c2a4862f843e33922a4c0d309ca00b4027846502ea03fc00087af0ea200dc7f6936489870174701822f19ca130c717846d10a23fa471c822d1c2a11942a444c380ba380c1178ce5005a0bf471c80fb081e356c0ba84530092016c901874f006e20a4004920c85fb0174701822f19ca0bf422780d301e638ac90b8d5b0ea239247f682ab219e078c01b42fd80ba380c0fc8e3f045e339423281f91c7e0174701822f19ca08b470a817f0046012402d87510e9e3fb44139041224a392c17e8d9d1eae11b47178829091a210403d84c285fb07e471f805d1c0608b470a822f19ca008c024817f00b61d3c82087511fda0bf40f285d30c16212401b82991fee38bc42084db20b5152602e8e03045e3394011804902fe016c3a790410a8220ec4e544c38532136c6ad8e492406433c01b41f98986356c2a48ce508c6017470180f3007e18ac302864d105e20b47f690eb1c5e11bc03a822b1c2a409c0fc45498986356c02e8e0301e618142338da3053241fa261c05d193e328422c8ce50092119c06c91411f1d116602e8f311c0507e60c18d9c80bb1524717805d19ca1164711924f1c7e487c724829f03f2034c07880af1ab507e622c8e2300ba33942a48e2f007207e222cc05d19ca116471c80f90985116602e8ce50a9238bc22c8e491cf6110423a92211c7e443c6ad445980ba33942a48e2f0c5e11649108d5b006603c48788e3f08ea3e9222cc5491c5e110422c8fe71c7d130e018805d19ca15247178fe91b8238fc72484c3102e3fb4417845d1ac1130e12a825f04ba00dc6ad84c31d6501767a38e2308be1a8c71f8f471c46184402485491c5e3fa471c80e51f2247fc9178e49092e126412a805d006d1a8e7a38e230c2201242a48e2f0c56118462686a3108600dc14c92231c913d1e01180490a9238bc7a38e3f0c0a18ac7d58dd71c9239ec220846b087638e27d5c0230f26209c7f68ff522aa4d942208d5b0f5e00da7a3c54913973fdc71746a38c5611847a088271fe915260268ff113961a8c672844f089238e4711840f1ab6097406b92010a923922351c9cb0d46111471146a393961a8c2258e388d473fc430b89cb08820134905840f006e356c0f18785104e375c3518e4893973fc415a81db1e8e33947d58e3908fa272c711920b081e00dc148866b16ad272e7f88f4719ca272c1188e149e8f3fc431a804d0046401471c8f471ab600a406b91090c163dc414c803720b7433c724500580463fc431a804d1cde03947248e2b0c6e1d443a78fed104e4d941008037053243e27a3c0231fe2103c7118611200a1e143f09365207e449c01b8255092e3d1a802c0f521153fc60268e3f0c0a416c8028ce5004610ec0148ff11c71401671f905b0c6a3eac71c91072009416e2288e3ea00b38fc2288ff19ab618d47f88ce51fea209c7a0829901ea41fa7fac60521c13fc6302863521d643827d5c6351f5638fc30290f5220e20b48758d5a9f573eac6ad803321d603c43c287e1225a388c23d87af006e08c4305936504be385401681e11b3a0bfc7ab8e4a9f5739bc72492211c4611ec31a91071c7e18dc91090a71c45272e4e58635009a396c3c987eb0406492c41d4fa580ea08c40c18e151397272c6ce41f9856a076c0fc924f08de01d40c382349f2303947b8ce2b20b647f27a3d23701ea1a2c8f580c49e6b189c0ea80e508ce193441890b7254600040ba8d9c9e6308ac757c6fd1c293a9e0ba92a31b393a1e03f84b11fe9131e28984c715f13a061e29292839300940e44e69804a117c8b34dfd85aa44ca173c39f05cd211e27888469bdf37bc6fe4dbd818236f24d1c59f1345258e22989628fe301243f8432387860c8a70fc347253938260d993589be7168c7534ddb830a451a576c3a326bd19662538aec896f12dc32c4dc188e639ea134c3a704d107ee0e781fa9b770ee48be42e787920b9a6b5d2bd1ad536e61de90c883bf0e7c0ef4271836609c239ec3630e7907161d7927c805300a40e24db1878641c26d7c37f265936a699587249aab0ee40aac72d02aa22aa6a2c733203d264683f91c892eb145c29b49498e5648c243fc3c30d063cc205ec8ff018202f2431c86d10c605340dd887e927b222c6ec80cd029a21b2494cd4510da41ac4a340bd925202f447f89f9056a36f41da890d019a0c6e15a8dbd0636232c43f886d0376218a18dc2b51b7a0c6a486c8c7121206ec0a6890c925302f447f81d703a60ad48f089291162252c34480c1029924a68f0892892670f044fc49299252) (ReplayFast.packedGroup 6 0xb403bc4b51bbd01160148044805b00a422c8e3e805300b46728029013637c2016c02d1c2a01dc1138dde80ef00a46f8802d1c2a01741168e02805b00a46f8801f1c46009401680770f2e42dc9034077805237c400f8e23004a465c03c8ddf005237c4024801f1c46009403b8e2f1fd243fc71c8e4b01ca174c3048201013a00da072c01f1c46410c01784990936367401b93791ab501de0148df1003e388c01280770fe61d649034077805237c48088335091a0a6403c8ddf1076210403b8037219e1ca203bc049003e388c01281cf0c124d4c82180770ea2481a04ec299005237c411190cf24e2380a03bc5bd03a6007c71183f1193e3284203802f1b3a0394020873900ee003a03cc0291be2012400f8e23004a327c6508611005a1e9c6ce80790ea21d3c7da8fed104e4104893924d248207942cb82f105f6027471c8fe91c5e1234808883b1082090419b850d0b7a122c40a40e58a1e041c2c1409d803e388c8938497005237c402e8e0300923bbc8298d5b006e00ec1414079805237c400f8e23005a0094903402d803e117c7114029803e388c10f8ce508be00b46ce801f1c46084c6ef8611043e339410c8e0303aa01e4717804b0052132203cc02d1b3a007c71182191c06084c6ef81d51fd24a8c71c92211ab500b600f8e23043e339410e8e150426377c526878d216e02747178fe91c7200b422d8078813b112480a402d9c7233940728196803f007c672802d1c7e027410f8df0813b00b471f801f19ca026e11782291c0601746ef402d813a377c00f8ce5020211e471c8441013638bc314802d03f237c40ea82172546380c8838d5a813b040400f8ce5005a1bdc725853321aa472c1928f4500e6053a04dc01f19ca493c23781011c7d007e0918e3f139600b40918e3f0322377c1138e150086084c6f88049039e05fc0e98115193e32841f984532546003c6ad80770106007c379873b1e4605e43a8874f0a861d7c4139011066e0cd439a85312286454c23b84971c72036404d809d075a09041c94191824638fc0c889ca832f08647014191832e37c40ea802d024638fc0e384970046013c0218109043a385400d9209032201dc3a88e4b0ebe3d5c23b8e3903aa08649518e031ab6415c8954197805a048c71f81c70c2e010c1068e3908ee12b40cb420d8046048c17e8e3e838f008c01681231c7e185c02190f7084e38bc23b8e39038e0bf46f841c7805a048c71f804321ee38bc86a8e4b0c7a0646307802324120bfc8ae4123805a09ec0918df1038e38e40c881231be20834717843b0502380a0e3c101088200b425e84bb1ab600dc0e38ddf240605ac11041c78536048e080802d0966048c3a88fed09ae104c0e384bd0976356c01b81e31bb6377a0e3c10109ae104c091874f104e3d0414c84b3009e00b402181c71bbe0c747fe8f451bfa33bc0a941c7824642dc418862b020211048b5412380920404220802d0246377c011805b02d6071c13d82218212010c20984bd0972359c81141c783f238e2091c4b3020211040168625063a088470187f11ab6135c20984bd024638e40b581c689af09ec01644b38202110470a8fe11bbe00b437c8e4b021243548e58f45241d10ee37e862e84f7435413d420d83aa0404220802d0876392431384b31c0608346ef916b106242dc10a8e1502fe1bcc264d2a31ab512ce080846b1c7210ec72486270c92110401680e50966000437e86f7216e38547258e4f10620c8429986d10c9a1c342ff803689670754016804302fe3854084834922c63f5a21dc02d087614cc13d443b84f61bf470a82151c060404220802d0086188486a8497087600dc82e8e53096640a221dc5ff041e377c011936504be1e247f68837105e19c42ed864c820300b47ab827a805b00b470185491c2a13240808e3f005a380c2a48e150c0210ec6728d9d193e328430286631be2012487284d68cc700b470185490c5f085470a46018c56130a2a4c1010dfa38fa264c2211bbd130e10a8df088cf3f646f8443b805a380c08080459e6238fa016c101008a00b42618dde84f71bdc7254045805a377c0808e3f1b3a33940108467099238bc2348df119ca38fc13d8549008a1904724427b99ca37c40248e3f0c4a074c71c843b01ca18042ff80591c9600dc3a7882726d6392413d86410cae36a47e644c999ca119c6f881011c7e36740108455099238e4737843b1c9218042ff8e4b006e09ec72744c9820238fc22a84671be201246ce8021005a377c0228e49099200dc31787e8899318940808e3f0976195c34286f71c9e1c3472540458c560124022829f108644242ff8d5b006e132414492368c5f20c485b90608a9311ac7f245459c9e09ec7254467820238fc01681918322377a1c5c46701ca00040b9820f1c2900b60808e3f1b3a00b402e86051be2151467286a3006e18742a4882f1fda455440b91ed1ab60954725803f0992198c91b838b1c723cd4724454999ca38fc2a4862f1c5d152602e8df11c7e19243bf85490c920ac487c46a399ca01746f88e3f005a076c15a93651fda20bc3178e2f0c921dfc8b586271c92485479f462f88aa37522a2c05d1be238fc3178fed105e39dc2a28e2e8c5f455440b93651ab6095401b84c92165152641e8e488a8b18a4228916a89b34d9412f87aa898738fc25ac2251d5d0a6e6f88191841e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36946c6886a832f00bc0b781d9001a004c47788cd019a065c46280bf24d507665c7853e839f073c4fc802f02de014443688cd11de003400b81d312060de41b8889d122a0f1c0a5811911ba367c3898d98839f0f2c017816f00a2003400b89f902ba065c46388e911220dac0e783bf0296241408c88811b1d073e017816f078e0dc46b94197805e05bc2fa85e7001a074c00980cd10ca231405f88950d0e233c6a54191838e065c0e38191005e03044a882550bde179c2fc81d9017a45bc8a28300838f00bc47a4197832203042f785e7001a005c2fc81d911c225440cb8dd9127a22744318909079a24ac6da916f0d9e0d34180814b0d7217920cbc15d032200bc06089510bde179c00680170bf2076449583cd121203342c4815f25d20c6c4a183010d9e1ba436e86b91db1064606083cf11c205340c8888b037607720c8c02f018205341e78255017a3d9a0bfc3bf0da5041e08381c11aca223433688a482f323bc4a8866d1271041e4d288fd0cda25b2080c3bd1e4100be01782d90bce17e42f785f5020205fc9754101832205e44c0894b005e0ad42dd819711c20e8c2ca81c712220f2c2bb810109d2041c4b841c7859e00ba080c8e10b2a0e8c2dd92a902020f642bb811512e21f5427284ed0eea25640d08087268215944c54197868e05e20c8c179129605fc1a3868882ff44c40bcc5f50bde00bc167869b12961c9c399802f029a03ec843412b8e5623b2091c3ff1a9d041e05a8322820323846bb88fe81fb0fe41ff849c81cb164c62740c38776417a03cc5a9001a004c0d580c310b500be4418895056a179c2fc89a9005e01e44a581c3036e06f44cf88e1117616a47b6815d124e445c36789351e3e0f244c989ad131616748e4813b12e214ec25e85ca80f300bc44185f900f2267c9bf88e10362262445d4079837201e2017c895135200bc1d283b1129601e69bf88e0805f22544d48883056a03944cf80fd129605342d4802f0356045403c8f4512e216748da89271eda129445d898b06d63ddc92c4079856a225444180e5133e03f44a5802f00f20b6a017c14d13521c042fa85e70bf2074c1de83c1124e445c367868700a223fc64d8ddd1c8624d412c88c1079200ba07ec883112a179c00685f9002627e41d983b7076a445c36788e1017e23fc0488d5881cb03944a5937f13f223840c680e5129622544d48701110617d42f381d5001a074c00983df07660ed44938687017e014447f8899126a02443b982df1aae351c6a68d4904b20cdc2ec40e5912a26a42c98883056a03941ec87db0ff6313c4c040e5879e16fc1e59325122102760a688ca81370d9c1d28f6f205a0e3478640798bde179c2fc81d921b101de1de892c80bb0d9c4d640458b2644da017c2df208d00b60f693628057010429d402983e6473200fc0291c7e007c711845d0052007c016802b090e00b4017801f0052120c015402f805e380c0148e3f008a18047574045805e380c00f8e23005a339401280291c7e01143c987971f6a42dc91686fd0ad6385404e805a808b00a471f802d19ca1bdc725802f1c0603ec022805d1ab61bcc0b5817f02ea38546ce809d064208540848df11e82080c14c833301a23ffc004854b02a247bc850405d805e380c0168ce5005238fc89f907b26f637c2022c01f1c4600a485d8e3e805f01146f8802d19ca007c711805d005238fc4178fb503aa180c0178d9d00ee035c264407780ba20bc00f8e23005a339441890b71fda01146f881d5000244d47538e151ab6083c0958dde80bb00a471f801f1c46358472480451be21bf48b98e14808b007c711802d19ca00a471f8603009201744218ddf1c92074c0228e2f0fc61bdc6ce8e4b2396188c03b87e9006e49bc1438279069d01de0168ce5003e388c0148e3f00ba377c0e98049106242dc8a687f11d4e356a022c02d0052007c91a802a805b00a471f80451c0600b46f8805d00ed00b60228e03005600a471f801f1c4601e43148e2f08e638e404d803709321304016409b805238fc01580790c5238bc23986271c9200a471f86f70a8901e600f8e23005238fc03c86030c9a007c71180291c7e180c4178fb52186147c37b802f1c9636740c18e5b02121e3c6ef4079803e388c018802d8422377a015c0291c7e3abc0808e2f00f2041c00f8e23005238fc301802d19ca026c7da80e5006e00ac6ad864d106242dc4168827004a48ec24b922d0a3e3fb40918ddf189a49040f28e0304aa19b417780fd042a31542858df11b76378a091c1011c5e007c71180291c7e00b467281231c96026c7da922d0a3e0c7c8ef8fe481cb048c72580291c7e007c711802d19ca009404d8fb52476125c916851f01ca393a091c02d19ca007c711809b1f6a43fa083c029020e38fa03cc0791c9d041e315846680f300b4672801f1c4600a471f802501363ed491d8e390936356c81a8037092e48b430181071c92189c326882d1062209c85b807b00f2377c0e99051007a4dd414480c71c06464c9b58d9d071637c203ccfed003e388c0148e3f0c06079435e8e4b0e1a01e2083c1011cf638ba080c0291c7e007c711802d06863392072c70d2229027602484c2813720bc00f8e23005a33940148e3f1ac2392473d83431c5d01e67da8fed224e493492084970a3e09547cf402d805238fc0168df104363aba016c0291c7e) (ReplayFast.packedGroup 6 0x247a1a7c55512c90bee17d831e8513104c14486af25124c7c332938320410d1e15d88448687421c46d855511a90cde1b08ece86471b5443c856b0aaa217c0af887c85370a6c18c907506450cd642a87f909510c8e14d886f0a021b544a08323113e155419a4323853621bc28086d50ad6250214dc29b20ea253214dc323129a260c80b86910e5e13ec27283f307ea0cdc4bb91a50e0223440c685a109be20043ba829b0b7a25a40af8e85114e25940d8926c866f405c34884e507e20fcc1fa83370b3e024c25187f51f76137a19bd1a511c50cd60af8944864700bc4a6431f87e20fd4576859f0ecd0c764498f7911350c6e1b58ece8633140444243018d6e3d5217ec8b30aaa22ba17dc98312e613ac44242f18b4a3f52175c3b320bd0726308845f039109de13b830a858b0d9c48b410d895a0434804429b87ea0fdc3e342898b564c543a6811510ae390480c428386c20d8c1ae8a6e82470e9494b934881fb03f40914281809a111487190df249909ee25d90b884f31c0c17786b90da2384a111c3cb057615da110c7331c75071615c8241082a1f440e2400d877216c40064155802e052c0a880a506a100360068154842f00346aa4215801a36a2109c00d254508460068804841f0034995420d801a25220fcc00d1891077600689528147003405141d9801a0baa007c00d001d075e006922483ab00348f241d3801a36e20e7c00d1ce5072e0068528838f00348c941a5801a32d20d1c00d16b9065e0068e7c832300345a64189801a45a20bcc00d0ec905be0069162829b00348974135801a4472098c00d221504ae00682c4820f003409840c7801a4402060c00d026902fe0069096817b0034847409d801a441203cc00d1ccd01de006881880a3003480d402f801a12aa00dc00d0bf5005e006801a802729fc52482b714b5003601781d703a6005c9bf800d1162033444080790b7e02fc00b937f0e66179c05f85f9002e01e4006801300ee1b3c036816b01a600bc0ea81d31cca3a446858edb0046012402a870b0ea204ec7f688e6802716fc9bf802f03ae074c45885f50bce004c04e8051077a3c843468ed7020e05e2028c02f0bce17e436780511db502762df879480a337340e0809d12a1004e2df937f005e3d9a006c0790b7e02fc00b937f005e179c2fc80bd001a24cc009892913f20ef43678e0121ae37b402883831b0635ca009c017017e01e405e937f0b7e00bc7b385e7017e17e400b80770d9e003403c80bd0b7e00bc0e188691112435c1b38593135a3ac41e48936801b005c03c80bf017a16fc9bf8951005e179c00681d70bf2004c41186cf013a1ccc76d407980f2005c060937f005e075c0e988b1019a2202060c017017b4dfc05e8255118901e64cf80170b5200bc2f785e703aa074c06089211ee6061403c81870dd6234a060c01726fe00bc4fc83bd0182240c6da834d032d030605f8017005e27e41de88eb210e179c2fc86cf0bea00bc6de868709f6132c92240bf868e005a04ec6b91229005e01788f511c2252c0c8809d017e031c0a6801703120d5200bc12b005e3814060800d002e074c0c4814b1b1e1c5466988cf259205bc0d2412b825606261df89f882570d5400680170296249c05e81d302de09740958d8a82df0e8c1eb87d50eea4b240cd8595023222da0a6c09d017e031c01781d30e6638146f080bd02de26a2095c1191175031e4a5800d00260534060812b0312068c0634189829a00bc060872b0b9e0efc1b6412b912a053205fc12b0312053405f8895005e07540e9806d046e22a407f40bf829a03040068013018e02fc0d1c4ff2231062609581c7119a02740e989510762062404392570efa21647af874d173e0c04357893f06fe4d1a0c4c951005e074c0c4837f0632333433592e310d906264a8802f0bce17e40e989150d9e1ae47008ddd1ab2097405e412b813a064401785ef0bce07542fc81d31ee60d5c1bc837f0256057c374801f126a23641d183d70faa3d3c36e891d032e2252095c5ef0bf224ac0af812b128505be12e825f25c104ae37486dd003d027604e81a3025600bc060816f0312073c43641c7805e03040b7818910da169c490412b831200bc060816f10da04ac44541a3813a068c0e3802f0bde179c0ea81d31bde22747b991d3128e07644958def113a23341bf891505be25441bf89150d72179c2fc86cf06ae168401785ef03aa074c89d90fd127e045436a853b2152061c11b41a3805e23d404e88cd0322005c0fc81a3113a07740b48db70ad624fa0d1c5bf12a21c041d8818d005e033448480d30bce07542fc81d302d63334036815d06fe072c1ab82371256245436787810f0622a416f86b91fda1d4c07f8087041a068c2ec82410179068e2d083b10ee61ec442681a3060e19dc08f9364841b00bc0ea81d31a0e39847468023009201520fcc02f1116073e666837f06f2065a04ec191005e0f3c04e81cf11c205340dd888b134a0334666837f0b42243487d8357135a0adc05e41cf813a077404e83cf13f20efc0cbc02f019a17d42f785f912061a6c1c18a370e51027604e83cf041902761e7809c832300bc0c8816f032e073c0fc81d9041a02760c4809c841b225443141f98322065c0e781dd805e36d41a6890283b321b40ae8dd8839f00bc0b7894b0792241c6c44197805e073c0cb83c9120e)) (q (ReplayFast.packedGroup 6 0x40cc04382bb079644dc33285a50b124bcc2694589944a3d1459081bd253e1f543ba8ce7022a168481980870fb21d8c15d83cb1eaa1abc89b866509ca4a042c445c1826a1c922c4c1bd07960aec18f930917a907ee8fb92e88007000c0fd40078006001a2c0c0030e6d156620d853a8a330fe451281bd095214642a1cc67259e2dba28cca250a3228940de8c6702b62ec228cc1bd0a862c846338bb10b3a0aec1b5805d1d9e14645fb454387960f245698b8503570f040d543f9957e150c1fc8c3c8a1f06c4942926d16c90fe6287891b095103f607e83f88a1f2894590855918ce06c404684c70a1e2dba2accb21095228940d893290e5e405c83f80d1247235740048081257a17842e6809320de0bac2d18c5d029e22fa2a5c4fb051115263b092568a8712a48d28c3c8717184c1c545298b423ca2292c3c91709088e63b8bb10b76088a28cc4a51901145e63b91d716dd143e98b8f7902d113762dd8aae89af2d948eb8c6e898f05645fb44b5a58e3d4a255c4f518cd12a68688c888943201c56f443b877222ac3969219161a18c4392405d8d7201720d5c5a9033206ac01d807b03450fde943919b00f6065a1facdc722c10fce2c0857f0bb23d34183431986d60c62194c3bb03d20b8c19443dd8b260f721f8c63f24724ba417192b087bb204c7d99282802b16843b9884d002a48aa19ac247058e401a0fac51503e90a6e8e48c7e84ff16ac05184212031000e1fa83f3000610ec13f855b0ada0f742a1829b12ae25f419a84dd10fa1394274806f23ba104c4b443dd82be10ec2b888bc866b09fc21d800307e60fd419a43938c8a3f321c4c49102550cd627884dc865708548f88726863b1bd400f429b887615c42ad88b284ff000c21d81b5117a057c4cb855b087509de370872883cf1464356415b879647d20a6c11906d23dfa09cc7330175000e14d8003134104967c2885c8007000c47140b9873e4d6a001c0030aca2632053c0a70172005a064d263239206a40b7907e800b104c27e931f099d000e0018005019246142ad899a819300140648af90836056c00b85130b5e162c03f91c8819300142b68af9215a188409d8961035e135c82c40b38b5e04ac060831c800b15c446180b3236d000e1f883f50b26000c00285af094a15c444b80c90ada156c40387e50356228c4598855010e0f0498187f9111e12ac45340c9800a02ce2ad8529116500162b8850e8007000c0028139038602cc0648565024902ce0018139038600140b5851f2392152426392630166156428b4139800600142e9927b239224ec0d49263096904962a28878819325940af855312d1001606485c50726049409c8005007e02940cb413991f2154c0af88fa824b1ffc93d854b038623c2064c5c30b8a03242c983930e020fc41fb83f5000a021c25187f50ff21f241c487070d5e3f041f881250272324c29288f9014a49940a680d0824b164c2b28807123d03262c983f107ea21543fc84a3010e00168e485d28007164c1f883f50b12159406484a52336021c00188550ff2128425140038aca03242528139077a09fc195892f2336162424b816b0b26000c8a98861065a25041ab83a5243a1f6c4bc87fb2529000e17783f1000a000c2eb8d931c42049439f878d0df6204c70388f903ce09dc6e9427f8aca03248cd8087094a04e41de82ef0b12125c0b583f1000a000c2eb86af0bb632646c981250e7e1e3419a8d432312250447c81e71ba609fc50c43358b261c041f883f707ea213442a87c90ff2170425140c9866a1abc2c485930e060fc41fa86d10ffe0f748e4839d010e1c1c42a87f90952032433688f6866b16242c9855b0ba61ffc93d91c9215a021c4a288fb0cda0cd22edc03f20d116262c485d382be150e2ad85428b13057c8e485890b9f06a405381968b13156c4b4454b8ffe472426188668a932594439853fa392130e05584c28a2f14fc42f8871082606a48e491bd014e145c00b45458a8a3be2059c549017202cc053887d037e065c45945499f6242144a281c1038622cc43e8545835204b22a1c565130d14fe43e855310f114ce1ac8122825b04b426045298a2605148f7812a872719b41c9450f8aca22ba285c3c12181135e263813b035d132e40982b7182513261d2935a866b0fc41fa8335154d130e0ab84c18196005a25ac0a703aa0342259c6af0d1d12ae33684a8894313a44bc449d8b5a085a233c0c10fc9116608a8ef888770a6c4d044079f52084c8db43ff8b46468a1efc4ff0b950e4e1f883f50b3a1284409438b9096194a1b6ce7b23c50d5606580c11df10d462d291bf0b950d3e7a7877519ce24643a642fb8d961a3a14dc29b12b6157c14d82fb0ae6256a1a1c6b906ce16744d6431f87460d944198f28863306cc4cc429b8536140436a898d0aaa15ac17dc99702be22f214dc2fb0536139418c84fb12e60c7c47189831c3e0c8c4d5931112010c8e2d483c11fa6084c0d5431d8836479a17dc2fb223226aa17ec3951ee90bee17d908711c50bee36a829b06460bec0af898d036e496435b9183206e21643b58897111e1d2c94f85f706390bee17d86d506850bee191829b036e0d3c17e828905f625a217ec98724b240dc42c82fd0e9605742fb8930869f0a6c19186d5036e42241a792cf15da1dd43be87d510b24a7c2fb92591ebe24bc47c890b1ef2) (ReplayFast.packedGroup 6 0x1cb400845e5862e25bc55e45d786d64b4470442238446174e89880108b870e340f842f58f3a0e7c1e5824105ea1a9228bc0b7002d088e6448011144a088c0e181b9080e2bda111c549144a088c61e8b210a2e00441e18595144a31dc627881d0eea2bb463386830b2a40cc04382c7109d088e5129049144a152461e8b21074616541114549880e0042088c6a7022214721fcc67f0cf2006a14dc29b157a06f461d429b838606fc54941a98d5e04545c340e98d7a04745c34011991a28940748011053606a41fc8543856a14961c08a1287f30fe45b741a98536004415a8d39035114661b0928e835306a400880e9144a04fc28c8c3d036e2c8228cc0cf032e07ac09f815d056a30f41d28c191642131e1b08cca87ef0b7c1ae81f0835328940d4801085373224512801107ee131c28c829b164206e42e1429b87ee131c14d451997620ae45b744c781d23f2c1fbc011056a03a451281a907f22dbc1fb8c3d19122c840e184c701ca31da263c3a5103a2094479874b077605745fb8c19265e48721fcc2bd18790fde0748a25002204fc0d4cbb1057630f20c0c3a9034100460088c8c827f176c0ea40c98bc6413a008c0c90022246c0d4813f0326004407480c9144a1cbc8d986c521ce3a140c086d1018a131c6b641a981920044074901716aa4ca209fc0110192469459040c9802203a40648a2502ba30f409f83c9183104fe0ae81d5035204fc0db85a1074a0f643ec876318ee0d44991804f1eaa1abc0ae835105e20db457784210bba0fda09fc1b70b4230642a183c907f2462c7aa9137027e174c35786651dc214ea0d4c1d50a3206a4590451998ce057463b93110a320f245748323168914665908f6d0646146459f43f9836e16848c58f550d6e31721fbc181135a01741b08bc0819303240748a25187a0e945d88b21079616840db931b07b244dc7aa85d716de1f5433286af0d6e1dd4640903302820bce0439280819303a40088a2505e60fdc16d8c3d1eda0574255815707f2029c064885b0da206040c18d6d01aa341a1fcc3f900ba1674633451986862d6a1fccb7b17ba46ac59f43f78b5241fc7a142f381d200447b682f305b6264436881811c010bce008809d01d100460088c8883031ae435b8bec802300441e782f3144a06e41fc80e903022c8414dca2501d2146463b8b6f2622319a008c3f7053600440748a250a4a06dc0ea8b1f18ea176c0d48b6d26223192292ca250a4a2c7c03e86c917e9149603e8bf5074a05740ea8c75182e176c0d483c906b22db463283d30ffa10521fbc011144a0a6c0e1930e85370044074854905e5073e2dd8c768023073c00880e9144a0a6c0db8b1f175e0f2c0ae8157182e0fdc5b691ab18ca43cc064836117ea264c63f43f782ba305c3ff83f718fe31ac5fa429b944a01f45fa8baf07960e94292815d163e305c1ac83d30faa3d3c83f8f2d053514961e585a100fa01745fa41cf802228940e181cf202512ae1e58524839f073c0088a25038612ac2eb8b20895728940e18593074a3d1425582228bb70f0457041cf877603a40ab87330e4a1c9c1ed863f039e0dfc0f484b5027a26122ebc6c917ed174e3648bdc830307540c08b208a93289461d81b915ee30bc2a48b4b262230a42c4c1a903a90fe61798011191228940dc8b2107f203a40ab85890b9f029c7d845898b1228922e2c27105d9162693d85890aca2ea22c4cc6723562dba0e2c2d30031004617980e9144a30ec5c681b915ee16245a581c51852034400880c9186516261798a25187606e457b80e90a931ffc61942f385e630f464485490b12170e2c98a2518ee313c59091d7103a3d3c403936d167d1626074927b0a9715946404549876a3e8c07445198b9e3ec2287ced5189d135e2c985c71f66204a250c85305be467a179c4a1187a322407480d120fe020c7d882f3076a3d6c068907f01063ec416982f38b26289463b8c4f103a3d3c590922b0aca199417984d6898f131c04a80931591131e5ad8091161507160e28c2e894330f46338a25191213d45d891ab16de0fe459080930a910fe61da80e902ae05740c083f720c641fc1cd869d04fa31ec138c5eb0be23e2a0c0c137016e1a72074c0e9191904267a292ba81d32afc25484a104e20fe451281bd16de03a408487d50eea4a145904109857a06f492f40e9944a2dbc15e81bd01d2058c053885b022a0dac1c287d70ee20604029835081d305e451282bd037a0f3c0b4836b070604241c290851b221f64043876302ea03a2250c27107f228940de854284e30fe42878271048e28947a2851909420f2460c824701863d140de84c7164114660de83a50a3112867a28247144a0b1c250836b074a06f41ec87d51e8a0f3c59088f307762d62250c0c30a960e940de83d90faa3d3c26384a08a97168459042718952143c1fc8323048e28940de83a504e2146615a8b21098e0dac06181e919963062138c247037a2c842d082710a320f241b583850faa1dd45768bdd0186301a28cc1bd2316319a287cbb10b120fe428c84a9144a0aec0de929f0faa1f643ba87630b8a31dc2e18b210b422084287854b16a51716068907f0c8e47bc84290ab0a562f641b68aef06a1170e02993228b1314641fc84a9176228947a28b21037a4a7c3ea87751c1216242a58c808b1328947a28b21037a4a7c3ea87750b42))) (q (q (ReplayFast.packedGroup 6 0x16fc1498513051a1424283927f168e4282146c029051a00a41c082d3168e41fc03a8cd4852716bc014837b06ea0b4c1da85bf0a0e034483f824901060c9414984bf0b1516be014838109ee0a3616983b502ca16bc035822520c604ac03d828c8b5f0b4c9bb456380520dec1c08cef0bfd13de2b884f68a37062c86a848282ef4294662817719ad13de2df856288530a4c30f828c864b146c1cd422187560ea457e41a988d2117468b40298052282c19281a90852409411081c5064a16fc0148605256d10a6014815f1c190fce2d68428864b057c2df873303520c94365868f07e50c960148e0c85f70eec7be402982be0bec01481a9038a095419292730cee1594220841303d2389485f8de0864b0bec01481a90b7e1ccc34193190ced0bee0af8325005206a40e285bf05f60fce28987330d964c642d686790cfe14d429c820f0f7615440f38630864b00a433b42fb8b7e141c3008e3a81db191431c8484805300a40d480ed05f6088624b85130a3e06a417781c504aa16fc3998221218e104c712895524fe0c946f040ed805206a4076868d0d964c6433c867f041e1ca40f3818881db00a428980ed0b5a2d1c2c58083025503b62df85af03520eec39987250e4e1b8c5a390f90d3641941258f6a80530fcc27b84f10b2a0714627881d0eea3cec81980870ce206a408a85bf048e0eec81780cf00520a3415a82ab0e4e03b43994671838a0fcc1d1859509ee313c412874b07fa059c9ad8b888c4f0f241e58b8289ef159463843f38b5e07c62b28b1a81db20943a5881f0ec60eec1c280ed06ae021c99e41a98352282c33886f903e2189c1f985af03524bc427b81c50ebe207441287750e96444c05c815f0e7d1d7e2dd81c5250628ac3a986b90a66059c4fd46f9835216bc4ee467187e616b41e185af0ec9189e0d48a1c87e706a48fc41f193ea06a627b862703e206a40e2867107e61654627881d0eea1f0c96c9113022a4a640af8a8c8ce306a4618462783e206a40e2862707e61654627881d0eea4c34889815f15210fce2d781a915f507c65e681a9838a16bc27b83f309e22c5437c81f106ce19c43bb87750f6a1f5405c92db071a1d7c86381a925311d7e27a84f102ce3012338cf3b022a4a6433841f189e20d9c3af87750faa4b6c1c681f118e11d7e9868c7087fb0aec1fe46f987e611562788be887e7071422a859507e6313c412874b103a1dd457686f909ee3cec08a92990ebe02e4889816702be2a023afc5f702ce2eea37cc45507e61d7c0e28595189e20943a580b9103a1dd4986911302be1be23afc4550b2a07141f98c4f103a1dd4412874b074617dc0af8167177e4d5c53643f38b5e1dc41e187670ee21d7c22a81c502ce0fcc2b28c0c87e70d9c1e183a30b2a0f241fb82df0bee4a3c96487d30faa1f6c62b80871f061fec341868f0b8e1abc1f947718b7e1d7c22a859509ee07143b8816706ce1dcc60883c90bee4a3c3ea8c5b0eea239494c47739ebe1ae43a988570a6630143a487c28ee335143b88c7307ee30423b8d1830d7214cc606475f88aa13dc2d781c50ebe2fac1e187670aca2f923afc5950aca2f943a9816717b62ef404983c906c24b2222ac75f0b5e11541e187678b5a1d960af85130b16020c0b380d102ca484c8ac902e88ab16fc0e2873302be11523afc75f0eca16bc0e28b1b0b1e313c412874b0172059c32c47658b5e2b8a3afc5af16291d4e863938525311be60b38a8289ef13dc9a886f889db27ac27689ee8df3057c0e285bf0a121be239fc167136d1cee2ca858f163513de0e285bf0a1213dc0af86f88e73186432946f982ce1be2110c4f70b7e142411044f789e213dc623445582ce0e0c1418e16888f389c718844708aa386c01c8cdc8e6f106c241473580a21c7a230c73508c2111c59244619c52118466d47359c32387422a8cd88e2b48f44ec89c1023227c22d7c15f0b5d1b8624284810c2e10aa344c24b052516be2df87150a2616bc2c586e1038a3d142528f430a0e454433a828307061a248a78e0a8e171b7c38582ed263a083a38ac6e10ced1c2e2ef85e30bc20bb481846f985060e0c70546f3857629a2370c4070de5197632e86ad81061252141c6e105061ab2370c2830dc11bce7a2868d838a16fc338868c8dc30dac1b38a6c8d5b29fc1b48bb88d4730e45e786b717911a3639992b68d1315c44de4687a22226f233bc5650ae22702188c3990621133e340867b00351026267840909a519c627884f518b102de2b28bac814b029405b466ba01200d424146639f4e162a31ec41f254118c621a801a816f02dc095462b848e0b1c315462f87f23a02315c3c1107d145e05285168c4f159461646258ae21594556462182ca05ba302c4f109ea309a300cfc3143517be831839a838b059c2f783c11e8a071412380cf080e04ac05b9287034e010414a839b1e6609f22fdc2370beb0a3414886130f7d07162f785f502ca057c2ff85fb038917fe1e080d120fe00240aa869c8bf70594943906320fe433434e45f58bea057c2f783c10bf607040988565138117ee1e089b90262159c50345f986b6358a2fac5ef0386057c1e081311c1917be0af85ef13ba06d44e345ef82be06e40df8a408bd7179c39287270c7e088c00883b90bd6057490c91ad1fd61aa481587308bd700442f385bf1b6216b42f245e78446) (ReplayFast.packedGroup 6 0x4a43d3810500520fd433a81d7037e19da33ac1290b6e19d434389b3037228ba33ac1290ae219d438485ee8b6f05941dc872d233a22ac3928b0d0dbe16da384c591075e19b438491ab10aa26bc3fc809922c226fa1fac0290bf60fd43dfc1d70f7715c43d845fb85b246b21fac0290bf615c45638a570f1e4c1c558866d07e917ee0b284c102ce20ac1da82d70142018c0f585fa8f63159455c47ab98da101c58747a7958e271c3cbd1ab14ad1a1e0da81bf139919d64d881b9145917be52181b91391127627a8686842f16d410b428d880e075c6314105820a0a4a044c089000504162f7849d051a1e5c0828095176e0f9e2c883e6820b1e5c1468105093a00a433a89e68f2f0a34082812916690a36014849d020a0a3438c91ab0ae22b1a38cc1290ae2295a146c28d145619d6046867703ae15c44d7428d82522782082c0290e320edc24e80cb07d204c4095816501561a74804810505ae03ec34580fc820b00a438c849d020a0edc065812b01561a740208167105619d403282370bea15c41464719893a04142a085710e31041608282d90051041633a849d0052059c08283b701960fa40988019025605941ab8065015620ac0d6869d01fe16146ed9009046e11c42fa85510d161b5c6fb86250b761a3440d8fbb0f7213a414f8341094d041624e85410ae22b1c558810514811e0e2b88a688f03129453147198e32298233ac7830b7e13dc01487810cea1c8428987968ceb0b6433a882b0f4d1dc63b884948f4f140c3ca47979cf615423cacdfb1c6a0a7c6f4478f94ae204c563478785b23d2a3c1c5bf0a0638ea3c0c5710ada297a3bfc0c51aa51dce32c91fb16911dc6330839a8d8716ec346465f8e5a33e224ec0290e5a1c9436f87270c7e12741dc868921f2178432f87310da60e6c187919c81d30dac07445d78366175a002c5ab00090c7e0d9831e8d1b1644941432183661b0a0fbc32101a607da274c4e90d1905de6638176829b0ea40a6431187760c420adc1b702b508861cf82208bd704a42f5476f8746299a3b3c1b723151d960db91d48ebf06dc98d45f3836a17ca39cc45f1ed119c62279216834b0f140d2463187924a2a014c0290bdf15c48ab451186be18c226bc2a10eb9124e124824b092900ae05682910ef600aa1f3c4d7102619b42be8cae86270adc52b4029852600a424983e7062617bc3af828d0a222cbc5d392cf1026278c42c83e90e96059c31387388a2316442dd9283103620947dd874b0a221d9426b86708ecb2cdc5c583a126950a365228a61051a29aa3afc02909260f9c18985ef0ae20f2c3af8a4f15660adc33680448ebf16442dd9283103620947dd874b0a221c545248a5901724a7c52383e9136100a624983e7062600a42f7473990f62ddc46b8b808ce3235c59445ef8ce216442dd928310363eec28888250e9615042f787190e721cfe2fb8b888e732b6446b8ad08e3328bc0828a6a8bdf16442dd9283104a1d2c2f783cb06d60f5c1d283a3164d1c561e582b706290c4e18986718ae22ac2189c67105250a5639286df0dc61c9c1e180a11b620fe438c86890b5a197c8a4931d06260a52385c3a126b517be2c885bb2506206c7dd8511104a1d2c2f7467189260f9c20385bb0b224a0c412874b10363eec28885710bdd18c61d1921c8bdf2a242fb8a40805316fc01440a1815a028409545118cea1a44346412782362f22014c5ef00510416380818d091616ec2c885652506206c40e87c90eea3d3c92b8ce7100e1d3404b8105024e1ac43b7851089970e849b9449387ce070c0e0842902ce101c24984ca81eb144c8f780f508cd132e09489b3136e26c44de89c906c2102a249c16507ce0704214840702ce16fc1f480cb03ba0a0c1c18467092617bc26585651545132e265840b0aca298a2f7c16507d2059c1e087330df1132e2b28a5089271b442df8a7d15761af4785442987ce07040dd8a4088170e9426543e982ca07740b2814389820ef40a181a687cf15c454b43258836011a190cb9105722d3a149c57115510a362dd84d684a3124c12841f7a3d20af459a41af81ae335a01ec1f7008200f40d741c596a20682094c0290252439c0148129116a0714014812905923d2a0e2c1c500520fa409441c5838a00a4094828d0b56144c1648247076a162c24887a902550a360948029076a1cb48178621001618c20e2c28d0ced052e63d85ee825300a483680291f9204a4190802906f60e047a28165168e0a4c0a586830da20712190c02905a60ed419283e6838b3d1414681c5218e1c540a78320864b00a4146838124e50c865118d9a8253059c01482d3076a0f9c01482d3076a0dec0b28321064a07e45a3812b20fe020c214858b07361c442058128864300a41cc83b526010a36014867121ce0a320a5d0c725320c840a546f98e4a1c2c393468d8b763cda0fdc3b507d641fc0fd4689a4721c92338c67100520a3416483b5048e1ea4310467180520a341f48029051a0ed4817872d059205947a586308cb7196c70d46318592091c1da82ed1e6607e230fc613268917fe87c85fe851b00a41da82d3051a0f9a302c985167118062898075007300e401a85368bff1a2434d45af80a210d432784828ac701cc8a144bf8902121401f865108550dd611d873904650a4e16983b502ca2d1c83181f8851b158c014837b0702)) (q (ReplayFast.packedGroup 6 0x12d60d5865f03f50c1686e8305158606ac0ab84c100c2057c34180b5096a4c640f9813d008e105c4a7855f0ad231fa25ac1570982032c0d5815f07861a0c05a82cb0b621a3c8ac931d096a477c0838421266214da25ac69b0bdd0c2659190db03550c161e781fa84d3028c13441ab835617ec61f42f58ac217920cfc3c907420f4c0cf87d4835703341828c1b16e22ecc37c83cb074206ac634836123722c8c1848ac3036612d43ea87750f3a067c4508bf919064c643328561238e32240438c8b092212bc17a812a86132dc45d986f9060a306c1b083cb0742057c3ee8c1b17661be41e58b710f461ee484c86910e521b5c958833f101e4ad416e90af17f10c160ae8ac302ce330a0cfc18d033d0bd62d886cb029210847ee419f82320b7c0cf4277a2ca09da134c4d109a61084248801684cb1dd4965819b0af20bd212bc6c70c79067e7c18775033e066c18283090af2099412b826880af110402b43c584821c54913933e83570f3c24b81fb16e2101c59181b3019a06aa01ec3c50b6a463c01e429d8b3e0a7237cc2b716e116de7c1875d047e16da0fdc1fb187d1b961bf8f3883f700ac0fd8673819a165a302c35926e1165e3999178864b43e439441fb8b2e03345d990db164600ac0af815d1912032c0ab8197183602fc1928bf9025e07ea192c36100c21b741d18555101e320c3de81070fae211415a80ff0a0607ac19245b7878619ca26bc4d71d11165e01580cd17662dc40af815d1912032c0cb8c1b0dba0d842cb8bf9077e1b941e587b9067e0b746d74597901e1ef43eb84ca825f04bc09e801683f70b540fd41e7841e079a0fdc1e906fe18120d5cbb30fee30fa015cac3005606ac5548597138e1cbc2db9017265207ec36f854f0c4206242e886750a0907ee0b2901726521b8c0fd879714d107ee344865702ce07ea2dbc02f158d07ee1da81fb0df1165e1ff8597154600bc2aa80108b2f0ffc0178011234a271c56387011482063455c850d0b2e405c3488ab12136122c2de87468a73168c8ca446787560ec451841ab805646c456140658a26168c067862101822c4c233402b95522a5c0d58ac30a720c8c2db8ac30a7202f419180cb14822ac42cf848b00ca2a7c1b685691572168c2af8abf014204ac36a85131cfe03ec3e086df00560a440f98b608ecf19743944065817a2b1c38080cd14d20f2c1918a41031a032c28086d515721adc92c884d0efe2afc0b380a102562a2403283610ecd1dfe2de91c48ecf26b415a80fe8b6f41cc4e34539958614e42db8aa9138e295c9888ab08b6f2b0c29c80cd152e29a418980cd14d22aa4381878f07962aa452b866d0b3a21543cf91c70b6e4c1a38fc40714811b963e984ca8b6f01745538a7b10aa0ef43cf92f503310c4e1898a968a7344c4563420d877e0832270c5b70dc90fc62038138864f0c9c00843978b4614e2193c5bd09c109361cb824d25a90be617c85d885c7167417142958e4e1c9499090ed052a0fc2165c2cb109d06ae561913103550bf600f86ed0de238f210bc3c30cfe185438f42099e02117c69641fd92ce4b4a090ca351522048453741ab95862aa40d582090d162b1c39781fd14ad08261698d3883572b1c5618aa9152e06ac2ce8217041203345348a5705c70adc1e592be8413440c0668a6914820f2c10486c114f508261e582e304121f541dd83a507ae0d5c87481e9064d085e54b81ab15120f2410b910314820d84489876f1f12021c35c86650a4e29ea10bc78f10ae21643a4874b042d06ae55489c7259e295c17e8a890ece29a40ad81ab14811d9e1918f79148229ec99c8aec85fb4b3c52b82fd14d2056c1918a4085fb0f249678a57064629043b38093251e0ad497083590cca0bf453d470b8e162a32129c77f04a5157601485bf0aba12a23e5d1f3101d127612990d309390ba694d865d093a12520a1c16303ba050a149d02f05d20a4a3e4c593154d082617181e90776082225ac3a1079633c21ccc4b507324ba23e3c0cb08ce02ac0d147ab857628aa0fbc1f724351a361e080b10d19031e1e180c68ce70a3c339871e818f0b8c98e80c68f4f03443d0c24901864af23bfcb0d09391c669898c868dcb0ee4455919d161a221a346cc5f00f2069a2f7cfeb0e511276958872887cf00a486840c785c60dc406342099e9e1dd496f40c7a1d2031c372820920150c5605f82e9205d0a4e315816e851b02c416b869d1ffe006200ac7d3002a0c52014c2930ae20a3424e828d0ae200a41f3868d15621c6498885ef080e2b1a2f7c5bf13b61a1c2f747198ae20a344e3468d8252295a1f3c719051a16fc28381290ae20f9c2dd868d103a3d3c3d085bb0d1a20743ba91fb018a26bc04a8d5287cf1c6414685bf0a0e04a42b889bf012a0f9c55984070efd1e86203878e8e330a3438c470b8e162a3a3b9c9b10386292a385c9b926222a62384ca2d0bee2922343c8ab055646b233ac41d00d6194424143f586c60e9c16f811d0f41041632e810509290a360668028842f2a5c52b870b0ee5041612782b2805304141fa8029155206fc50d402987ea00a433a821702ce0fa4146816503ba1a7408a868715562a0453986b922e91a1e014867502ce0fa40eb819307ea1eac6058be10bf2318233ac3f5020a2c3c0da8aa887eb04141fa867513ca06fc5344675805204141fa8675042e) (q (ReplayFast.packedGroup 6 0x3441758083257a00a4645867704a606fc0f8425394821594556884714a107c612981f10ace211c6384253959a2dd481b8b68839f0ecc0c792ff19de0bac0b441ad800a06b41a289d0835b16fc97f80d119de06b404181f720260efc82f81690052322c70641ad82521e820d0c55b1841063e01481438b66425410981ac800b00140a1814982be156c5fb4143800a04b62b88a7a8113108409540278a16176c0964005859e0014044802705f2057c2ad8ad2804f0224013855d063e28ba044c027037602240ae815f0286156c5cd86c3174102262ae8a68804f009c0444143904a1d2c39f41038b7e165a044c0890ae202de2ad8a648113022405b8149263212bc6454089879e16fc3998727060202da022d1650cba3dea002c2cf000a009e065819700c20056097917e800b0014013855d0e3e009c01483cf0b7e1ccc39387250c7e00540138029000a0112013c101000a15c4520401587760e62002c3e721a200541c48167074606ec2ca819307960f3c2b8856d0626109c3ea87750342021c00285bb07f61ec42728148800b189454d86cb000900561e785bf0e661c9c392863f002a0eec1cc80b50e4a1c9c31f86df099e149a00ac3cf0b7e1ccc0dd85950796005480f81cf0ae20c4c1fd84e5004d00561e785bf0e661c94393863f06720f3c2df87330e4e0c0400a84fd09ed011606585710112050c0e380448113156c51e404598be47341de84a51cd6094c58c40278ab6063c18b8289158100560b38029074606ec2ca818d079615c42b28149157629445418701002a0adc12083610f46232445680450bb24b2401382a30c0e1ac4334810301110fee0dd92c2871302d434185268603322c2478688839f16e40e7427f8b7213720a4cc8b092204ac0b2814904fd0be6261919a859f0be45bf82cf05f22792167c2f906020cbc3c18b35071246ec56b83cf0b2a475c3af88030c4e16e4167438989e22e92180c2f9065e0c049858571063f15943c0430195ae0c0418f8593156a070c1c48b2f01ca159440e8b310eea3d3c9288d43165a1abc96e856d16550e268eb875f0c4e05841f9431f863e15c4517431f8b260c7c2b88a44863f475c3b2836b14c10c0656c8b3723ae2e9a17cc31f13ea0c0418f82f9060b101c571426f84de0e2464542f9865e070c17c4301863e0c0418281bb0382273c0af8011063e41fc8e4855513e10c1618f830113ee15c42b289b513e20c144c889ce860b15944f88305065e277a182c9ef0b760e942c983cb056e023445680450aee27b4357866506090c0618f81c305760c04412874b203a0e14254836102ba2f1a180c31f05760f2c1fd83cf0952164c2ad8301044512a62b88a7c860300a40e18c4f17d629d445683010ade1abc5f290c717a10fce2ad8010863f134418f84b50aca12a41f98a20896b19dc4e184b500511346197831f09a246ec276873b0aca1352276c3cf07e6124a26acb6910422c6a268c31f09a212943dd44d1879e1344269c0290925134625a82bb0386134c26888250e961c541fe838507460dac51644d38b2a163c2b88a3a89a3070c1e58c4f18e22c542f98ab0896b0efc97f80d120be020c64592bc89530f3c249c55b0445109e38a838506d61c2218fc31f079e156c111815f079e156c111802901a2020c6458676863f0c7c1fdc3cf06cb156c0af8222863f0c7c1a2c5bf06ca00a4252864701a10c7e15d83cb063e0d141cac1290f4d0d1655a85bf03860f643ed87fb068a0d962ad84a8868b070c01480d10106322c8908c4f14722c5c18d8b10863f0c7c197c55b0bd50c7e1d185950576070c1e583d910421f6c3fd8c4f0ae2293a17cc595074620841fe87db0ff60be2182c4e5251213b217ccc4f16790b3e0b38222838307040e189b484a72a74129839a85970d141a683e107362c3439442098e4e0824392429d85be0f34352909e852b06cc0ac428f8b420c7a125c2df074e1f541258f8326e1092e38087d30faa17647a7870483570b6461f8bf90356031c64741ab85aa033412581ab056a0a541ac8365051e2b0a14ac29d17660f2c4c98294853b031c14e8b3315960f2c7ef805c853b1c041cf8bb316460f2c4228241031a06cc3e985d915860b7c147c15d1835092e14782cf06ca06ac12585451585092e5b88bb304961c52147c1ab019a0ad41c287d51e9e3cb4147829586aa320a147c38504971f547a787750fa61c041cf8b7117662c8c1e58241031a1d3417c8ce684930f1c1cd4209961a043a0d5c2d9035506a612481a90411092622b846308ca34620bacce102ea36620d5c2d5035507ee69684511a49079e02184268357031c26281fb02d606ac0f3873309aa3bca0f3c0c7098a07ec0d5822b0e6634ec0bd8e4683570b5434580c78356031c1fd81ab018e02d434185270356031c34780b50d0612d4148862310fe092412583c305960c140b581e700a2212c648812b20c6058c1c1882b047601c492441e7a3be1b4c2ff86a10e51031e14e80c7052a06aa063c1ab060a05ac14e80c705aa07a41e181e70a4e0e541478213017e124c197870f20ed079e06582d503d219e433f870d0e22125483b929b0982079c107806307f2190c39444b585aa06aa17ac16b05e90a760d5865f019a0a72184c4930b150a7661f8c6917662fe41e58305053a0c22182c4b5060a06ac1f2872d187d) (ReplayFast.packedGroup 6 0x1ed43a58307070a076c15a82910e661a0433d82150b822a12072c3e7001a063c51a40b7865e004a057c00d015a02bc00940b380262b1c00680ad015f04a4249401380c2004c05780b3016e0334030800d0d7246bc1b3885310b21ed43a580e50996295a072c55b07ce12a45328ef902ce045442e8a5a8167018400980af001a27443b980e5038646bc1b388590e96132c4d980cf24e6270c059867681cb004c00680610ee627442df89b90e160394248856d0aca156c5458a9101660a6a072c5b3001a162c2b28a910a26124a057c00d0b7e2a6425781c3139203341f3855b0b661ccc56087250e4e4acc2a691f0802702bc1f384e10b26004c05b8459236902de030800d152d02be27085930026018400685bf0ab61ae48d7854910b21d2c05783670a660e146a28a49057a26da057c4e1235e215c3fd8061001a26e40728a8e8027018400685bf05d6004c51a855b148628f435c836725de1b9c0918a328027004c14c806105d6003411085bf25de1b5c0f880b701a60f9c0c786b9235e0d9c36086c910a6215c1c687b50e8a1d2418386ff015e071205bc1f10b7e0034977806105d60bbc5e180b700c20bbc2ad86b906ce46d413c822304fe384c08a85130b563e0205bc0b7149507c6009800d00c20bac54c8a5906ce1d9406689c8831f460c548855b0ada2a4c3a98a8a816f28fc4dc401380c200340098a35145e1154521401380c2003400983e709a5004e006822100c2156c0f880b70e02063403091af109a21643a58013031e292a009c5f700261b2205bc00d05ae1b041e58167016d0b5e0b38a9283e3156c030800d1532296426a8a6b15820f2c15b88c90ada045494c8aa0831f297425c8a7e801b063c066800c839f04c418b418f831e003416491ad07e6063e0c7857109b906d60d68be915c6475c5a1418f801a1a1c1f981cf031e0f740da81bf028627720c7c00d00c21a1c16b83b7031e04c40f8801085af01840e7907905ad073e00686870ae20cbc1dc80610ab600440c784c309a2018435c81ce89a3018452c91d715650ee6006868707720f740a1846714550ee619782d780c2271a13ac20503b1003600282d70e5a0ee417788ab001a1c941f3863f233a46b4104834d11be04a47f5890f04ea1cc216bc57105ad119e0ac89dc85af134427484ed0196156c16b83e71e8a001417783b514d22b1c5208abf0e02119c0c691af02ce04ac4268a890f5208fc13144ed87e61342274c4d1015a0fce09483f289a301843df806114d213840028061035a119c3808a57148209040c6855b157e059c54484d11ebd13860308ac689bb01840d68a7a89ab159455d44d184c62132261c2eb135e290c2878a388973090413141818ec2060225ac65d0b15049e2aa8ab8824304840938119023a2bd2257ca4303762a621f3c0ad07cd12a651781bb14b902b62ad84a900c2057c0658197020602b42a5810700de106c4c78737044e011a254c56d0ab6057c62844a1979a17dc5e24455879610ee96d8f65235d0b462a282d085270f0414944278b3244f2013c0270d19026e35c809a88430e7c302433b873e0cea0e9c4a503a5063e1db818e87f706cc2884143876e050a129c00516f9044e089825287bb05ac2ae410d897204320a8c66b02a10e1e27a838725c90f1628a86ce8753084c0c543998d7a321a1cac66d18850496092833b87924bda030c15f00c20e52168d1c90b1241fa150c15d0cf909a622a89f481473b9c12f8eac80c3156c0ae815f18320b442ad80cd000a057c29f82df00c20d741e283cd014610ec5908c8d031a0ea438091af109a3eec3dc85d9067609041508b5b09d22d7a051cb2116de30f40dd925d18cd0186066800505a2156c065819700c2041c0af81570a7e028c210804703b60d741e2826908762c841d48c8d0d7212848d7426996422dbc0c683cd05be09a42bf85bb0d4a0e64617426984d230f21e2c55b02be03345d84269879606ec2ca85ab056e0f141fd866509ca09a21dfd15b0fa50e663ea81bb01710e562ad822308760042168c15f05a10e264e781c315b50d163948339a2ca411218fcc3d05f3155461b42cf83aa019c1bf82ce835b0bbc0d6800485a3156c2a541ad819a0be40d68364859f033c16741ad85f20b440d6427f80522b04014827f154a294c1ee8aae83a716cc32381d283fb07f44b3896312490be62ad82f8861f081c327823a85f30be4177936d00090be617c82ef0603033400242f98ae20bbc0028223005218842b28ab90a263f42175c5930b2a290a0f8c553157105260308016817f01ec00b4005829207c400280bf16fe2e4450c837d01ee032c167c12f031507c600280bf02922dfc5c881ada342057c0f841498f0602fe0d680bf0291052e0ae815725fe2d1c1cd814b0b8909f62ed83c102ae057483f90630296069c1cd872922ca09f2151d2c50e51094e35582ec83e7024c0488b3a835b02fc09641a1968e01d205fc005035a094c0658197025e018405f837d0315040e1c990bd0e5102fe065819700c2055c0af8103017e07cc5678c3308360682081c0cb032e04bc0af828902060efc1cd82a3061e30cc2ac81a08547032c0cb812f00c2062a144d2b5161a0f6c3944253835a057c12983650359094e8d081f18ab6179a0d6c005035a15c43c38a96839f1dac52b41ad835a0e540e784e125fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8c2278841209a1fac3f680d301b23fb43e68d4d007e01ec3ad8e0f0c1640fc12a907d092e13e202cccd71ba23794119823900b6381c0fa8059038a070c1558e0b09b638420fac23919ae37446f2823300b6381c22781f18386382a02cc2b50c6a335c0258dd10046325c64a80590ea21d3c7f688270402404414c83cd0386382c26d8e11219e383c305903f03ca426416f86a50f49070e07d84771fe6070a0e2c0d319ae2d1c83d8d4d01b2382c23b920d0385016e31a804b004611240e291270fc21f9c41390410eb20804808883b1c56016c14c83330a82034c0b581cf99de05a20e2c4490c2218d40258023192e32540e2882720820804808843110760a641e683330b7a073c02c90550ea209047da8fed218607942868583074e0b7c3e741cf889220ec2a086350862125c02580d309d62d1c70585050a0e193c32887390586364400f800f2562020c95985c90395071622486110096008c3a787850fc238ac02d924103ca430c04a811d1a9a084c6c841c39ba2383c30581cd081e35340f187850386384c30b8653240218e4708801f0caa1a7c80141c3881e353466b84531eae335c0bb9202838316a493c41bf819a00140638596837314ac998414b800a0174063867282530014591405d80ba09540ae80cd0512055c0949131078d04a61cd8c7b068903e68988bfc80bb06e4094805d191a1c041b3839f164206347af884d10b21ee43a5815d019a30642558bb105be098c404833a80bb0014094805d191e01740948555190e1b54280855f18a901760dc81290ce606fc7af88530aaa1ed442687b90b421ae40ae863100ba0ad407c914b182903e6066815d0b461b54491882b02ae032c26080f9020e052c0ed81eb08422d220dfc005164606fc2aa8b1a837f1b5428081bb8abe2c120a5c2370296212c85441b997ee00145fc81390daa140409dc55f17ad04e62aa8bf08253001489880c681771c84128820e813b1eac4f34089806e057c2a44061800a02ea01bc03700c202241de8fa280c3018401b8f6d013a03960028138813b15540dc4061a37600de01b8589011100de01b81290b5214142e5403781ca04a404e806123823cf434580890b5209342a0815d03aa040c09b806910b6062c01f8483043a08b41598721006e1b74253409d813a04a2072c0e5234a04a2072c1290b5203942e5812923921ffc09d8061011215042c481d50a0a42cc081803f0e6e14ec0fa91bc81cb04a4030815d03760be40c983670d72155419180e50cb22da409fc3c9027d06ee2aa8c86825300145fc808902520edc7d141b5800a2dc20c8c005191d04fe1d583d5135a15ec1254129827e001409440298e6600a209fc005011204fc0c88c4114524bbc5b9815d0dae0af460e80ef8f960cea044c1b5000a02240dd8253094a03ba0ddd30b000a06ec04489f304fa2d042aa91ab17de0b445ef41bb800a0224203930b17f506e600284a5143d06b60028bf8831f41fc42d40898a82063c044414b8a763e6411b412d81c234f2044c089025a0014044870305de05740ab81b9035a050c1db84a702960a24262868b073631ec36e803683730014504927b0aaa287a044c089080e2eda044c089036b15040c7c1570b5241fc06891c90106162c8cc82710a3902260c78089000a0e7c1e782ef02ba101c60e88110dba203c3de87d7068d06b600283f0834b110402d4089800a101c62081d70111063e0c7840713cd063e0c7815d080e28043d583bf0675063e0c791a5080e28320c7c005080e28a2098c55f06a104b600283cf02531c0c39980bb144d03be2aa8baa816f001460d40af800a289a056c0051765018639580608113155464240619f5246148e791870c3616d488c91df22921b4c0d290291d0e1c8a014c00501762822009c005187d00361cf83fc800b00a40d680130602004c0068089000a01840e08013001a0224002806113d206fc5374005802600140068f4502520f0409f83dd044604c42a98a7681130e240dd81b913d100a60d6802880a30eec0f49277099e4d8a014c0130112004c05780130bd616e40148bfd0b2602dc57182690b8e20943a5800d0942014400985eb0b7200a45fe859313ea02dc571838717c202b413485c7103a3d3c3e48665251a1dd492b8087001a16fc93082ab0e660a440f685c0816f004c028813f025902ce4fb8be315da2b92014c0130112004c014832f036a27d2014c0510052004c19a80af80c204b2014c0ad0026003401482230b722f844fa859109ea171c40e877515da0c12056c013001a2f32044c571015a29ea028c0050027004c028800d011202b42144089801a0144009836513a1004e203801280a3004c05b80af0ae20f9c056855b157e144c6458257091e124410780890e521d5c98f864100a102be2b880b700260bbc00685bf015e0d9c059832f00c202d41c287d90ec6271c2ad822302ce322c1c192fb091e124470580ef0112142402785af218d02de2b880b681cb288415e8b68816f02dc05687b0816f156c2f580610f6102d64e382bd14ad02ce0068493005300a40948060815f0034057812900c22a5a057c00d0925004e2b88013015e02cc05a83c11e8a00a40e740b5801a10a2059c013016602dc7a283e6816702dc05980af01ca156c00983e7016a0eac2c9800d0b7e1ae48d7843b06ce14cc4298859071a) (ReplayFast.packedGroup 6 0x574415815f0a7e1b540a580fb1c9904de4d3845308d23afa022c157026e0114394413787b646646c24133a02e082c994412d81e20ea207cd31316d5037608a8426814b0eb48c8826c80670b3401980ac813f177c61a40338066405a01ac5a50b1500ce166802f176e0b3416c89e505a62cd439791a518122b5c01c91650d721dac0d8921914d1003e5668769161d001604f8035001e05940eb84070286059c8d283b705261a2c05280cd07d213040ee80050066069c07f80410a060ce4220882b05361b447418ed31e5e34dc7b88ea4814b00d48d280ae813f027c1db800f014a069c0eb84070286059c0af82d30032420c6ed862b0bea20ac11b409f876e003c05281a702ca057c01980dc806b003c04f83b7006a02940d380d302ca057c5a380dd8f16055204fc00f006a02940698143234a188416485070066335201ac3b7001e050c069840702ce469401a829905261a2c06e8507035641fc98080f9034e027c085822b045e17b206ec2b9036900d606e800f234a050c2038035025600cc069815f00560a4c3458507035638cc6e1816d1a5d037600791a50286101c01a812b0066084c149868b013f034c28381ab013e38cc06a8d7c806b033c0f8827104ea4c440ec4033806a00cc34e409f99c232f406e8d2e801f003c2a48037013e073c04f83b7025a3d8412381c3035a145a096c12d013e003c2a48037054e06b40b4412d813e0edc00c81c3026e00ec096813302dd04b60968137813e003c2a48037212a16cc6b5412d801e152401b803b03ae4202055c12d1db1027e0eb800f0a9200dc0b185cf0056469417a400fa34a0edc063918d001e1f1c0fc8205034e057406580fb00f2058c0e380190d32010408182cb0a0617d40a8400f801e0a3406680ab013e130424e81ac801f0edc0d380cb001e04dc62f4205a34a0edc0fc81a7019601e40e38035000a03fa0fcc0ab013e068a0e1cfff034d06b61db8fce83570814275813a827304e40d6802b035609320d6c15d00260a2c143836104f201f404481c2835707e41b3822500fa074c4ed413986d6004a07cc2930d163b2a060c3a5227100e60d6803901f101d601c840717f900e603a8a7b007215845fb4039835a00e40d5851f007201d453d870301822b8c0a7811b0da21adc6e540c182ce147c01c80750e0606b48d286d105060e0c35b8ef4807301d453d81ad0e5e2f341d2836b00722fc45cf885710b21d243a58e0915c6059c5e2832324b62d0c0de84cb13ea03345bf4039835a1cbc5e68167178a0f2403a83830a26168c2c58a7b06d605940418017007205dc02180c11be62b8c35781b30edd01d603a815f17ed01d609c81ad00ea3a120d5ce8517e1001600281aa818f0014063402b800a00aa159c00508990a6e0028a8685270014262428b800a2042143c005194d01f6002807c850b00147db427f800a3efa13ec0051f7909e600289fc84eb00145994271800a2ed2134c0051339098e002857484af001455b4253800a3222126c0051529092e0028c22844b001453c4215800a2b0a102c00518f107e600289c483e300145ce41d9800a2e8a09dc00518d104d60028c828243001462940b3800a285203ac0b30a7e01d2059c15f000a2fe42f3803715c602cc3978bcc816727d4090815f016504860028bf902ba2f141e485a30b9613ec28c8be0816704ec2f34075800a2fe42d185cb02be096c0a58bcc80534dbc01482c7040a01d410781eb00d608e203ac2c700524dbc0f8802926de0b1c10a80b3040a04841438237046a0de40668074824300a49b782c7040a0a440f681f9058e00a4148877b26de04d411280b3024203fc9b782c700520a440f681d8824301d473d846101fa335450740b3844a4dbc09a8029058e08541e08247167207ac14882051cf2184c30e861b1cf60a6411b8063006a019c0598121088e017c32d8e36824300140158121023227d45eb84f317c108e611c8290844b033428241f18c6e187c329413580524dbc16381350c3e07c4148822704e904d609a81eb041f033c0d141d9840a08940ec41f986f2076209ac02926de0b1c10a83c1076a03340028205046a0de401590672071048609089d304962752090c12115fe13bc584412189e613ac58040b39a82363c6c58d9512be365a014c293019a001412a936f03f20ed41dd828b050a0b1c102807b046e08cc014837900560d5c1ce8087024202cc0d9820f026a0a545f0420f88ce27d209ac1b326de1a4414a8167064e2fa2059c1b304aa02cc3bc87750ff21f541eb838d18da2ff4515859f0ad60dbc63e8573091613ac85f84a282432c9c0028ae30056197459189dd037a0b1458d85a30b161584289801080532bec0149065007600fc1bc807b0cba081412683330d2e062409a81210b464cda090c1210d461b441078dab1b8a33446d38dc90c1218cc7b1424d800a419401d803f06f200ac03d86511cf614145e68119081a309203dc07b01e22952125c4f309ce275a059c1b3072202ca0fcc2c726de0814123831500f64d548328a5503f207ac11cce790c2608da10ac24722ee213a107c14f0d461b446df42018dc64d0a0fad1ef001d07c63098e78838b0e8c4198e08835f37d40d78d4c8387001457581b717fd03660028d0080b7034c044405999ae37446f282330472016c70380591ba2335c0f880050c6a)) (q (ReplayFast.packedGroup 6 0x1a443cd884d0e52099c38387b718f6076c35793470269037600380e505a60062003c019056a0184396801304e602dc13a803901a6099409c83c9011204a49478141000e06d434786af05ce0e7c092811f01ba383c38185d50c1620e43a0903e800f037413980b700c2034c396827504ca00e40448129002604e41e4928f00320ad41c287d50eea1f4c3dc839f05be1c0c134809103b2066c1228243023e045c707825905ce1aec359866f106a001c2c086db03fe0cf206ec273016e0184069872d04ea099401c808902520fdc09a801302720f24947814100320ad41c287d50f3a1dd41cf87030cca1c343898285012207640cd826b047e045418192ab1aea1ebc1cd81130a79006600c80dd01a6039413a8089002604e401c82650252063413980b707924a3c0a085b104e602dc05c87d5073e0b7c38183c91bea325c15e81b5050a16da06ec00301ba00e413980cd1056032c726819681bb00640098273016e0d640908129016206d40b088590e96132c06680ac8163022c13980b7016235fc1e081a701ba04d2090c01305de055200cc273016e3e3400c8191025204840018a1900720b7c1ae8147022a07e2090c0d300c204840af85e6824300640948f8d0322286401c8f5f109a1ee413980b7024209f41e680ac84fb09cc05b86dd05be0d7419f412184e602dc00c81291f1a06447a4803905be0d740a381150abe062c090806903a909e613980b70026036403e80b90071058604588131e5a0584931813484eb01f48dd80d884e7059c129815d04e3158410a426d842a06c40de8129000a004a132c0030112036210bc18d073e085a126c0cd000508ae65184d6844b0da401c421781220992105c5610445081616c800283f7122c27584a283f30e0495341f1847a1a4c11941dd8d720e62096c12d00dd07660c683c906760d6416f92c90fa615e42ec40978072046404b41d78462087c74941d38126025456641cf81a601f40de89db03a600aa0e3c3a3036e25741fe406f80de140407f41c383861194231844b1a4d070e0fd846908a63c4a0e0c5850b9506ee95282a2835b169c10b416f82de37743068dd282df18443078e2082db161c2e5405d95f60174590415984b614e209dc1b102b102be0a08c2b015e00ac09d827f234a2c3c0b7803902da06c47fd800282df0504615827f181105b60a08c2b02764694587802f18da09fc057802b0a521ddc3da816d1816053435f8ef082db04ec0a08c2b015e00ac0e0856118cd05060a0816f161e058409d816d00cb144c03291ef01a105b60b68c6102de2c3c057802b02c2000c0de925b18da09f4139416f82de02bc015813b04fa3a142b58c6082f3083401c416f828202bc0158161000606f409d903718c20d3c3ea88d702db059c605416182760584280816c82c304ec0b086d518c105b6057802b0ae631120b0c0af0ad600aa0a0cc67015e158401540af827605b401c8f6d02c230ac0a0815d02be319c057801482c304ec0b691b3007105060a08c67027605b401c8f6d02ba05e20a0c003027605b401c8f6d161e30ac0db8161181602bc1e4836118c23b3c0a0416d82be05bc1e782ef18ce05b40a5819300b905b6177816f02da000c01b81b7161d05be0af813b18ce1554630827f1d0905b601c816f02da01740af8c6682f302bc2aa8c6082df0f3c0448b0f02ba302c05783f718c105b61e78155832605520a0d13118d902be6158c0b161e02bc01c8141036e000c0aac15f029505061e486c104fa0552057cc0b161e04ec0a08e85185602bc9298c4482ab3a1409d40af86c20e8c90e87d504fa04ec1a780ae828330ac09d85a3161e06dc2e580030a02057c62280af8abe319a02ec0150ac201740a083550055017600a805d0a7e04a202ec0150a7e00542a083cf00ba0dfc05741418ac2290200ac14102a20f3c00a4151828215848b8802a82830f3c06381350ce6155c10a40af8282263c0dd40978072047458d408d98be01e406585a91df20ba2045c0c70321000e0578003226228aa001c16f141606b44ff81791436055401c816d144a1b742aa8a21094a27740018151138e157c9298a16800716740b78a0b06c20f241d2921d024602344898f890fa61ad435889e1012e022c33387b906820cfc16e82e11eea000c4f2416d82de282c1b083c9074a02bc0b6921d1d9e1f54510834f094a27720aaca1b0b3a05bc50580af02aa201c510884d0b461ee48a5880f144a1b5c28987670b1505e60d689ff015e05e401c8155144242ac50b81c3015e06b44ff81790072055451090ab142e057c2b989c682ab15542fc8155144905e60b78a0b035a27fc1b083c902f228842aa8ecf02da28920bcc16f02f2277450581ad13fe02bc8558a17038e271c0a883fb0faa0d3c0e141c782be070e2af8a24835b05740b381ad138d030e0f48f95018505be057872f02de00e435c81c3138e0da400289dd023216840e3912913fd071e0b780390d72070c4e3800513ba04640579329069a0fac1da89e1134622e450d41c3815e057c512855507fe28820e0c72f203d06b62b08a2482df02bc8d989c70e5e15ac7428a2082db02bc0b68a0b0e5e30220b6c15102ab057c4e34151815e06cc4ee8149877a066410981c082874c9c22f84531d6900568b880cb02ae05240af80cd028601142d480150295050e06580cd032e) (q (ReplayFast.packedGroup 6 0x1d0c2d2818f25e641fc204408d879e02dc056808b242201d40468108815b022c5cb83cb01b22c1405b808b011a0f3c9088a17015a31542d0929f0ebe3d5489b81c70faa2d5c3578665022a1dd4179925681b32c1403a80b70116023400383cf0e560f9407283cb2422285c5ab80d90faa49a41b3817881b301d4003872b07ca2d5c3ba808d042e499c01c9025189501d606c8b05016e022c00383cf24222e5c05783cb1c3e052462a834300e9036605b80d9000503960458b9681b30364601808b011a02bc57687790efa1fe442c80e502b62e645ca8f5f16f202c420a8b2a81cb001c05e80b70116023400383cf041a00e49088b9716ae0d9c4ca40d9874602341e4836101b20d841e4808b251e2e4a06cc2bb07a61f543ba8aed015d02de05b80b9a262001a05bc0b70172022c0468c55172e2d5c17180af000e13fc36a40b781b202dc62a40dd86d6071205bc0b7011a4b5c62540d981160f2c5cb40b9800e440c5838b0505aa02dc045808d172e31541e580ad07b21f540f48be6816f0ad40458007172e0adc5ab80bd000e440c58283a301162e5c1e5808d18aa02b405881e9098e300a059d119000d022e04580cd016602dc5828c55011a09543d980070292022453883850faa3d3c92c8a9f189601947ae40b78166022c12a80cd0f660e84046800318aa024436485a1250a1dac01c875f0eca1de435786b7071e0d5c1b5879f1896099c5b38a9e8167001c0458255019a1ecc04680b6815b023462a86c117ad022e0668003053202cc5828b57017202b458280b918060f241b0928f0115031e9568f74811702342fb87d51e9e1f4c3dc83c9000e02f41238c55007202bc91587b71eea199404582dd05f61cf40ea8a9e8173033404683cf018e05740af8c0304460efc05c40c7800e02f462a8295153d02de39581d08167001c1918b5681630dc419440ad96ae00e47bc8b96811b02c454f808d079e082c0468007079e02c450183230f660524538840706da15040b3806507061b445e98ee51d620b6c15482990f323a52046c0b1000e033454f81b3160a0524203832317ae31545cb808d16ae059c05682b7180631ac625408d800e02343e3815118a102c600380b1008a02cc5824045819603340af85a90a7e151402240b38162032c0af83cf0326052c09783cf2302052a058c00702be0f3c0448223160a06dc2aa8a110daa470c74240ad81ea1b5204ac3cf02be14fc0a5408b98a2312c1a78c54810b273c0e98adc80fb07cc91940618226092201ec1c10aa100ce1a4882b043601841a4803306f600f410e80cd1e7e1ca42a781c3090a01f412581cf016501f636a83511f0e00aa030c34900fa20ac83a80cd00063cfc15680610e520f84087407d807a0d241c1403d82be00ce7e3821d0436121401983491ffe20ac1038f3f18a2001c3948feb0dd215543538397189500ce10e821b0385009e8e8885a8033077401c4013810a0e6a006cfa10299001e006800700c2004c0018cf90369001e0038215006600340028129023209cc05b835b05be1cb40a38190802700340028129031a09cc05b8007042a00cc1ad80610e4a000c36b808b019a1c0414e80ac801b0034056824d0026001c10a803304e602dc1e4826d10f61f547c187d30f72034c1cf835b05be0bbc00c81b5057a067c09480e5007a16d41c1873d07ea094c09a826f0a2602bc28381ab0b1602546558ca900be35c42ec84b704b23b9a00cc013000e08540198273016e0f24136887b0fa61ee400c914b04a50066072800d015a08040098061000e08540198273016e0f24136887b0faa3e0c069839f06b60b7c1778019070604a419a85070356009c3178eeb0dbe1bb47764027995232ac2da870d058e16da00cc3c906b64a3c0a684b3015d003603e8013001a0aec001808b04e602dc1e48007042a00cc1ad92b90031003603e8273016e004c1e48007042a00cc1ad800d0006022c1478018801b004c03e8027053209cc05b803305be0bbc003821501a601841368cef001a1f4c3ea87a31f0602c439487330dc61b7c63d80e907860fe409a931d0b5a1cd2058c29904e602dc1e4803305de001c10a869122ca0a94176823f121e0e6c0c883c10161009e0198273016e001c1298027000609b436e81de804f09cc05b83c90066001c10a808b004e02c6147812880fb004c13980b70066001c10a81b506b6132c3e987a30faa004c13980b70066001c10a81b5056e0e7c1e4835b05be0bbc84c829910561a4439383830e66031c16d8ca5045500ce003821504e602dc01c80330006022c03e80b100260d7c0d9812902020fa405780cd004e02b420581b4816302c401c407d807201f4058c0330f0e000a03ec03900fa094c01980030116004c1d28273016e001c10a835f0792031c05881290b421ccc92d935b1f121dbc96481350faa199435780870a261dd42938ce7052604542d592ed083e0caa058c03307d2000a03ec00704e100ce003826d00f9001e00380330006057c1298037016200e403e837d01b102c6019800302be094c01b8273016e02c400983bf04f102c61c080068067031c00383810ce500660588128800f006400381bf0005006600c8205000f037400c800701ca00cc0da824103220ebc0308273016e0f3414c83e30e020ad4002828902520e6c0ab818d0b42024416e916d0bb2) (ReplayFast.packedGroup 6 0x31406781d5001614141088541056a015c0c2804708d611dc65b82371976151c10386f71982403465f4057819e075400582110a82057479c830f0466041c7e6896b196e151c66092b123321c9c24a8874809f01a40d4402589621252010c001039a0084118821d009e015c03b81a700ea3b1c0128e8b1d6a1854319840f24023b246b48ec31eb217a40718ec10212182c0f186551ec61e1436c858080ef013c0e08cf319fa342414086ed19f6342c6838617081e48047ac8cb31a0a17a403b8d0301c712ec3c840778c6a01340e6860b03c619543c2882720061b641014057809e18e402b8cfd031a42a467d40578c72069c03a90a91d69013e0278cff034e3af2027c191035633f2012cec50dda3b1a010c23100423fdc67d81511fd233fa010c07503563fdc7f48eb6800304e4674800102f206ac0d380751cba017c72c8e570c7642a2000c021027233a403b8000804304e467480490096394472c80211caa08741004021827233a40248e510096396432486fb0dea39846f58e628003001c0008e6302d23974027813919d2008428f81d1101641041618024804305a472e8021004b396423684711cae017c178802b027233a401280011cc61bd472a804f030a36846e7852301c607443b68056807b05b426640218002398c09c8ce9085a00f4161802b0fe613ec3ac8481082e000473186ed1cc21bd472a813919d2069401082971b41000609c8ce9033e39640b48e5d009e07e423b8001000d07e609c8ce9033e396401e802b0902073e27d8006833f05a472e804f027233a423684711cae009473481a51cc21d5440681d10a3e02cc7dc41698dee39843788e630dfa3954807864b027233a472c80e9007a07f40034139833e073c0b4813903fe11ec72e86f70de239843e28e6282d3067c0b48e54833f04e40ff847b1cba081409c81ff08de396423d8e5d033e017c03980330056394424b804d03f2399437887211cc507fe09c81ff08ea080672e86fd0dee1bc472a8e61201e398a0ffc139033e373c039847f1caa05f401581d385e2001a0cfc13908fa3974102821b033e39420e7cda102e2373a0cfc13908e63964026847d1cba11e472b86030c52074c7cb882d1b42209c82090112496073a09cc1391cb2067c72e81ff046239520ffc1391cb2067c72e818d1cae185c7ce86f51cc505a60be8dce82733f9431d86451cba1bc473140ed8bbe3f92027c541035215840278e5d1cca04e437886f70dfa398c7308e5501da01cc1a58e510e4200ac24b84fb00be0e4c72c804d03f103b62a0804f1cba1bc473186fd1caa15840d4855501da095c01584130b560d340b48fff12e9013e00381a9041a07fc0278200841b06a42b082f10055082e806834d158a14d20ffc5411cc6151c8ed8e588273150472e86f10dee1bf473181ff1cc103b672e813901da191472c803d040301cc6744139887a067c72c40ed8a82397437b86fd1cc2403472a407782f6373a027c03d087e396201ec03d034d00066e7804b00be174407182012096000201ec03d0272395c025842d009e05ac03b84771cba001c31480ed0252368401081a50e9e41040e7820b0a8207fe72a834b046d03b603b81391cae11dc8658e5c80ef05ac02f80ed030a373c72a80e3000201dc37d8e6081db017c01e8da1004239943908dcf1cbe038c3384077807a013c07681391cae01dc3a79041104e012c0ff92b10a82001c10085d083ff0ccc1a981fe84170d5c09c8e57085a013c23b8e5d000e1bdc27d851b1cc1081637e8e548403073c31690b0807b001c09c8e571cc605ac3788e5d08ee151c16187f30eb23994216803d0bce034c000413982d604e4731854705861fbc37a880d1caa074429181851b4104e6216804f0802120c31c8007004a012c0b586511cd20694730874f0eaa1a84820880d003608040e781d10c5a147c72f8fb90cae169c390813884031504374837906a63dca0ffd0111ca107f627d802a83f3397c26d82b28183172c2c6913702fa03020fad1b1000d07ce10d821d01d1029608d80a483d342d41cb863f00ed077e3938725022212d20e3c1c71c52063470e41c7833e071c70c41dd83ba06440c68f0683bb3bf40a88f1883b7168c88f41d9a2e2001a0e9c4410c9907462208262839f110421940018882000203ac45f00e9071e22e8074838b13cc03a41c389ce01d20e0c56900e906fe22d8074836b101403a41ab88ca01d20d4c55f00e9069e2298074833f114403a419b889e01d20c8c44b00e9063e2248074831b111403a417f888601d20bcc46900e905867f18fcc81bb06cc06e4145828a07d20a5c3cf029505560028c42822315340884143841a001a082c083020904de03a81431bce04da0a8c45700e9051e271857d09bd050601c897f169d04e638e817f0e2d00462f38223234e004209ac7710b1504a624180e909f64352029c05300e902d62d28006810b02d454b407d80fa0212092c18b02ee00aa090cf93023f01d4329843703f9045e0d4848700e9044e2d38006821f10bc03a410992f604246af825f1af5042612e82611ce904061b18ae681eb41dc00b40e9890a070c03a40e583fa01d206cc40300e902de2b9807580ea02dc612402f805e001a05bc00706a21cbc2e8825b0a0902b60498ad4811b1cbc003408b8a261f0203ac007016e02b403a808b011a)))) (q (q (ReplayFast.packedGroup 6 0x1b40d581911a29037632880b681af1944076403d8c26185c27280070b4a00f2065c72b21890326064817f0336346a064cefb037e34a2022c045157e469470f85a9195a03340a48c3d16de08946468bb1081645c405740c7800e140405b40c18ad630da052c18f037e3c5a020c0411e3234cc0c78f06813f421c00340998daa001a04bc5cb000d01e639580068027004c2c5405d80be4b340188d168083010477e819b1a3d01060df8040806b001c01a816703b2017416a82b501f603dc079911902be1b5401580af0d16025c31881b301fa01e404f809924ea32c40b98d40813f03745b4409783b2001c01a815f005603ec36a911903ea0b54052403583b201740c98007019a07d416a80350a020fbc04f815d005603cc06581a322321a2c13b8097036602960528b4e812f02bc07e915300f2107436680c1012e00646cd40c186e20cb204fc0c103b202bc0668007006a0fbc280805d03260b54079911901ae027c0158c5f036603f40dd842a8183001c01a83ef03ea0c7a01ac0fb03b201740fa82d5015e03cc063802b087203dc06481b3018202645b18b6f038600d2064cb4f187a30c404c810f038635e2063c0f303ea076402e800700da1b5406380cb06fe04bc7ed81ef032d031e0c9814b063d029602e81d9015e02642cf80cd03ea0ad45c88c37018e090405240c19aa2354c0cd8cb0813f032404f86e90649017600380cd03ea0b5415a80fb2232037c02e80770b960bc42d4800f15ae2bec59383cb0181037e06d805d800e01140af81f500b9036e05b807681af032c0af8197029604f48c04079808601e2063c1f505aa030e5a78395015d02ae58e8119014f2fcc08d8ae4813734d40c78f1c80ef00ac00385a52346001c03b802b0136290481d80aa81372a5c003802b080e05247a28ac70072295c1b386b90186021409f8a8902ce058c55f80a7210a04542aa809b157219940dc814481872a5c003814900720d9c2038ac700563d14066835514d22ae41e58313132502ae8b8800280ef02ac003913100ed02ae003872f015501de5638a97000e00ac06180c70006021403b8f4514822ac42d0805100723d7c35c91b5109a215c29981151f761d24544925726de021c06f8691028e035c0b385d281af001c015812706e6043a028c24707764b1c02840c783b200aa061c007005616941ef800701ae00e40a48a410b42000c061835706c22a240588a570ed6208435786b714d22ae4198820e8187000c00380d70072052452085a1070a1d943e987d514ae1ee43ba8f4f19ce49649a4811515721abc0618f5115124af42e980d107921b7406340d7800e00ac36483670d7229041c28f450faa295c7a7813f061a2a2455c816706aa42ac0d485d2815722e4015407f895a14c203bc0030de62a5a033c5471bf1018666d818d19b1016e292800680af1bb437a8e12809f0ffc0034037806e1522012c07f00490106695817f1a6500d60878e268017001c0ae805b0016034c15a804103ee057c111882b02ae2d1c83f92ff0206034459c8083006a06140a981830b4608ec2c5884b0a2a1ba4027831d035d013e07080db00ad00d6069800b008207dc00382b502be02f483f92ff01a22ce404180350b46162c28a8061030e013c1138b6100ce038406d8cbf0dee32ea033c06701ae37fc6ac4067993a337a030c04101a6057c1118f39035100d600580070082034c15a81f720fe057441580351e72018411a838b052101860058041000e0ad406981f702be00d479c818b25fe41fc59c8103017a08a42b181c701b600643688d750dfa360201ac0d301a2020c0af810320fe055c0c38cd5009e07b411393690906048401a8504809f061c05e815d105608dc14886130716433c178872925621a12020c543000d002e00382b502be002c123816103aa07ac7e58067019e057402082f10cea0b3c0279277017a018406b80690da200647168d590096084c01f8d9b02de1ce471040698b46041c20d8537078a14ea030c0d30446336c2a3801f2562424424a8ce30396168c00c404f80820b3c15a815f0016091c0b081d50cea0bc40698fcb044607ac03380cf02ba038493b80bd009e4ac484884950d0a072c14885a3097e00642e48d3e809f02f4070867503d60ad439287291e7e08e48a88189007e12042e4858b2052145400c8d2b0a8e02aa020c2b502be002c123816103aa07ac033815d01a649dc02092c51f3a1ba40f882370d4e1a840c281f3072e047c282827b1921010600580bd056a057c123816103aa07ac033815d01a61ca479f935d1c9a08dc0c2838b1f32423429d8c910a0a00640ee400b856a149402081d500ce002c0af815d00b6034c15a810300ee393402782f10cea44c408280c5078e335410485c90b160184157824f0e52072c8cc864f0e6d013e03b815f02060754027806880ef057c0ea815d040e0ac415687270e523fac37485dd0d520e6c39583c680d3019c11b8e4d1ffa071a027c15f03aa057442586530bc64b1430a87250e52177439582af05420922020c15f009e04c40204057875232dc2a38cc0809f034c15a804e8083057c06982b50082013e11185e705ed01060ea805b01a6031415a8041009e039a020c0e101b6016c06980c5019e0754005850504220b3c02b8ffd008204941138483197610fc3788cc080af038406d805b01a6) (ReplayFast.packedGroup 6 0x1a034c069000d03e60ed800681ef42d400340f5a346001a079c8b9000d03c60948006804f009c00340e7825a001a032c065000d03961f7800680df01bc00340e38266001a070c149000d037e83a8006817b02f4003408f811e001a06ec6eb000d03666f9800681af34e400340d39ea2001a065c377000d032674280068153066400340a590b6001a051d0ab000d02762d180068137173400340858b92001a03ac5a9000d018e0a88edc80c30184713818d1c3501860c881511c31017e003805f02be01dc2b58c3707de02da02fc007187a017c00385a305f1017e49181a880bb05c40ba40559b66151c6d6404d89060392018c0310fbd00de01a8063006d012e1e68bca8083027415d8bb6807b06ac0c881511a2900460088f9c806f00fc07f4013802604d2016c323000d00960d881bd15e1008e31b80218022194a00ec4ff000d005628080068023186401e801500be185430b865100463f6410f80410022008417f8613005a086401b825f003a001c397814107a2032470d40238ca2177c7f28011007a005430980231dce1854793861900be185c7818031224a1e144138e9d0ca200b478a822f009a12340128dd70095008e01180150ca2177c7f2803d0c2e1944012822f00a5009675b818d1d79008e00e8619007a005402f80110c2e184c30a86510bbe17f415a825f04663f940118785104e0094069805500ba0a6400581a080bb0ad412f80230f0a209c02e8e93091a3b8a02ec0d3056a097c0118789106e1e14413805d091a3bdc78c8f1705fe1a547e280391af2125c4bf8b0280bb3a640c68e9a80ab177c7f292a50e420a6402a8e931d3e1bbc75040258bfa18543098617007a004400a861900be0ad412f80230f121eb43c288270bbe19441198fe5003a01741608795207a00940eb405da54a1c8414c82bf00aa3a4c1e88de880ab123478d8ee30dde3c62011c02303c24d3476f404b85324a947924025853e3ba200ec03d002a185c328801d043e3f640124037806e3ada012c09b1e11007600a8011007a194400e40238062490405191251d9a097c79340219dbe3b8c0c78d10803b186402f86170c2a177c2fe8f091d463cac01881e50f0a209c39392a5053212347f28f1c802b007400a8002803b194400e800709fe01b405b802a803b194400e8fd90ca2185430b80210022021400886170ca2008c686818d1a1d008e32886150c2e1bec010401d8ca23f9c2ef80110ca20dd401a8505092e005430c86170c2a17f40128023004217f400e805c8047008c0258049003a3a5a011c021003a069c0bd8edd1cda008c9029124803b01d402a8020802b194400886170c2a177c00a8fe5003a00841178ec5031a3ae200ec6170bbe3f94030822f0df60072030c5df1fca034c28286190c2e0184042c075034e1bec76e40618bbe3f9424b85fd00aa017637d8d0c80ab06342908ced1f5e343a012c06100ea069c70c40218042347c0c68d2a8043069c03a8efc803b3aa40c68eaa802b034c32882b50a0a14242d2800b002a468c05b8084802b194428485050b4a184c2f0861f192202a401280f4802300547f4801d0c2e00441188d150ca2184c30c802100ba3bec736802326ca1e3485b80491c3208c468a80e102f6015200ec6510c2a184c30b86190042004402e82310bfa035c6758d1f1a36097c00380a5019603643c98fed23da078466482ef029e469400e40d9809a12346eb8299254a347200ec635009a0e0c19982030f263fb48f6903f1992007484040cb814a001c30986170462004406b86151a3e0dfc0658018814b185430b80a5002a001c2e48df301ae00441188d1f0bbe1bb41058d2081af19440d340a5802208c430b8d231dfe184c30b80111e1e004430c86171ce2194430b80210022017401193650f0a209c24691fd05324a94788405d843a3a5c11881a719e900463288075004208c430c86130c2a17f402e8ced1a5634a4018801080bb19440c640158c3200f4118861700ba017c010821d0c26185432885fd014a005406b8d2f00234d94290878d1fde1044008800681af01d4052c0531e06345c74c93650f0a209c8fe8e7b1e09014e0298d17034e3bda029c075031a3492016c0dd1e05008611686190ca2008200ac0751a65004600a84970ca214142e58651007a08c41168015002206b424b85050bbe168c7f280370ca2125c00a85050c2a185c11885df1fca010430c803d00be09549208785104e08743098053254a00b41dd801880a7014c6928cf7223634c2029c18f014a47f474d40118c32125c282805f0c2e184c30a85df01be032c24f84970a0a03647f280d7018a004412f803799fe063c75e40118b52125c99a850516c603e46f98011006e043c01580531a49037e7f280dd9e2a063c69740d79972063c6bc40c999ba063c71340158462185c30a8651000e032400a825b0e360dec020815900310056328801506f2036a00ac0cd0192194406c8497045a08c432880d7186e2eb409b8015056e32045b480a10c3d035e00392a50c2e18542ef85e31be61ba439440c98192034c32881b5043a08b4118803d0c3201d40108fe900be33dc26c829f1cf634c2064c651046200f430980751fd234ba01ec6170c2619442ef803d015e071400180d7093205fc24d8fe5019203c46bd40d78ca200f405781c50006185c06b80dd00ee)) (q (ReplayFast.packedGroup 6 0xa418590cd008d004e006836b020100460648007805a0384011802d0036004c368803100223cf41b48019188602240b58e130ac20e0c0b380068063004c3688031002200b4011801b00261a2c721808902a900c6009801880470044011801b005a004c345816b01c200c42b0856b000e4c4c0b3828307064c14689403180d642cc0224023804600b2008c02d02d600c404f807f06da0042018c0dd005b006c0068acd0026003457d8b1b164e02241b580b31eee0c3200dc01b0112004c006802d16362c9c18d82c5012a0f2c01c86591ef22b5a00dc00d005a2bea009c013022601e40ef401380b602da004c3bb013a144c0b38063003a0c2400992c705ca006c018841b083200a400440318a2603dc08580d88053106c20c80bb0255006e1dd809d00261c9c392915123e20c4407d400d801a006c018836b005200cc6438b690b42035a019c36b0b3638243be885924b2035c5ba4029803600340148039052a15ac643402986d6006c00680a1006638243be885924b21dd43ea80a10bae17dc0208c1f00a200a2019c0a9190e16840588c150792017490e401b817a0034018801b028600e200dc36b0142006c5b485c3063100c600680c0803702440598320801b02dc006836b0746147c0508193014602bc07180d30b3e024c068838d0792035c3bc87750ff21f541c282b5002e303c5a48b89006603f41238665018a00c41b78038802f059c03a400d816e028400d808f015e30c42cf809300ea005c3bc87f901fa100404580d9022a1abc0b38c01001a00e48129315188501d62b080e48037028c00d856101cd006e057809d0a26162c24480a1002e1ddc3da87790ff2024c2cf807502ce30c460084a3015a1004332808b01b204543579315029a310c98c8038802f030c06f80bf1886036c01c40099cfe144c04e8009003603e400b4033816a391405640038066000a025c04b0005005600a80a48077000c00a803a818f0054063400b8016000a03ec01500f902b6056800281fb07ec0014065802a0192020c015008103c60c0800281cf00542f340e5802a088a071c15b0005037e3e1800281af1d9400140d3a51e000a068caed0005033666a8002818b005495740c3a5ca000a05fc19d000502d692880028123024400140b3857a000a049c093000502ae00a80c4814f005406840a18362000a044c1bd0005021e0db8002804b005400181b1037a02ac0128afd26222b3203ac01509ca03f2038c76707b61ab2026c04d03a603c437280d50da21ab429740538006027403a8105186d002600a84350c76014c004405d82463e2496487d50d5e1994043877510ee4a0202dc1cf0165011603a909c807f02346044037802a022201ac0d301b2106c850403380662c9c01a82ef0066029c368805b029e1af40d88d9a806b321c019c13b16361afc08e82ef0da2016c0a7808d1b95000e00a8002805700fc05f4009802a1414004402180d6005a00ac1d9002a037c0108071004201140898033005603340728015006a00dc07f81030a9e084c0b280a10e52038c95291650d9a01740bd80450226008401a801501fe00dc08180a10d1600cc01580e501ae05d202ec04502261a2c019802b016a0084072805d0186035e9be871880bb017466740b5802a027a01bc015007a008407281d9006e1b82054c3a301690296111802780b601da011c02100ea141404b401180420224013804d0022008c394407f897a02a405283bd00fe043205ac3b1188500f6240803c80df0b4c06b406d8e521c9c0888083010a162a033c067003d00ce00a8097016a01b403781170212454c01a80e7006608da084c015013101be00a809902be0054010803500de01b40ec91db097d041e154882a81fb017c06340e3802a00dc26040d58be23eb2040c03501020a9c068403b803e342406a8d6f0076419202dc05b02ba057c16680e281d7494c064802102be06a42f3404b8b423d7c1ae82df0d722134429885522521ee43a28763032a0d0419f86ff009603aa073c03501ce0082003c0070a9102ae0558af303622812055c1bd0155009e5ec80268013045c00480e88187030c0d9800e81db43340a740db8d96045406940c7818e139405940c789ca027c001810701fa02bc06d8b1515da1dd43ea8c7d01da00ac063815b259e0fec5d28b630052303a083c4e501bd03b605784e501d9031e05784e5018e00ac076c0df01d9031e05780db000606c40638005162903b606d80fd01da057460740ed8006139404f80db162a2bb43ba87d5036e132463e40db89d6000a063c003037a30c2055c1b313ad029e05382ef023a02aa030c0150a09008601081d9002a0264083405f816a025a022c015012d008602f8015018e01dc010863b007a01840be823100890086010805e818f017c00a806d1fce00f202fc01501b6045a00ec09d1ff1005600e80ed002a017c06340db80da036a076c84b01d9031e063807681db00540104009820e10e428980ed03ce0022083cde7084610942ef8fe501d1014e04e8600807b00f40294105836e2c6a07cd1f104a1002604e80f90012198a07ec0af000613ac618409587920cda045c51301ed018e04e808a80bf017c0af843880bf01b402680350ef608dc11e837907020dfc0668fd700be177c04a8422808b01140c88062808b3b7c0c68ee2800f011400340fb83d2) (q (ReplayFast.packedGroup 4 0x2e40728221000602d4049859f0aaa1df4078885909ca3d7c04c8c8680030014007800702ae03942aa8053012e139408180710b1600040538015007203ac03691650a3900560098005001602e400180871802012c6214003800a0044009800b15f603bc32c4001800a004c00380e50352055c05c81d5019e0004962919901d601a2000c0050026004400780070016000c14c80e5035201cc2aa87291e7e0aac747803b1a1201545e5804903163b4423b82271d760724000401382ba001a005c00b000d004601b8006801f001402f81cf000e057c0d480e4801b002404b807303a6027439490bd02ae03a401e86e10056010c066822d1e71002600181a9002a057c03b4007800601da002c027000700240028177000e00bc065800d00060dec01c4005800e0234007816b000a03240a74005800a001a007c007000a032400383b307d605ac00383b307da0204076400d809e001a004c007011a00bc00280f301ea01ec04e800300de00fc3458f3d00fa361a003c0070012019403a4009802e001c05b80a3000e02740b5800925361ab495887668013004400380b702d6002400e8079006a03543564009800e004403c8063002602dc006816b0012003c0128e0f02d6001c05b801100f20024055807900c600743b386ad01060594330812b0042) (ReplayFast.packedGroup 3 0x815f000d000600780070172000436b8729001a42f403080730006001402682fc800b001400080e50dba0022001c0050002039436e80030013004c0028659010e3002001c0070016001400780010dae0034394806100e61d9c39280850b1642f40ab80e500ce0aac1169165024a015c296851c8003004c005800501720394000809b01921c9480092b125661b1400180191c0215540294003859e001a000c007001e055c000801f000600e4075919900120214038858a8013001c005800f002602e40759001001201cc063810323ba37ec71b8e2701d2454c08386fb045a0162001c00f000a00440058001015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33386 : (runProg 6 (evenMask 217) (s33386,get4 s33386 0) p33386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h44 h56 h60 h64 h79 h80 h84 h103 h108 h120 h124 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s33386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z4847,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1712,(R (R Z5659 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z7431 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4032,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1135,Z4993,Z1135,Z1135⟩,⟨(R Z1866 u108 108),(R (R Z5839 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,(R Z7545 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z406,(R (R Z4355 u56 56) u120 120),Z406,Z406⟩,⟨Z1323,(R Z5149 u103 103),Z1323,Z1323⟩,⟨Z2074,Z6823,Z2074,Z2074⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7742,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z586 u11 11),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u84 Z1456 84),Z5519,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2305 45),Z7024,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1026 84),(R (R Z4885 u56 56) u120 120),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1756,Z5711,Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7450 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z4080,Z276,Z276⟩,⟨Z1161,Z5019,Z1161,Z1161⟩,⟨Z1945,(R Z6343 u80 80),Z1945,Z1945⟩,⟨(R u113 Z2921 113),Z7610,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4446,Z478,Z478⟩,⟨Z1349,(R (R Z5179 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u44 Z2150 44),Z6846,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3242 127),Z7789,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z695,(R (R Z4695 u56 56) u120 120),Z695,Z695⟩,⟨(R u29 Z1502 29),(R Z5560 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z7203,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R Z4917 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z295,Z4114,Z295,Z295⟩,⟨(R (R Z1224 u20 20) u56 56),Z5045,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1965,Z6729,Z1965,Z1965⟩,⟨Z2971,Z7655,Z2971,Z2971⟩⟩,⟨⟨Z501,Z4527,Z501,Z501⟩,⟨(R Z1384 u11 11),Z5438,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2189,(R Z6902 u80 80),Z2189,Z2189⟩,Z3328⟩,⟨⟨Z796,Z4744,Z796,Z796⟩,⟨(R u93 Z1534 93),Z5592,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u44 Z2440 44),Z7257,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3581⟩⟩,⟨⟨⟨Z178,Z3976,Z178,Z178⟩,⟨Z1111,(R Z4971 u103 103),Z1111,Z1111⟩,⟨Z1834,(R (R Z5798 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2726 113),Z7509,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z370,(R (R Z4174 u56 56) u120 120),Z370,Z370⟩,⟨(R u29 Z1266 29),Z5122,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2001 u7 7),(R Z6788 u80 80),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u127 Z3038 127),(R Z7696 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u75 Z548 75),Z4583,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u60 Z1420 60),(R Z5483 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6951,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3393⟩,⟨⟨(R Z905 u20 20),(R (R Z4809 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1645,(R (R Z5621 u56 56) u120 120),Z1645,Z1645⟩,⟨(R u113 Z2507 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),Z4854,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1733,Z5675,Z1733,Z1733⟩,⟨(R u49 Z2528 49),(R Z7435 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z255,Z4042,Z255,Z255⟩,⟨Z1140,(R (R Z4998 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1871,(R (R Z5853 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2783 u120 120),Z7567,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4378,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1330,(R Z5157 u103 103),Z1330,Z1330⟩,⟨(R (R Z2081 u103 103) u120 120),Z6827,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3182 u64 64),(R Z7747 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z605,Z4656,Z605,Z605⟩,⟨(R u29 Z1471 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R Z7035 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1031 84),Z4896,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1762,Z5719,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R Z7455 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z4088,Z283,Z283⟩,⟨(R u71 Z1180 71),(R (R Z5025 u56 56) u120 120),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z1949,Z6501,Z1949,Z1949⟩,⟨(R u113 Z2934 113),Z7633,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z484,Z4462,Z484,Z484⟩,⟨Z1355,Z5419,Z1355,Z1355⟩,⟨Z2170,Z6851,Z2170,Z2170⟩,⟨(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),Z7810,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4714 u56 56) u120 120),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1506 29),Z5566,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R Z7214 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3866,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4954,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5769,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z7484 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z299,Z4138,Z299,Z299⟩,⟨Z1229,Z5096,Z1229,Z1229⟩,⟨Z1969,Z6754,Z1969,Z1969⟩,⟨Z2990,(R Z7659 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z505,Z4536,Z505,Z505⟩,⟨(R u75 Z1394 75),(R (R Z5450 u56 56) u120 120),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2229,(R Z6933 u80 80),Z2229,Z2229⟩,Z3337⟩,⟨⟨(R Z800 u15 15),Z4749,(R Z800 u15 15),(R Z800 u15 15)⟩,⟨(R u29 Z1554 29),Z5601,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2475,Z7290,Z2475,Z2475⟩,Z3593⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,⟨Z1117,(R (R Z4975 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u44 Z1838 44),(R (R Z5807 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2743,Z7517,Z2743,Z2743⟩⟩,⟨⟨(R Z374 u7 7),Z4314,(R Z374 u7 7),(R Z374 u7 7)⟩,⟨(R u93 Z1292 93),Z5132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,Z6794,Z2032,Z2032⟩,⟨(R Z3049 u124 124),Z7708,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4599,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u60 Z1429 60),(R (R Z5490 u56 56) u120 120),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6973,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3413⟩,⟨⟨(R u84 Z920 84),Z4827,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1654 u95 95),(R (R (R Z5628 u56 56) u103 103) u120 120),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u113 Z2511 113),(R Z7415 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),Z4861,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1737,(R Z5685 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z7440 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z4066,Z261,Z261⟩,⟨Z1144,Z5005,Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z6055,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7577 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R Z4406 u56 56) u120 120),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1341,(R Z5165 u103 103),Z1341,Z1341⟩,⟨Z2107,Z6831,Z2107,Z2107⟩,⟨Z3198,(R Z7765 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4666,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z7191 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1035 84),Z4908,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1788,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z7462 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z287,Z4096,Z287,Z287⟩,⟨(R u71 Z1193 71),(R (R (R Z5032 u56 56) u103 103) u120 120),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z1954,(R Z6716 u80 80),Z1954,Z1954⟩,⟨(R u60 Z2947 60),Z7640,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z489,Z4491,Z489,Z489⟩,⟨Z1359,Z5424,Z1359,Z1359⟩,⟨Z2180,Z6859,Z2180,Z2180⟩,⟨Z3306,Z7844,Z3306,Z3306⟩⟩,⟨⟨Z788,Z4736,Z788,Z788⟩,⟨(R u29 Z1510 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),Z7235,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3563⟩⟩,⟨⟨⟨Z152,Z3875,Z152,Z152⟩,⟨(R u93 Z1088 93),Z4959,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1826 44),(R (R Z5775 u56 56) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u84 Z2670 84),Z7489,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z4155,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨Z1235,Z5103,Z1235,Z1235⟩,⟨Z1973,Z6761,Z1973,Z1973⟩,⟨(R Z2995 u124 124),Z7676,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z509,Z4546,Z509,Z509⟩,⟨(R u75 Z1402 75),Z5462,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6937 u80 80),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4757,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1623,(R Z5609 u103 103),Z1623,Z1623⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R Z7400 u80 80),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩,Z3613⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4011,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1122,Z4981,Z1122,Z1122⟩,⟨Z1850,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1850,Z1850⟩,⟨(R Z2757 u56 56),(R Z7530 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u71 Z380 71),Z4327,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1309,Z5139,Z1309,Z1309⟩,⟨Z2039,(R Z6805 u64 64),Z2039,Z2039⟩,⟨(R u60 (R u44 Z3060 44) 60),Z7725,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4606 u56 56) u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u84 Z1441 84),(R (R Z5499 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6984,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3434⟩,⟨⟨(R u84 Z924 84),Z4831,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5634 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z7421 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1022 84),Z4866,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1752,(R (R Z5694 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2552 113),(R Z7444 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z4074,Z267,Z267⟩,⟨Z1148,Z5010,Z1148,Z1148⟩,⟨Z1936,(R Z6309 u80 80),Z1936,Z1936⟩,⟨(R u127 Z2831 127),Z7589,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z471,Z4434,Z471,Z471⟩,⟨Z1345,Z5173,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z6842,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3206 u125 125),Z7773,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z685,Z4686,Z685,Z685⟩,⟨(R u93 Z1493 93),Z5549,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z7197 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1039 84),(R Z4913 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5736,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u113 Z2603 113),(R Z7466 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z291,Z4104,Z291,Z291⟩,⟨Z1204,(R (R Z5038 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1961,Z6723,Z1961,Z1961⟩,⟨(R u60 Z2959 60),Z7649,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z497,Z4518,Z497,Z497⟩,⟨Z1369,Z5433,Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z6876,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3319⟩,⟨⟨Z792,Z4740,Z792,Z792⟩,⟨(R u93 Z1530 93),Z5587,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z7245,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3572⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3879,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1102,Z4964,Z1102,Z1102⟩,⟨Z1830,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2713 113),Z7503,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z366,Z4166,Z366,Z366⟩,⟨(R u84 Z1244 84),Z5113,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1978,(R Z6783 u80 80),Z1978,Z1978⟩,⟨(R u60 Z3003 60),Z7685,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u75 Z541 75),(R (R Z4574 u56 56) u120 120),(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1414,Z5471,Z1414,Z1414⟩,⟨(R u44 Z2247 44),(R Z6943 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4761,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1630 u64 64),Z5615,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u49 Z2494 49),(R Z7405 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3617⟩⟩,⟨⟨⟨(R Z218 u7 7),Z4023,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨Z1128,Z4986,Z1128,Z1128⟩,⟨Z1857,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1857,Z1857⟩,⟨Z2769,Z7541,Z2769,Z2769⟩⟩,⟨⟨(R u71 Z386 71),Z4343,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1317,Z5143,Z1317,Z1317⟩,⟨(R Z2051 u56 56),Z6818,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u60 Z3067 60),Z7735,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z582,(R Z4623 u103 103),Z582,Z582⟩,⟨(R u84 Z1447 84),Z5511,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2300 45),Z7001,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨Z936,Z4839,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5643 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7425 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z960 u20 20),Z4849,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1723,(R (R Z5668 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z7432 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4034 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1137,Z4995,Z1137,Z1137⟩,⟨(R Z1868 u108 108),(R (R Z5843 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2780,Z7558,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z414 1),Z4362,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5152,Z1327,Z1327⟩,⟨(R (R Z2077 u103 103) u120 120),Z6824,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3158,Z7743,Z3158,Z3158⟩⟩,⟨⟨(R u75 Z593 75),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R Z1462 u124 124),(R Z5524 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),Z7028,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1028 84),Z4887,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1759,Z5712,Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R Z7451 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z4083,Z277,Z277⟩,⟨(R Z1169 u7 7),Z5022,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z1946,Z6449,Z1946,Z1946⟩,⟨(R u113 Z2927 113),(R Z7611 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z480,Z4450,Z480,Z480⟩,⟨Z1352,(R (R Z5183 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u44 Z2151 44),(R Z6847 u64 64),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7803,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z696,(R (R Z4696 u56 56) u120 120),Z696,Z696⟩,⟨(R u29 Z1503 29),(R Z5561 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z7207,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1050 29),Z4919,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1819,(R (R Z5748 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z7480 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z4115,Z296,Z296⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z5047 u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1966,(R Z6730 u64 64),Z1966,Z1966⟩,⟨Z2978,Z7656,Z2978,Z2978⟩⟩,⟨⟨Z502,Z4530,Z502,Z502⟩,⟨(R Z1385 u11 11),(R (R Z5439 u56 56) u120 120),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u44 Z2191 44),Z6912,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3331⟩,⟨⟨Z797,Z4745,Z797,Z797⟩,⟨(R u93 Z1535 93),Z5593,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u44 Z2442 44),Z7267,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3585⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3978,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1112,Z4972,Z1112,Z1112⟩,⟨(R u44 Z1835 44),Z5800,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2731 u125 125),Z7510,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z371,(R (R Z4175 u56 56) u120 120),Z371,Z371⟩,⟨(R u93 Z1281 93),(R (R Z5123 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2002 u7 7),(R Z6790 u80 80),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R u127 Z3042 127),Z7697,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R Z4592 u103 103),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u60 Z1423 60),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2253 44),Z6954,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3395⟩,⟨⟨(R Z906 u20 20),(R Z4818 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1647,Z5623,Z1647,Z1647⟩,⟨(R u113 Z2508 113),(R Z7411 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z988 u67 67),(R (R Z4855 u56 56) u120 120),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1734,(R (R Z5676 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2529 49),(R Z7436 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z256,Z4050,Z256,Z256⟩,⟨Z1141,Z5002,Z1141,Z1141⟩,⟨(R u45 Z1873 45),Z5855,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2784 u120 120),Z7569,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4395,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,Z5159,Z1335,Z1335⟩,⟨(R Z2082 u120 120),(R Z6828 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3183,(R Z7758 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4658 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1472 29),Z5530,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z7188 u80 80),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1032 84),(R (R Z4899 u56 56) u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1763,(R (R Z5721 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2579 49),(R Z7456 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z284,(R Z4092 u103 103),Z284,Z284⟩,⟨(R u71 Z1184 71),Z5027,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z1950,Z6503,Z1950,Z1950⟩,⟨(R u113 Z2939 113),Z7634,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z485,Z4470,Z485,Z485⟩,⟨Z1356,Z5421,Z1356,Z1356⟩,⟨Z2171,Z6853,Z2171,Z2171⟩,⟨(R u127 Z3293 127),(R Z7816 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R (R Z4715 u56 56) u120 120),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5567,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z7224,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4955,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1823 44),(R (R Z5770 u56 56) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,(R Z7486 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4142,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1230,Z5097,Z1230,Z1230⟩,⟨Z1970,Z6755,Z1970,Z1970⟩,⟨Z2991,Z7662,Z2991,Z2991⟩⟩,⟨⟨Z506,(R (R Z4538 u56 56) u120 120),Z506,Z506⟩,⟨Z1395,Z5458,Z1395,Z1395⟩,⟨(R u75 Z2230 75),(R Z6934 u80 80),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3339⟩,⟨⟨(R Z802 u15 15),Z4753,(R Z802 u15 15),(R Z802 u15 15)⟩,⟨(R u29 Z1555 29),Z5603,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R Z7291 u64 64),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4002,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1118,Z4977,Z1118,Z1118⟩,⟨Z1845,Z5809,Z1845,Z1845⟩,⟨Z2752,(R Z7521 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R Z376 u7 7),Z4318,(R Z376 u7 7),(R Z376 u7 7)⟩,⟨(R u93 Z1293 93),Z5133,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2034,Z6796,Z2034,Z2034⟩,⟨(R u60 Z3054 60),Z7709,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨(R u60 Z1432 60),Z5492,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6974,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3417⟩,⟨⟨(R u84 Z921 84),Z4828,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1655 u80 80) u95 95),(R Z5630 u103 103),(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u113 Z2512 113),(R Z7417 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),Z4862,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1749,Z5688,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z7441 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z4067,Z262,Z262⟩,⟨Z1145,Z5006,Z1145,Z1145⟩,⟨(R u109 Z1917 109),Z6193,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2803,Z7580,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z452 65),Z4422,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,(R Z5167 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2110 109),Z6834,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3199,Z7770,Z3199,Z3199⟩⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u29 Z1483 29),Z5542,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2332 45),(R Z7192 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1036 84),Z4909,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1789,Z5732,Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z7463 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z288,Z4099,Z288,Z288⟩,⟨(R Z1196 u95 95),(R Z5034 u103 103),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1956,Z6719,Z1956,Z1956⟩,⟨(R u60 Z2950 60),(R Z7642 u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z491,Z4494,Z491,Z491⟩,⟨Z1360,Z5426,Z1360,Z1360⟩,⟨Z2182,Z6860,Z2182,Z2182⟩,⟨(R (R Z3316 u120 120) u124 124),Z7846,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z789,Z4737,Z789,Z789⟩,⟨(R u93 Z1527 93),(R (R Z5577 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z7236,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3564⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨Z1091,Z4960,Z1091,Z1091⟩,⟨(R u44 Z1827 44),(R (R Z5779 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7493,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,⟨(R u84 Z1238 84),Z5109,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1974,(R Z6779 u80 80),Z1974,Z1974⟩,⟨(R Z2996 u124 124),Z7679,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z510,Z4556,Z510,Z510⟩,⟨(R u75 Z1406 75),Z5467,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u44 Z2243 44),(R Z6938 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4758,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1627,Z5610,Z1627,Z1627⟩,⟨(R u49 Z2490 49),(R Z7401 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4015,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,Z4982,Z1124,Z1124⟩,⟨Z1851,(R Z5821 u103 103),Z1851,Z1851⟩,⟨(R Z2758 u56 56),Z7531,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u71 Z382 71),Z4330,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1310,(R Z5140 u103 103),Z1310,Z1310⟩,⟨Z2043,Z6806,Z2043,Z2043⟩,⟨(R u60 Z3061 60),(R Z7726 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,(R (R Z4607 u56 56) u120 120),Z579,Z579⟩,⟨Z1442,Z5501,Z1442,Z1442⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6987,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3451⟩,⟨⟨Z926,Z4833,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5636,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3758,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1023 84),(R (R Z4872 u56 56) u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1753,(R (R Z5698 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R Z7445 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z269,Z4075,Z269,Z269⟩,⟨Z1149,(R Z5013 u103 103),Z1149,Z1149⟩,⟨Z1937,(R Z6337 u80 80),Z1937,Z1937⟩,⟨(R (R Z2836 u103 103) u120 120),Z7597,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z472,Z4436,Z472,Z472⟩,⟨Z1346,(R (R Z5174 u56 56) u120 120),Z1346,Z1346⟩,⟨(R u109 Z2122 109),Z6843,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3207 u125 125),Z7774,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z692,Z4687,Z692,Z692⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z5553,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u45 Z2336 45),(R Z7199 u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1040 84),Z4914,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5738,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7467 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,(R (R Z4106 u56 56) u120 120),Z292,Z292⟩,⟨Z1209,Z5040,Z1209,Z1209⟩,⟨Z1962,Z6725,Z1962,Z1962⟩,⟨(R u60 Z2961 60),Z7650,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z498,Z4519,Z498,Z498⟩,⟨(R Z1381 u11 11),Z5434,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2186 u108 108),(R Z6877 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3320⟩,⟨⟨Z793,Z4741,Z793,Z793⟩,⟨(R u93 Z1531 93),Z5589,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z7248,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3574⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3881,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1105,Z4967,Z1105,Z1105⟩,⟨Z1831,(R Z5794 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2714 113),Z7504,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z367,Z4167,Z367,Z367⟩,⟨(R Z1251 u120 120),Z5116,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1983,(R Z6784 u80 80),Z1983,Z1983⟩,⟨(R u60 Z3008 60),(R Z7686 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u75 Z542 75),(R (R Z4575 u56 56) u120 120),(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1416,Z5475,Z1416,Z1416⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z6944 u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3366⟩,⟨⟨Z883,Z4763,Z883,Z883⟩,⟨(R Z1631 u64 64),(R Z5617 u103 103),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u49 Z2495 49),(R Z7406 u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4024,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1131,(R (R Z4987 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1860,(R Z5830 u103 103),Z1860,Z1860⟩,⟨Z2770,Z7542,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z389 71),Z4347,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1318,(R (R Z5144 u56 56) u120 120),Z1318,Z1318⟩,⟨Z2067,Z6819,Z2067,Z2067⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7736,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4624 u103 103),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u84 Z1450 84),Z5515,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2301 45),Z7004,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3456⟩,⟨⟨Z953,Z4840,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5645,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R Z7426 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z967 84),(R Z4851 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1725,(R Z5672 u103 103),Z1725,Z1725⟩,⟨(R u49 Z2526 49),(R (R Z7433 u64 64) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4035 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,Z4996,Z1138,Z1138⟩,⟨(R Z1869 u108 108),Z5845,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2781 u120 120),Z7559,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4370,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1328,(R (R Z5153 u56 56) u120 120),Z1328,Z1328⟩,⟨(R (R Z2079 u103 103) u120 120),Z6825,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R Z3180 u64 64),Z7744,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u75 Z594 75),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u29 Z1468 29),Z5526,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z7029,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1029 84),(R (R Z4890 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1760,(R (R Z5713 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z4086,Z281,Z281⟩,⟨(R Z1172 u7 7),Z5023,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1947,Z6451,Z1947,Z1947⟩,⟨(R u113 Z2928 113),Z7624,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z481,Z4452,Z481,Z481⟩,⟨Z1353,Z5185,Z1353,Z1353⟩,⟨(R u44 Z2152 44),Z6848,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),Z7808,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨Z714,Z4702,Z714,Z714⟩,⟨(R u29 Z1504 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z7210,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1051 29),Z4952,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1820 44),(R (R Z5757 u56 56) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),(R Z7481 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z297,Z4130,Z297,Z297⟩,⟨(R (R Z1227 u20 20) u56 56),Z5049,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1967,(R Z6749 u80 80),Z1967,Z1967⟩,⟨Z2979,Z7657,Z2979,Z2979⟩⟩,⟨⟨Z503,Z4531,Z503,Z503⟩,⟨(R u75 Z1389 75),Z5448,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u44 Z2194 44),Z6914,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3333⟩,⟨⟨(R Z798 u15 15),Z4746,(R Z798 u15 15),(R Z798 u15 15)⟩,⟨(R u93 Z1536 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u44 Z2453 44),Z7284,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3589⟩⟩,⟨⟨⟨Z180,Z3990,Z180,Z180⟩,⟨Z1114,Z4973,Z1114,Z1114⟩,⟨(R u44 Z1836 44),Z5802,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2734,(R Z7511 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z372,(R (R Z4176 u56 56) u120 120),Z372,Z372⟩,⟨(R u93 Z1286 93),Z5125,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2030,(R Z6791 u80 80),Z2030,Z2030⟩,⟨(R u127 Z3043 127),Z7702,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4595,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨Z1425,Z5488,Z1425,Z1425⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6956,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3408⟩,⟨⟨(R Z907 u20 20),(R (R Z4822 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1650,(R Z5625 u103 103),Z1650,Z1650⟩,⟨(R u113 Z2509 113),(R Z7412 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1016 84),Z4857,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1735,(R Z5680 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z7438 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z258,Z4062,Z258,Z258⟩,⟨Z1142,Z5003,Z1142,Z1142⟩,⟨(R u45 Z1886 45),(R (R Z5858 u56 56) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2785,Z7575,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z441 65),Z4402,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1336,Z5160,Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z6829,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3195,Z7761,Z3195,Z3195⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4659 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z5536,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z7189 u80 80),Z2329,Z2329⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1033 84),Z4906,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1765,(R Z5725 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z7458 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z4094,Z285,Z285⟩,⟨(R u71 Z1186 71),(R Z5029 u103 103),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z1951,Z6681,Z1951,Z1951⟩,⟨(R Z2942 u125 125),Z7635,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z486,(R Z4482 u103 103),Z486,Z486⟩,⟨Z1357,Z5422,Z1357,Z1357⟩,⟨Z2172,Z6857,Z2172,Z2172⟩,⟨(R u127 Z3294 127),Z7835,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4716 u56 56) u120 120),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z7229,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4956,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5772,Z1824,Z1824⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7487 u64 64) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4146,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨(R u84 Z1232 84),(R (R Z5098 u56 56) u120 120),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1971,Z6756,Z1971,Z1971⟩,⟨(R Z2993 u124 124),Z7664,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z507,(R (R Z4539 u56 56) u120 120),Z507,Z507⟩,⟨(R u75 Z1396 75),Z5459,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2231 75),(R Z6935 u80 80),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4754,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5604 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R Z7398 u80 80),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4006,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1119,Z4979,Z1119,Z1119⟩,⟨Z1847,(R (R Z5812 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2754,Z7522,Z2754,Z2754⟩⟩,⟨⟨(R Z377 u7 7),Z4322,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1304,(R (R Z5134 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2035,Z6797,Z2035,Z2035⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7710,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨Z576,Z4602,Z576,Z576⟩,⟨(R Z1434 u20 20),Z5494,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6979,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3418⟩,⟨⟨(R u84 Z922 84),Z4829,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z1656 u80 80) u95 95),Z5632,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u113 Z2513 113),(R Z7418 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1020 84),Z4863,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1750,(R (R Z5689 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z7442 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z4070,Z263,Z263⟩,⟨Z1146,Z5007,Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z6305 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2809 u56 56) u63 63),Z7585,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1343,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2115 109),Z6839,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3202,Z7771,Z3202,Z3202⟩⟩,⟨⟨Z682,Z4674,Z682,Z682⟩,⟨(R u93 Z1485 93),(R Z5543 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z7194 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1037 84),Z4910,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1799,Z5733,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7464 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z289,Z4100,Z289,Z289⟩,⟨Z1201,Z5036,Z1201,Z1201⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨(R u60 Z2957 60),Z7643,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z492,(R (R Z4498 u56 56) u120 120),Z492,Z492⟩,⟨Z1362,(R (R Z5427 u56 56) u120 120),Z1362,Z1362⟩,⟨(R Z2183 u108 108),(R Z6862 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,(R Z7847 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z790,Z4738,Z790,Z790⟩,⟨(R u93 Z1528 93),Z5579,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),(R Z7237 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3566⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3877,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,Z4961,Z1095,Z1095⟩,⟨Z1828,(R (R Z5784 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z7501,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z364,Z4163,Z364,Z364⟩,⟨(R u84 Z1239 84),Z5110,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1975,(R Z6781 u80 80),Z1975,Z1975⟩,⟨(R Z2998 u124 124),Z7680,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z511,(R Z4560 u103 103),Z511,Z511⟩,⟨(R Z1408 u95 95),Z5468,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z6940 u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3355⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4759,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),Z5611,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2491 49),(R Z7402 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3615⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4016,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1125,(R Z4983 u103 103),Z1125,Z1125⟩,⟨Z1854,(R Z5823 u103 103),Z1854,Z1854⟩,⟨(R Z2760 u56 56),Z7534,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u71 Z383 71),(R Z4338 u103 103),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1315,Z5141,Z1315,Z1315⟩,⟨Z2045,Z6808,Z2045,Z2045⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7731 u64 64),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u44 Z580 44),Z4614,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u84 Z1444 84),(R (R Z5504 u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u44 Z2264 44),Z6989,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3452⟩,⟨⟨Z927,(R (R Z4834 u56 56) u120 120),Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7423 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R u84 Z1024 84),(R (R (R Z4879 u56 56) u103 103) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1754,Z5700,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z7447 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z4078,Z270,Z270⟩,⟨Z1153,Z5015,Z1153,Z1153⟩,⟨Z1940,(R Z6339 u80 80),Z1940,Z1940⟩,⟨Z2893,Z7607,Z2893,Z2893⟩⟩,⟨⟨Z475,Z4442,Z475,Z475⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨Z2133,Z6844,Z2133,Z2133⟩,⟨(R Z3208 u125 125),(R Z7775 u64 64),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z693,(R (R Z4693 u56 56) u120 120),Z693,Z693⟩,⟨Z1500,Z5554,Z1500,Z1500⟩,⟨(R u45 Z2337 45),(R Z7200 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1041 84),Z4915,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1815 u67 67),(R (R Z5739 u56 56) u120 120),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2605 113),(R Z7476 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,(R (R Z4107 u56 56) u120 120),Z293,Z293⟩,⟨Z1215,Z5042,Z1215,Z1215⟩,⟨Z1963,Z6726,Z1963,Z1963⟩,⟨(R u60 Z2962 60),Z7652,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z499,(R Z4522 u103 103),Z499,Z499⟩,⟨Z1382,(R Z5435 u103 103),Z1382,Z1382⟩,⟨Z2187,Z6881,Z2187,Z2187⟩,Z3325⟩,⟨⟨Z794,Z4742,Z794,Z794⟩,⟨(R u93 Z1532 93),(R Z5590 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z7249,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3575⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3974,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1107,Z4968,Z1107,Z1107⟩,⟨(R u44 Z1832 44),Z5796,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2719 113),Z7506,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z368,Z4170,Z368,Z368⟩,⟨Z1254,Z5118,Z1254,Z1254⟩,⟨(R Z1999 u7 7),(R Z6785 u80 80),(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R u60 Z3009 60),Z7688,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R (R Z4576 u56 56) u120 120),(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u60 Z1417 60),Z5476,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u44 Z2249 44),(R (R Z6945 u64 64) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3368⟩,⟨⟨Z900,(R (R Z4764 u56 56) u120 120),Z900,Z900⟩,⟨(R Z1632 u64 64),Z5619,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u49 Z2505 49),(R Z7408 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4027,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1132,Z4989,Z1132,Z1132⟩,⟨Z1863,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1863,Z1863⟩,⟨Z2777,Z7543,Z2777,Z2777⟩⟩,⟨⟨Z395,Z4350,Z395,Z395⟩,⟨Z1321,Z5146,Z1321,Z1321⟩,⟨Z2069,Z6820,Z2069,Z2069⟩,⟨(R u60 (R u44 Z3072 44) 60),Z7738,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4627 u103 103),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1451,Z5516,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z7011,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3458⟩,⟨⟨Z954,Z4844,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5648 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R Z7428 u80 80),Z2522,Z2522⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z969 84),Z4852,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1729,Z5674,Z1729,Z1729⟩,⟨(R u49 Z2527 49),(R Z7434 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,(R (R Z4036 u56 56) u120 120),Z247,Z247⟩,⟨Z1139,Z4997,Z1139,Z1139⟩,⟨(R Z1870 u108 108),(R (R Z5848 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2782 u120 120),(R Z7565 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z429 u11 11),Z4374,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1329,Z5155,Z1329,Z1329⟩,⟨(R (R Z2080 u103 103) u120 120),Z6826,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R Z3181 u64 64),Z7745,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u75 Z599 75),Z4651,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u29 Z1470 29),Z5527,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),(R Z7030 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1030 84),(R (R Z4894 u56 56) u120 120),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1761,(R Z5717 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2576 49),(R Z7453 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z4087,Z282,Z282⟩,⟨(R u71 Z1177 71),Z5024,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨Z1948,(R Z6489 u64 64),Z1948,Z1948⟩,⟨(R u113 Z2933 113),Z7625,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z483,(R (R Z4454 u56 56) u120 120),Z483,Z483⟩,⟨Z1354,(R (R Z5188 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2156,Z6850,Z2156,Z2156⟩,⟨(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z7809,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4704,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),(R Z5564 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z7212,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3540⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u93 Z1070 93),Z4953,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R (R Z7482 u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z4134,Z298,Z298⟩,⟨(R u84 Z1228 84),(R (R Z5052 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1968,Z6753,Z1968,Z1968⟩,⟨Z2989,Z7658,Z2989,Z2989⟩⟩,⟨⟨Z504,Z4534,Z504,Z504⟩,⟨Z1390,Z5449,Z1390,Z1390⟩,⟨(R u44 Z2197 44),(R Z6932 u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3335⟩,⟨⟨(R Z799 u15 15),(R (R Z4747 u56 56) u120 120),(R Z799 u15 15),(R Z799 u15 15)⟩,⟨Z1552,Z5596,Z1552,Z1552⟩,⟨(R Z2459 u64 64),Z7285,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3991,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1116,Z4974,Z1116,Z1116⟩,⟨Z1837,(R (R Z5803 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2742,Z7514,Z2742,Z2742⟩⟩,⟨⟨Z373,Z4182,Z373,Z373⟩,⟨(R u93 Z1287 93),Z5127,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2031,(R (R Z6792 u64 64) u80 80),Z2031,Z2031⟩,⟨(R u127 Z3044 127),Z7707,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),Z4596,(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u60 Z1426 60),Z5489,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2255 44),Z6971,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3410⟩,⟨⟨Z908,Z4824,Z908,Z908⟩,⟨(R (R Z1653 u80 80) u95 95),(R Z5627 u103 103),(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u113 Z2510 113),(R Z7414 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),Z4859,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1736,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2531 49),(R Z7439 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z259,Z4063,Z259,Z259⟩,⟨Z1143,(R Z5004 u103 103),Z1143,Z1143⟩,⟨(R u109 Z1905 109),(R (R Z5864 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u120 120),Z7576,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4404,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1337,(R (R Z5161 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u45 Z2090 45),Z6830,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3196,(R Z7762 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4660 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1474 29),Z5537,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R Z7190 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1034 84),Z4907,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1770,(R Z5726 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z7459 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z286,Z4095,Z286,Z286⟩,⟨(R u71 Z1190 71),(R Z5030 u103 103),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z1953,Z6683,Z1953,Z1953⟩,⟨Z2946,Z7638,Z2946,Z2946⟩⟩,⟨⟨Z488,Z4487,Z488,Z488⟩,⟨Z1358,(R Z5423 u103 103),Z1358,Z1358⟩,⟨Z2179,Z6858,Z2179,Z2179⟩,⟨(R u127 Z3300 127),Z7843,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z722 u77 77),Z4733,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1509 29),Z5572,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z7233,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨(R u93 Z1083 93),(R Z4958 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5774,Z1825,Z1825⟩,⟨(R u84 Z2664 84),(R (R Z7488 u64 64) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),Z4154,(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R u84 Z1233 84),Z5100,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z1972,Z6759,Z1972,Z1972⟩,⟨(R Z2994 u124 124),(R Z7666 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z508,(R (R Z4540 u56 56) u120 120),Z508,Z508⟩,⟨Z1401,(R (R Z5460 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u75 Z2235 75),(R Z6936 u80 80),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4755,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7399 u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3596⟩⟩,⟨⟨⟨Z185,Z4007,Z185,Z185⟩,⟨Z1121,Z4980,Z1121,Z1121⟩,⟨Z1848,(R Z5817 u103 103),Z1848,Z1848⟩,⟨(R Z2755 u56 56),Z7523,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z378 u7 7),Z4326,(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨Z2037,Z6798,Z2037,Z2037⟩,⟨(R u60 Z3056 60),(R Z7711 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z577,Z4604,Z577,Z577⟩,⟨Z1440,(R (R Z5495 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u44 Z2260 44),Z6980,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3420⟩,⟨⟨(R u84 Z923 84),(R Z4830 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1657 u80 80) u95 95),Z5633,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2514 113),(R Z7420 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3741,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1021 84),(R (R Z4864 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z265,Z4071,Z265,Z265⟩,⟨Z1147,(R (R Z5008 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1924,(R Z6307 u80 80),Z1924,Z1924⟩,⟨(R u127 Z2828 127),Z7588,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z465,Z4430,Z465,Z465⟩,⟨Z1344,(R Z5170 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z6840,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z3205 u125 125),Z7772,(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z684,(R (R Z4679 u56 56) u120 120),Z684,Z684⟩,⟨(R u93 Z1486 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R Z7196 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1038 84),Z4911,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1812 u103 103),(R (R Z5734 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R Z7465 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z4102,Z290,Z290⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨Z1960,Z6722,Z1960,Z1960⟩,⟨(R u60 Z2958 60),Z7644,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z496,Z4506,Z496,Z496⟩,⟨Z1365,Z5429,Z1365,Z1365⟩,⟨(R Z2184 u108 108),Z6875,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3318,(R Z7848 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z791,Z4739,Z791,Z791⟩,⟨(R u93 Z1529 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2381,Z7243,Z2381,Z2381⟩,Z3569⟩⟩,⟨⟨⟨Z163,Z3878,Z163,Z163⟩,⟨Z1101,(R (R Z4962 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u44 Z1829 44),(R Z5789 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2708 113),Z7502,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z4164,Z365,Z365⟩,⟨Z1241,(R (R Z5111 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1976,(R Z6782 u80 80),Z1976,Z1976⟩,⟨Z2999,(R Z7681 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z4567,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨Z1413,(R (R Z5469 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u44 Z2246 44),(R Z6941 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4760 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1629 u64 64),(R (R Z5613 u56 56) u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u49 Z2493 49),(R Z7403 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3616⟩⟩,⟨⟨⟨Z194,(R Z4020 u103 103),Z194,Z194⟩,⟨Z1127,Z4984,Z1127,Z1127⟩,⟨Z1856,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1856,Z1856⟩,⟨Z2768,Z7540,Z2768,Z2768⟩⟩,⟨⟨(R u71 Z385 71),(R Z4339 u103 103),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1316,Z5142,Z1316,Z1316⟩,⟨Z2048,Z6810,Z2048,Z2048⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7733,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u44 Z581 44),Z4615,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1445,Z5509,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z6991 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨Z934,Z4836,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5639 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7424 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1025 84),Z4884,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1755,(R (R Z5703 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z7448 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z4079,Z275,Z275⟩,⟨Z1155,(R (R Z5017 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1943,(R Z6341 u80 80),Z1943,Z1943⟩,⟨(R u49 Z2895 49),Z7609,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,Z4443,Z476,Z476⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨Z2136,Z6845,Z2136,Z2136⟩,⟨(R Z3209 u125 125),(R Z7786 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z694,(R (R Z4694 u56 56) u120 120),Z694,Z694⟩,⟨(R u29 Z1501 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z7201 u64 64) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,Z4916,Z1042,Z1042⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5743 u56 56) u120 120),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u113 Z2612 113),(R Z7477 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,(R (R Z4108 u56 56) u120 120),Z294,Z294⟩,⟨(R Z1222 u20 20),(R (R Z5043 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1964,Z6728,Z1964,Z1964⟩,⟨Z2965,Z7654,Z2965,Z2965⟩⟩,⟨⟨Z500,Z4526,Z500,Z500⟩,⟨(R Z1383 u11 11),Z5437,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2188 u108 108),(R Z6882 u64 64),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3326⟩,⟨⟨Z795,(R Z4743 u103 103),Z795,Z795⟩,⟨(R u93 Z1533 93),Z5591,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z7254,Z2435,Z2435⟩,Z3578⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3975,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨(R u44 Z1833 44),Z5797,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2720 113),Z7508,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z4172,Z369,Z369⟩,⟨(R u29 Z1255 29),Z5121,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2000 u7 7),(R Z6787 u80 80),(R Z2000 u7 7),(R Z2000 u7 7)⟩,⟨(R u127 Z3037 127),Z7689,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4582,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨Z1419,(R Z5482 u103 103),Z1419,Z1419⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6950,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3373⟩,⟨⟨(R Z904 u20 20),Z4800,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1643,Z5620,Z1643,Z1643⟩,⟨(R u113 Z2506 113),(R Z7409 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1133,Z4991,Z1133,Z1133⟩,⟨(R Z1865 u108 108),Z5838,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,Z7544,Z2778,Z2778⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4354 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1322,Z5148,Z1322,Z1322⟩,⟨Z2071,Z6821,Z2071,Z2071⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7740 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4628 u103 103),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1453 84),(R (R Z5517 u56 56) u120 120),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2304 45),(R Z7015 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3469⟩,⟨⟨Z956,(R (R Z4845 u56 56) u120 120),Z956,Z956⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5658,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7429 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33386 ok33386)
