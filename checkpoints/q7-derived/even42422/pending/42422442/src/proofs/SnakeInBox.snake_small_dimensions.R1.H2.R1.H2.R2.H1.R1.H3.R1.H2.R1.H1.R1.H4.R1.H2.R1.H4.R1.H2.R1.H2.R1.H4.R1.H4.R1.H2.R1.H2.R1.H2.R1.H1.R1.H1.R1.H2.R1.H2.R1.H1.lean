import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040507) (lf 118760544075846) (lf 57349)) (node (lf 101715094462613) (lf 7379400274593406222360) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 117659287601196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 16846225512) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40134926082057) (lf 3490073) (lf 8560118003799113007142) (lf 40134926082057)) (node (lf 1368103) (lf 8855446045267516456984) (lf 1368103) (lf 1368103)) (node (lf 12684992669) (lf 116560447045686) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1130538759554515012) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961448981879765196806) (lf 3211601) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11068532865973856059404) (lf 116558702215196) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430036103) (lf 1966192) (lf 14430036103) (lf 14430036103)) (node (lf 7986798631) (lf 7305739390291907379208) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 6715299469142098378768) (lf 99516071190661) (lf 99516071190661)) (node (lf 7717953587) (lf 139648580960286) (lf 7717953587) (lf 7717953587)) (node (lf 5839167571) (lf 1130522263255973902) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 7969732111551181389844) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1409359877) (lf 141304358904033) (lf 17181638744) (lf 1409359877)) (node (lf 253979) (lf 7822176175558769311768) (lf 253979) (lf 253979)) (node (lf 11511056563710483300376) (lf 105564793733166) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622493385) (lf 1130511269615927332) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110512261111941) (lf 3260709) (lf 1153056760107286632) (lf 110512261111941)) (node (lf 1384489) (lf 7895918118056491204636) (lf 1384489) (lf 1384489)) (node (lf 17114341567) (lf 7896161332227578953792) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474265) (lf 17181925456) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 6420178585566483398790) (lf 3473761) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 25841409253391) (lf 92369580261406) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 747682759421771784) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040680) (lf 118756651761676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 30238650343447) (lf 86871082516496) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325524299813) (lf 7896071247040891846696) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 1044920335634071572) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17248952559) (lf 7231862349700968775702) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 9076545771971115532324) (lf 11074183301)) (node (lf 990895282651873420) (lf 8855247886883911794712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516157) (lf 7379562419573154644020) (lf 516157) (lf 516157)) (node (lf 778267) (lf 1130522264866586662) (lf 778267) (lf 778267))) (node (node (lf 11476787339) (lf 3359031) (lf 11476787339) (lf 11476787339)) (node (lf 12416524455) (lf 95667980976156) (lf 12416524455) (lf 12416524455)) (node (lf 17248559295) (lf 116561655005256) (lf 17248559295) (lf 17248559295)) (node (lf 1990891) (lf 1108016360619688046) (lf 1990891) (lf 1990891))) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (node (lf 131403384971407) (lf 7084360459103108497438) (lf 131403384971407) (lf 131403384971407)) (node (lf 128106595131529) (lf 1098963530357309448) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1044912086343876620) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615985504407) (lf 7822230214356251344912) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759972) (lf 139649252048936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1130511268676403222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 107763145932836) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3293453) (lf 9002893903664964468772) (lf 10134560903)) (node (lf 55528894341157) (lf 105563317338136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1400987) (lf 9371900851529957670964) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1071957876786708536) (lf 15101305045) (lf 15101305045))) (node (node (lf 9731940485) (lf 3506497) (lf 9731940485) (lf 9731940485)) (node (lf 8560118005452542083208) (lf 7379562406379015110684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 125907571875973) (lf 117661971955796) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 9127460872) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004465157) (lf 3342711) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953428113) (lf 8855337962174994251806) (lf 12953428113) (lf 12953428113)) (node (lf 16040845511) (lf 972862741059141644) (lf 16040845511) (lf 16040845511)) (node (lf 1080994218402152620) (lf 9002749776382260445198) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1253401) (lf 109960827043856) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 7822239236948668891180) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 16845668388) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086116386258998) (lf 108863999754296) (lf 13798732086116386258998) (lf 13798732086116386258998))))) (node (node (node (node (lf 155655) (lf 2056435) (lf 17181491270) (lf 155655)) (node (lf 119309428007063) (lf 85772107743256) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737953558581) (lf 131952938975276) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 16846323828) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760605869319544422404) (lf 3473693) (lf 891813886658396216) (lf 79791760605869319544422404)) (node (lf 10847144907794660253702) (lf 9372026936926361485336) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4362592303) (lf 123157516910646) (lf 4362592303) (lf 4362592303)) (node (lf 2089183) (lf 1044943975603830854) (lf 2089183) (lf 2089183))) (node (node (lf 87420906365063) (lf 3539285) (lf 87420906365063) (lf 87420906365063)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 138004682096667) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 1153030365385375752) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670533) (lf 83572547584016) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 698140415546802196) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 90170020102166) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483134469) (lf 141304291786976) (lf 17181802604) (lf 2483134469)) (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (node (lf 106115288719529) (lf 8855392014166615818286) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905638600) (lf 1130522264732368932) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110512261243017) (lf 3211559) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833174537) (lf 6641584557038233780252) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819226783) (lf 116561118134336) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668568) (lf 1071975468972752984) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 44531361898505) (lf 3162467) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328850567594852390) (lf 6641602572536254922782) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57730333810761) (lf 882790748243132424) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960214593576) (lf 17181016076) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 30238650327059) (lf 92368640737296) (lf 30238650327059) (lf 30238650327059)) (node (lf 101716973740181) (lf 7822320299542938452008) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319253) (lf 1130534358286712852) (lf 134704470319253) (lf 134704470319253)) (node (lf 1153054011731837160) (lf 8781388851895389683734) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7969822192339821985828) (lf 1105927)) (node (lf 10551960965571011592206) (lf 7084369463003828371480) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 105565196386356) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 1071947981182058534) (lf 2056413) (lf 2056413))) (node (node (lf 24740957921293) (lf 3211577) (lf 24740957921293) (lf 24740957921293)) (node (lf 128105521160359) (lf 7379508363183486566428) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 8855401035659521736776) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 76974940848136) (lf 7852597349) (lf 7852597349))) (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (node (lf 12953444525) (lf 98966650126366) (lf 12953444525) (lf 12953444525)) (node (lf 1044945627757707400) (lf 140754333794312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722662957) (lf 91268994875406) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118209782161559) (lf 9371756716550672252944) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 7822203208151649861676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 1130522263792844822) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706483601589) (lf 127554355527716) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11208351879) (lf 3408145) (lf 8560181053094384680996) (lf 11208351879)) (node (lf 99517413531813) (lf 8855337958876459368472) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548349) (lf 9371909858729212428340) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 891820488761327684) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049477) (lf 3195205) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234443) (lf 105563585773596) (lf 11611234443) (lf 11611234443)) (node (lf 1026937276696404100) (lf 131955623329876) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547845) (lf 135249057988616) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980840616371656237074) (lf 3416479) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16174817449) (lf 7896161313535881281566) (lf 16174817449) (lf 16174817449)) (node (lf 14899789966) (lf 1098963530625744908) (lf 14899789966) (lf 14899789966)) (node (lf 69826438291503) (lf 90169885884436) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759301641) (lf 9371900831738748370960) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 7822284272944942678060) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 129754720993336) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 16375513168) (lf 1138821)) (node (lf 119309428007049) (lf 7895918115857467949080) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558553) (lf 139649520484396) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 16846340214) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110510650499207) (lf 3408159) (lf 1153056756886061112) (lf 110510650499207)) (node (lf 100616656707719) (lf 6198817663272125448220) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309023) (lf 1490998) (lf 4228309023) (lf 4228309023)) (node (lf 53332690018385) (lf 1130537660177088582) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11745239183) (lf 3539287) (lf 11745239183) (lf 11745239183)) (node (lf 15906218149) (lf 9372026939125384740892) (lf 15906218149) (lf 15906218149)) (node (lf 48933703852103) (lf 698139315229851656) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1153049057083326472) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 7822122127965194256400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1089971177462849682) (lf 9371729708147047514152) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 118757322850326) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630814725) (lf 1157564758318907584) (lf 17181868148) (lf 4630814725)) (node (lf 10478164980977407000588) (lf 94568200896536) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 117659421818926) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905540248) (lf 1130534359360454692) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793297612932) (lf 3326247) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57728185999397) (lf 9371702679952213475356) (lf 57728185999397) (lf 57728185999397)) (node (lf 1581121) (lf 117660629778496) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 1130538760896692312) (lf 942181) (lf 942181))) (node (node (lf 1225023080250851336) (lf 3178857) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11745452199) (lf 94568603549726) (lf 11745452199) (lf 11745452199)) (node (lf 119310502125765) (lf 85221278613512) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461608) (lf 7305649320498383061004) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84022336846697872777953286) (lf 8855211853688846254096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 8855392010868080934952) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307415701) (lf 1130538756333289492) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896947) (lf 7305658333195195957270) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 4764803079) (lf 3178761) (lf 9002839860469435924516) (lf 4764803079)) (node (lf 855771350710796430) (lf 8855256894083166552088) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056381) (lf 8855337974269622157364) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 140754334040102) (lf 1826971) (lf 1826971))) (node (node (lf 86321394720907) (lf 3440955) (lf 86321394720907) (lf 86321394720907)) (node (lf 15637749925) (lf 98966515908636) (lf 15637749925) (lf 15637749925)) (node (lf 1459221259681832964) (lf 131954818023496) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7315693637) (lf 6124994647185017716744) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745435793) (lf 100066161770526) (lf 11745435793) (lf 11745435793)) (node (lf 14832672909) (lf 738675560435449868) (lf 14832672909) (lf 14832672909)) (node (lf 1639371844329701420) (lf 135249460641806) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 118208171532423) (lf 100065222246416) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 7379508371979579588652) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 1130534358420930582) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416484532) (lf 135250937036836) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 13356032135) (lf 3178773) (lf 8707836070477622345764) (lf 13356032135)) (node (lf 99517413499013) (lf 8855392002071987912728) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 1474612) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 1130522266879852612) (lf 8523620447) (lf 8523620447))) (node (node (lf 6346382602072256233604) (lf 3342661) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15771984011) (lf 7896107269240841109532) (lf 15771984011) (lf 15771984011)) (node (lf 1468229558448218118) (lf 139652204838996) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1892455) (lf 7969732104954111623176) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3441023) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475363537064) (lf 9371900839435329765406) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 62128917192777) (lf 698139315632504846) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 118757188632596) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945329673) (lf 131951059927056) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 9371810775139363586092) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 16845930564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 17181376568) (lf 140204310192311) (lf 140204310192311))))) (node (node (node (node (lf 1204363) (lf 9445881521099734106334) (lf 129756868477016) (lf 1204363)) (node (lf 7969822186296669536392) (lf 6346436649659320827928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 100067235512366) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311441764505) (lf 1130494776941264932) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 84122371432581) (lf 3522847) (lf 140751984590928) (lf 84122371432581)) (node (lf 1035927981531660455) (lf 6715326497336932417564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8523341855) (lf 7896107289032050409536) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348688) (lf 138004279394384) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915460010125) (lf 6346436652957855711262) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964745) (lf 10402988040) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309060) (lf 6715326490739862650896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 64324987412517) (lf 7896026211044618059816) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 1130512368053829652) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 135249997512726) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 7305658340891777351716) (lf 13221568645)) (node (lf 121506572181645) (lf 6715425574329711493144) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495992472) (lf 7896026217641687826484) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007709) (lf 1130504672680280102) (lf 1007709) (lf 1007709))) (node (node (lf 1006739467) (lf 3359023) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 94568469331996) (lf 11342766245) (lf 11342766245)) (node (lf 175926223028284) (lf 139650862661696) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 1130534364192292972) (lf 1925349) (lf 1925349))) (node (node (lf 9731956873) (lf 3309929) (lf 9731956873) (lf 9731956873)) (node (lf 11745419407) (lf 7822203200455068467230) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125705) (lf 1044920334828765192) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992018976014504) (lf 8781388846397831544844) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 87421443301523) (lf 6715398548333900709904) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996881045) (lf 123156577386536) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 1130493676490096662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 140747555340310) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617434119) (lf 3326217) (lf 7969876235535350530084) (lf 2617434119)) (node (lf 8191210140077751713934) (lf 7822284261949826400280) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056383) (lf 7896161325630509187124) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1130522266074546232) (lf 1810525) (lf 1810525))) (node (node (lf 10537246859) (lf 3375425) (lf 10537246859) (lf 10537246859)) (node (lf 12416524425) (lf 7896026204447548293148) (lf 12416524425) (lf 12416524425)) (node (lf 15369576645) (lf 139651399532616) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 91268592222216) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509587) (lf 3342709) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174669969) (lf 105563719991326) (lf 16174669969) (lf 16174669969)) (node (lf 14765555852) (lf 882790748511567884) (lf 14765555852) (lf 14765555852)) (node (lf 16175177957) (lf 7231862345302922264590) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551489900690) (lf 7822320286348798918672) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633258007) (lf 98967589650476) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 1130538756467507222) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 118758396592166) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40133315338247) (lf 3277079) (lf 1153049058962374692) (lf 40133315338247)) (node (lf 1026919682631073957) (lf 8855401009271242670104) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 8523603999) (lf 1071964473856475204) (lf 8523603999) (lf 8523603999))) (node (node (lf 25840603750411) (lf 3260743) (lf 25840603750411) (lf 25840603750411)) (node (lf 59927477723173) (lf 9371846795140289593372) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512007) (lf 1753174) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7305658325498614562824) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 5756068777307456864272) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080969475229286544) (lf 131951999451166) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 1513271053890756680) (lf 1130512367651176462) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 17114718443) (lf 6125057704176870785044) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560988180) (lf 139647641436176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 9371846803936382615596) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 2056272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 127556503011396) (lf 1112522164304265398) (lf 1112522164304265398)))))) (node (node (node (node (node (lf 90117) (lf 1007731) (lf 127556637229126) (lf 90117)) (node (lf 119307280507029) (lf 7895909108658213191704) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 117659287601196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 15838961772) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79790579942186610048679940) (lf 3375389) (lf 1153022670817132582) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 123155503644696) (lf 30239724216359) (lf 30239724216359)) (node (lf 864795044384964764) (lf 8855401025763917086774) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1827031) (lf 138001997496390) (lf 1827031) (lf 1827031))) (node (node (lf 87420906365067) (lf 3244369) (lf 87420906365067) (lf 87420906365067)) (node (lf 11611234469) (lf 9371900838335818137628) (lf 11611234469) (lf 11611234469)) (node (lf 15503777927) (lf 139654083887216) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 828737103596027912) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 117108257235077) (lf 117108257235077)) (node (lf 11289920813158069854226) (lf 139648580960286) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14430150867) (lf 1044920335231418382) (lf 14430150867) (lf 14430150867)) (node (lf 16040911023) (lf 8560027921910960783380) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483101701) (lf 141304358904001) (lf 135255500439656) (lf 2483101701)) (node (lf 221203) (lf 7895963151853741735960) (lf 221203) (lf 221203)) (node (lf 106115288719541) (lf 7896107279136445759534) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 891802896575283236) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 92919001391241) (lf 3309861) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174565) (lf 86871887822876) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 8265096213702441074752) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095064) (lf 1044953871208480856) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 61027123585063) (lf 92369580261406) (lf 61027123585063) (lf 61027123585063)) (node (lf 57730333745221) (lf 1130494775062216712) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807456308923179341512744) (lf 127552744914956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 47830836387863) (lf 9371657637358869921808) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987297813) (lf 8265006128515753967656) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 1130531059751780372) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177961) (lf 7305649325995941199894) (lf 16175177961) (lf 16175177961)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 1153012775078117412) (lf 13221666949)) (node (lf 8117414155484147122316) (lf 98966247473176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499755) (lf 7822284277342989189172) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 1044926383417786406) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 765696608578928779) (lf 3408183) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11342766217) (lf 9371729701549977747484) (lf 11342766217) (lf 11342766217)) (node (lf 141300197728441) (lf 116561655005256) (lf 141300197728441) (lf 141300197728441)) (node (lf 133056612319460) (lf 1130538762373087342) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 3422724115) (lf 3162479) (lf 3422724115) (lf 3422724115)) (node (lf 131403384938639) (lf 7379508364282998194206) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906121) (lf 1130537656016338952) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 82472901722126) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171548823) (lf 8855247882485865283600) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759956) (lf 139649252048936) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 1130512368188047382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 64328208916533) (lf 108862657576996) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 11208302727) (lf 3162383) (lf 9076680879959936892964) (lf 11208302727)) (node (lf 10773132750418941878276) (lf 105563317338136) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 2056363) (lf 8855401024664405458996) (lf 2056363) (lf 2056363)) (node (lf 1843421) (lf 1130534360702631992) (lf 1843421) (lf 1843421))) (node (node (lf 95118293082253) (lf 3522881) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154485291) (lf 7822284264148849655836) (lf 3154485291) (lf 3154485291)) (node (lf 15369674949) (lf 9371909876321398472788) (lf 15369674949) (lf 15369674949)) (node (lf 16443613413) (lf 118756383326216) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174817453) (lf 109961766567966) (lf 16174817453) (lf 16174817453)) (node (lf 14966907023) (lf 1044920335097200652) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 9076536752677232869390) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 9371846788543219826704) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 100067101294636) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 11141341222) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 12348686392) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 155659) (lf 2056427) (lf 14496235600) (lf 155659)) (node (lf 101715094446217) (lf 9371648634557661675544) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772813353) (lf 9372026947921477763116) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287234073) (lf 16509747227) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760605869320014209030) (lf 3490077) (lf 8560181064089500958776) (lf 79791760605869320014209030)) (node (lf 10847144912192706764806) (lf 1245208) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362592287) (lf 131953610063926) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 1130531063107223622) (lf 1826975) (lf 1826975))) (node (node (lf 9731956871) (lf 3359063) (lf 9731956871) (lf 9731956871)) (node (lf 130303739125901) (lf 9371909845535072895004) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964805) (lf 698134917183275016) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 1044909887320621064) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136348821) (lf 83572547584016) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282388627) (lf 7379481348182792060968) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1130485979774369812) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 101165136543766) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630618117) (lf 141304291786944) (lf 135255903092846) (lf 4630618117)) (node (lf 1269899) (lf 92369177608216) (lf 1269899) (lf 1269899)) (node (lf 106115288719513) (lf 116559910174766) (lf 106115288719513) (lf 106115288719513)) (node (lf 8265118743802991411352) (lf 1044925283906158628) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 6198790635083801870468) (lf 3227943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999399) (lf 6715371533333206204444) (lf 57728185999399) (lf 57728185999399)) (node (lf 17114325167) (lf 9371900858127027437632) (lf 17114325167) (lf 17114325167)) (node (lf 140752589652184) (lf 1130534362850115672) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 44531361882121) (lf 3195235) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328842320922066958) (lf 7084324430306089467934) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 48933703852041) (lf 1130511267736879112) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404873) (lf 6125057699778824273932) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47830836371475) (lf 6641602564839673528336) (lf 47830836371475) (lf 47830836371475)) (node (lf 99517816152213) (lf 7896107275837910876200) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 1098963531162615828) (lf 121510599237829) (lf 121510599237829)) (node (lf 1990771) (lf 9002749780780306956310) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 10551960982613777399830) (lf 7379517368183718068248) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 9371810779537410097204) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 1130534359494672422) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888517) (lf 3277113) (lf 24740957888517) (lf 24740957888517)) (node (lf 128104447402121) (lf 7822230220953321111580) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 117661166649416) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 78074452492296) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3457393) (lf 12013707411) (lf 12013707411)) (node (lf 11745468561) (lf 98966650126366) (lf 11745468561) (lf 11745468561)) (node (lf 1044953874296258696) (lf 698136016963354636) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1639371844329750628) (lf 9530114062) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 100615985488019) (lf 7084369458605781860368) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 1044920335768289302) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 129753378816036) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13355835527) (lf 3457297) (lf 8707755005684329529380) (lf 13355835527)) (node (lf 95119098552453) (lf 109961363914776) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575925) (lf 131953475846196) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 1130512371275055172) (lf 1810589) (lf 1810589))) (node (node (lf 10537246853) (lf 3227973) (lf 10537246853) (lf 10537246853)) (node (lf 15772000427) (lf 105563585773596) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 17180983304) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840614172431630340) (lf 3359103) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174620817) (lf 8855392005370522796062) (lf 16174620817) (lf 16174620817)) (node (lf 15973531790) (lf 1130537656284774412) (lf 15973531790) (lf 15973531790)) (node (lf 13503521126143666995246) (lf 101165002326036) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 48929945346057) (lf 117657408552976) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505339063) (lf 8855301941074556616748) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 12349038648) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 130854232637496) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1204357) (lf 141304358953199) (lf 16509747280) (lf 1204357)) (node (lf 828746454143238280) (lf 86871619387416) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 8855247898978539700270) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691792317210304249880) (lf 2097307) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 92919001325703) (lf 3440927) (lf 140750642348100) (lf 92919001325703)) (node (lf 100617059360903) (lf 6346391615862070296604) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341879) (lf 139650191573046) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 1130538759688732742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96217938911371) (lf 3178841) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684992653) (lf 1277980) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874311) (lf 1130484879457419272) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 78074720927756) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 85771570872336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 1130494775867523092) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657386792662171752) (lf 127553416003606) (lf 1657386792662171752) (lf 1657386792662171752)))) (node (node (node (lf 9463472261) (lf 141303352131776) (lf 17181884534) (lf 9463472261)) (node (lf 10478164998020038606868) (lf 94568200896536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101716973658265) (lf 1425454) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627771322520) (lf 1130537657895387172) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7379454317793767399558) (lf 3457321) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112224777) (lf 6641602571436743295004) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 131954281152576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1130537662458789992) (lf 942183) (lf 942183))) (node (node (lf 1225023080250834952) (lf 3211625) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11745452175) (lf 94568603549726) (lf 11745452175) (lf 11745452175)) (node (lf 128106595147973) (lf 137997836746760) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 7969732107153134878732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546408279848181778) (lf 94567664025616) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 101716973625493) (lf 116559507521576) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 10403102742) (lf 134704738771093) (lf 134704738771093)) (node (lf 111830139851395719213236274) (lf 1153012774138593302) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1543626759) (lf 3211529) (lf 9076626836764408348708) (lf 1543626759)) (node (lf 999886538786652302) (lf 100065759117336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564851) (lf 109963242962996) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743115) (lf 3473723) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716168319113) (lf 98966515908636) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910847266820) (lf 131954818023496) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693605) (lf 7305586267904576503816) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3195253) (lf 1220629) (lf 1220629)) (node (lf 16174669993) (lf 7379562407478526738462) (lf 16174669993) (lf 16174669993)) (node (lf 15906414733) (lf 1130493675819008012) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 17181032462) (lf 16175177963) (lf 16175177963))) (node (node (lf 118209782210711) (lf 100065222246416) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 7822230229749414133804) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 1098963531296833558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 17181212708) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 8781623046772594769956) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 116558433779736) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 139650057355316) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1044942876092203076) (lf 6510338079) (lf 6510338079))) (node (node (lf 1171471) (lf 3162439) (lf 1171471) (lf 1171471)) (node (lf 1053937981860438154) (lf 8855337961075482624028) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12027736550504451858438) (lf 131955757547606) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235091) (lf 3473791) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080959579624636560) (lf 117658348077086) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 53331750363153) (lf 16845488142) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114734831) (lf 127553281785876) (lf 17114734831) (lf 17114734831))) (node (node (lf 48932092846101) (lf 9372026932528314974224) (lf 48932092846101) (lf 48932092846101)) (node (lf 100617327796375) (lf 7822320301741961707564) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 13288824902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365782) (lf 108864805060676) (lf 1144050111280365782) (lf 1144050111280365782))))) (node (node (node (node (lf 80273610948740) (lf 9445881521099733975230) (lf 130856380121176) (lf 80273610948740)) (node (lf 972878684850667656) (lf 6641584554839210524696) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35737953443865) (lf 9371765740242601426990) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509769) (lf 828752501791981604) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110510650499205) (lf 3178789) (lf 140753058463824) (lf 110510650499205)) (node (lf 1035923583082487942) (lf 7084261378811794538524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12953575607) (lf 109964048269376) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457315920) (lf 138004547862608) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10671480967) (lf 3375457) (lf 10671480967) (lf 10671480967)) (node (lf 130303739076749) (lf 7379454321087469649950) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 16845438984) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 91268860657676) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 7084261372214724771856) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 8264961092519480180776) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 137998642053140) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194349) (lf 17181098006) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7969741127546529169444) (lf 10000375941)) (node (lf 846763051944411276) (lf 7379508360984463310872) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 833265998702641304) (lf 8855256909476329340980) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761883) (lf 1130511269750145062) (lf 761883) (lf 761883))) (node (node (lf 5033287691) (lf 3457327) (lf 5033287691) (lf 5033287691)) (node (lf 101716168335525) (lf 9371720694350722990108) (lf 101716168335525) (lf 101716168335525)) (node (lf 175926223028280) (lf 139650862661696) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 1130537662727225452) (lf 1990885) (lf 1990885))) (node (node (lf 9731940489) (lf 3342697) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 95668115193886) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 9002749775282748817420) (lf 1925227) (lf 1925227))) (node (node (lf 100615582834835) (lf 7822203192758487072784) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460757) (lf 131952670539816) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 1130494776001740822) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1153049058022850582) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764917767) (lf 3178765) (lf 8560172045895129923620) (lf 4764917767)) (node (lf 1351717) (lf 7896071238244798824472) (lf 1351717) (lf 1351717)) (node (lf 1466539) (lf 8855392017465150701620) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1044936279022436408) (lf 6510321749) (lf 6510321749))) (node (node (lf 11610988683) (lf 3408193) (lf 11610988683) (lf 11610988683)) (node (lf 15637881001) (lf 100066027552796) (lf 15637881001) (lf 15637881001)) (node (lf 13490495621) (lf 139651399532616) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 101164197019656) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004497941) (lf 3162487) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953428137) (lf 9371810767442782191646) (lf 12953428137) (lf 12953428137)) (node (lf 15839297676) (lf 1130512367516958732) (lf 15839297676) (lf 15839297676)) (node (lf 132507057823917) (lf 7305649321597894688782) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026202252887867526) (lf 7896107262643771342864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 11006148635) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 127554489745446) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 22541666230281) (lf 3375385) (lf 8781713118765142343716) (lf 22541666230281)) (node (lf 1026915284316102788) (lf 117657945423896) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953559197) (lf 7896107283534492270646) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1130534361507938372) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603750407) (lf 3293511) (lf 25840603750407) (lf 25840603750407)) (node (lf 59926403915789) (lf 7896161312436369653788) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023060679) (lf 139652339056726) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 7969741112153366380552) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657349) (lf 5829855753602429288464) (lf 86321931657349) (lf 86321931657349)) (node (lf 1466419) (lf 131951999451166) (lf 1466419) (lf 1466419)) (node (lf 1513262256791027728) (lf 85221681266702) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 140203773485231) (lf 6789140490831622602772) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573028832560988168) (lf 5829873772398985314328) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 14496784472) (lf 1777753) (lf 1777753)) (node (lf 1144050110474928310) (lf 135253084520516) (lf 1144050110474928310) (lf 1144050110474928310)))))) (node (node (node (node (node (lf 155653) (lf 1007723) (lf 134153707094086) (lf 155653)) (node (lf 101715094462601) (lf 8855139800492854706200) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 9371909854331165917228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 16846258284) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760533807327459983364) (lf 3391773) (lf 8560262118987189125158) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 131951596797976) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 972886381565771846) (lf 17114587351) (lf 17114587351))) (node (node (lf 96216999387275) (lf 3391829) (lf 96216999387275) (lf 96216999387275)) (node (lf 11611234445) (lf 8855401011470265925660) (lf 11611234445) (lf 11611234445)) (node (lf 1035945575462789254) (lf 139654083887216) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040927463) (lf 8560117987306438590472) (lf 16040927463) (lf 16040927463))) (node (node (lf 117110136316053) (lf 7822104113566684741648) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282405043) (lf 7379472340983537303592) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1098963530759962638) (lf 16309199059) (lf 16309199059)) (node (lf 17114718383) (lf 9076536755975767752724) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 4630585349) (lf 141304358772929) (lf 17181769832) (lf 4630585349)) (node (lf 1286299) (lf 8264898033328603856920) (lf 1286299) (lf 1286299)) (node (lf 101717107974313) (lf 8855337970971087274030) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311307448473) (lf 1130512369127571492) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110511187435657) (lf 3326245) (lf 110511187435657) (lf 110511187435657)) (node (lf 22542605918217) (lf 86871887822876) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 8855392024062220468288) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 1130531064315183192) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 9371702681051725103134) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166948361) (lf 828747552714588168) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282128667113555558440) (lf 129751768203276) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 47830433718279) (lf 7379454313390888255504) (lf 47830433718279) (lf 47830433718279)) (node (lf 93089501971846011145191444) (lf 8855301938875533361192) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 1130533258775068692) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248952557) (lf 7969732112650693017622) (lf 17248952557) (lf 17248952557)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 1302559) (lf 98966247473176) (lf 1302559) (lf 1302559)) (node (lf 516139) (lf 7896071253637961613364) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 1130531060959739942) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3424567) (lf 1155085) (lf 1155085)) (node (lf 15637749927) (lf 6715425576528734748700) (lf 15637749927) (lf 15637749927)) (node (lf 17248559293) (lf 9371900862525073948744) (lf 17248559293) (lf 17248559293)) (node (lf 1876069) (lf 1130538762775740532) (lf 1876069) (lf 1876069))) (node (node (lf 3422740499) (lf 3244399) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959233624260750) (lf 7822230222052832739358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044953874296258756) (lf 1107970729612066824) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1126030764565946538) (lf 6051207674188580175886) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 100615582834823) (lf 98965710602256) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002839869819446395028) (lf 7084333445201925619756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 137998776270870) (lf 1761367) (lf 1761367)) (node (lf 1675403390463279156) (lf 11006509092) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 13355786375) (lf 3211535) (lf 1153029267752779812) (lf 13355786375)) (node (lf 10773348923201055662084) (lf 9371810764144247308312) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 2056347) (lf 117659824472116) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1130537659237564472) (lf 15101304989) (lf 15101304989))) (node (node (lf 10537279629) (lf 3547567) (lf 10537279629) (lf 10537279629)) (node (lf 7181033515) (lf 7896071240443822080028) (lf 7181033515) (lf 7181033515)) (node (lf 14295801989) (lf 123159530176596) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 127552476479496) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174653585) (lf 109961766567966) (lf 16174653585) (lf 16174653585)) (node (lf 16040648847) (lf 1130531059214909452) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 82473304375316) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759301653) (lf 116557896908816) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 100067101294636) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441649815) (lf 16845684774) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086115580952630) (lf 118759604551736) (lf 13798732086115580952630) (lf 13798732086115580952630))))) (node (node (node (node (lf 1161938600137375748) (lf 2089087) (lf 15570108496) (lf 1161938600137375748)) (node (lf 119307280490633) (lf 6641539518842936737816) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813337) (lf 1409068) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565960) (lf 16510050422) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 79791760605869320014209028) (lf 3522845) (lf 1044936275599687736) (lf 79791760605869320014209028)) (node (lf 10847144912193109417990) (lf 139648178307096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 1130533262130511942) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938927759) (lf 3424599) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992677) (lf 131951865233436) (lf 12684992677) (lf 12684992677)) (node (lf 57729259987013) (lf 698136016694919176) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 140746615816200) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136283269) (lf 9371630615761105649680) (lf 117110136283269) (lf 117110136283269)) (node (lf 16308953267) (lf 8855220874082240544808) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 10403086356) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 108861718052886) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483200005) (lf 141304291655872) (lf 17181818990) (lf 2483200005)) (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 101717107875993) (lf 9371900848231422787630) (lf 101717107875993) (lf 101717107875993)) (node (lf 1008925627905638552) (lf 1130533259848810532) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7379382255801213173892) (lf 3260711) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 8855193845887406506012) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325151) (lf 8265105220901695832128) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1098997066737025112) (lf 843877) (lf 843877))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594852366) (lf 7379472335485979164702) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 891797947497889800) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 6789140486433576091660) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 47830836371463) (lf 6715389541134645952528) (lf 47830836371463) (lf 47830836371463)) (node (lf 134702322573461) (lf 8855337967672552390696) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510599237781) (lf 1130537656821645332) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 9076536757075279380502) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543577607) (lf 3514795) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 10551960982613777399822) (lf 7896026202248525037592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 7822320306140008218676) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 1130537658029604902) (lf 1827027) (lf 1827027))) (node (node (lf 9887580933094851559428) (lf 3359035) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416524453) (lf 7896017197248293535772) (lf 12416524453) (lf 12416524453)) (node (lf 1459221260487163973) (lf 9371909869724328706120) (lf 1459221260487163973) (lf 1459221260487163973)) (node (lf 7047258149) (lf 81372987424776) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161191059) (lf 3482023) (lf 14161191059) (lf 14161191059)) (node (lf 16174669997) (lf 9371756724247253647390) (lf 16174669997) (lf 16174669997)) (node (lf 1044953874296242312) (lf 698139315498287116) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13429734148749317144620) (lf 118756785979406) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118208171532435) (lf 7379517363785671557136) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1130531059885998102) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615636) (lf 130852890460196) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 9002902910864219226148) (lf 11208417415)) (node (lf 99517145063557) (lf 109961363914776) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575917) (lf 131953475846196) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 138001863278660) (lf 1826911) (lf 1826911))) (node (node (lf 11610988677) (lf 3260741) (lf 11610988677) (lf 11610988677)) (node (lf 11745452171) (lf 9371810766343270563868) (lf 11745452171) (lf 11745452171)) (node (lf 1468229559387750471) (lf 1736788) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15369543845) (lf 6125057697579801018376) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840616371656237060) (lf 3383707) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16174817425) (lf 116558836432926) (lf 16174817425) (lf 16174817425)) (node (lf 15973728398) (lf 1107970729880502284) (lf 15973728398) (lf 15973728398)) (node (lf 140203907735787) (lf 108861583835156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 48932092846103) (lf 123154966773776) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107859607) (lf 105564659515436) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 16845832248) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323415) (lf 134152767569976) (lf 140204310323415) (lf 140204310323415))))) (node (node (node (node (lf 1138823) (lf 141304358887615) (lf 2097232) (lf 1138823)) (node (lf 972861642219094152) (lf 86871619387416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35737953542185) (lf 98967723868206) (lf 35737953542185) (lf 35737953542185)) (node (lf 123709622509781) (lf 2097403) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110511187370119) (lf 3473695) (lf 140750776565830) (lf 110511187370119)) (node (lf 127005875364007) (lf 6420178592157042720796) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228243487) (lf 139650191573046) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 138003205521488) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 10671480971) (lf 3277145) (lf 10671480971) (lf 10671480971)) (node (lf 15906349229) (lf 139648446742556) (lf 15906349229) (lf 15906349229)) (node (lf 44535120453641) (lf 698140414741495816) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 6051198665889813790732) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 85771570872336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 98967321215016) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 1130504671472320532) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657386792662171728) (lf 129752439291926) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 6789149506826970382372) (lf 10000343173)) (node (lf 10478164998020038606860) (lf 9371720692151699734552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 7084382990303170461848) (lf 139649654702126) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778333) (lf 1130538757407031332) (lf 778333) (lf 778333))) (node (node (lf 7379454317793767399556) (lf 3391789) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57728185999369) (lf 8855211860285916020764) (lf 57728185999369) (lf 57728185999369)) (node (lf 1441187619047702584) (lf 131954281152576) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1594336947366314084) (lf 1108013062084804712) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 79724190736521) (lf 3228009) (lf 79724190736521) (lf 79724190736521)) (node (lf 16040452267) (lf 9371720695450234617886) (lf 16040452267) (lf 16040452267)) (node (lf 110514274869385) (lf 972862740790706184) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 8560027917512914272268) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84023517546404981246148614) (lf 94567664025616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 116559507521576) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 16845553686) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 1153029266813255702) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617368583) (lf 3260681) (lf 1153022670682914852) (lf 2617368583)) (node (lf 999903581552459926) (lf 100065759117336) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564843) (lf 109963242962996) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667))) (node (node (lf 9731940491) (lf 3506491) (lf 9731940491) (lf 9731940491)) (node (lf 128105521160357) (lf 7084369465202851627036) (lf 128105521160357) (lf 128105521160357)) (node (lf 1459221260487139332) (lf 9372026963314640552008) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7852564549) (lf 1153003977105915912) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944596496403) (lf 3277173) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953444497) (lf 7896071241543333707806) (lf 12953444497) (lf 12953444497)) (node (lf 15906611341) (lf 1130494775330652172) (lf 15906611341) (lf 15906611341)) (node (lf 132507057873069) (lf 6125057700878335901710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6715326495144419672198) (lf 105562780467216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508503) (lf 7896017206044386557996) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130537656955863062) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1103514964915290292) (lf 101166210285606) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122313) (lf 3162391) (lf 9076770951952484466724) (lf 1122313)) (node (lf 125906229436549) (lf 116558433779736) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094009373) (lf 139650057355316) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130531062973005892) (lf 8523604055) (lf 8523604055))) (node (node (lf 25839664226315) (lf 3211591) (lf 25839664226315) (lf 25839664226315)) (node (lf 1417261) (lf 109961632350236) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 131955757547606) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 1153011673687425032) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (node (lf 1080969475363537040) (lf 117658348077086) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 62127843385361) (lf 738675560569667598) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735727) (lf 135249863294996) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48932092846089) (lf 1179664) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968418983) (lf 7896107278036934131756) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280365750) (lf 13153992772) (lf 1144050111280365750) (lf 1144050111280365750))))) (node (node (node (node (lf 1089541) (lf 9445881521099197104318) (lf 134154915053656) (lf 1089541)) (node (lf 972878684850651272) (lf 6715371531134182948888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 94298575369917379513745432) (lf 7379562416274619760686) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 123709622509721) (lf 1130504672546062372) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 92919001325701) (lf 3195173) (lf 140753326932048) (lf 92919001325701)) (node (lf 1035927981128999046) (lf 7379409283991684235292) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12953575599) (lf 109964048269376) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401323098192) (lf 138004682096720) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11745222791) (lf 3408225) (lf 11745222791) (lf 11745222791)) (node (lf 8707709974640019669132) (lf 7895963155152276619294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933703852101) (lf 738675560167014408) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129453998121) (lf 101164465455116) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 30238247673875) (lf 7895918111459421437968) (lf 30238247673875) (lf 30238247673875)) (node (lf 64325255864357) (lf 100066832859176) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 972862741596012564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363561) (lf 6125057705276382412822) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11074117765) (lf 3227907) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 990878240020267148) (lf 7822230218754297856024) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845495894168) (lf 100067638165556) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778323) (lf 1130512369261789222) (lf 778323) (lf 778323))) (node (node (lf 9597722763) (lf 3277107) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 8855220867485170778140) (lf 92919941079177) (lf 92919941079177)) (node (lf 175926223011896) (lf 7896161336625625464904) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925351) (lf 1099009161364930670) (lf 1925351) (lf 1925351))) (node (node (lf 79724123619464) (lf 3195245) (lf 79724123619464) (lf 79724123619464)) (node (lf 16040583343) (lf 95668115193886) (lf 16040583343) (lf 16040583343)) (node (lf 128107668906181) (lf 1130533257969762312) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 9076536751577721241612) (lf 7449976939) (lf 7449976939))) (node (node (lf 118207768879251) (lf 95667175669776) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322458773) (lf 131952670539816) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1130504671606538262) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16309182643) (lf 91270471270436) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 4765048839) (lf 3195149) (lf 8707745998485074772004) (lf 4765048839)) (node (lf 29140078370853) (lf 8265006119719660945432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1466523) (lf 116560312827956) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1130531062167699512) (lf 6510321693) (lf 6510321693))) (node (node (lf 86321394720901) (lf 3440961) (lf 86321394720901) (lf 86321394720901)) (node (lf 15637749897) (lf 100066027552796) (lf 15637749897) (lf 15637749897)) (node (lf 125908377215173) (lf 8855401042256591503444) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 107761266884616) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611218065) (lf 7822320294045380313118) (lf 11611218065) (lf 11611218065)) (node (lf 15839494284) (lf 85221547048972) (lf 15839494284) (lf 15839494284)) (node (lf 16175177901) (lf 7969732108252646506510) (lf 16175177901) (lf 16175177901))) (node (node (lf 7896026205551489900678) (lf 8265042144118633463824) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93694038668630720082395158) (lf 9371756731943835041836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 11007123492) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260727) (lf 135251071254566) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 40133852274697) (lf 3408153) (lf 9076861023945032040484) (lf 40133852274697)) (node (lf 1026919682362613892) (lf 117657945423896) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12685058221) (lf 109963377180726) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 1098986071620747332) (lf 1843423) (lf 1843423))) (node (node (lf 9961376916589078724614) (lf 3342663) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11068316684945203691532) (lf 8855392004271011168284) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 118210990497927) (lf 139652339056726) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 8560036922513145774088) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 6198790635077291409424) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691421747) (lf 9372026940224896368670) (lf 3691421747) (lf 3691421747)) (node (lf 1513271052884049936) (lf 137998239399950) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16040943791) (lf 7231862348601457147924) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330573028832560971784) (lf 6198808653873847435288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925158) (lf 116559775957036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 17181474884) (lf 9372058511608756486326) (lf 9372058511608756486326)))))) (node (node (node (node (node (lf 90119) (lf 2089211) (lf 135253218738246) (lf 90119)) (node (lf 119307280507017) (lf 85772107743256) (lf 119307280507017) (lf 119307280507017)) (node (lf 1515577) (lf 131952938975276) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 16846274670) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 79791760605864921497911300) (lf 3440925) (lf 1153049059096592422) (lf 79791760605864921497911300)) (node (lf 10846928735012546469894) (lf 131951596797976) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4362592311) (lf 117659958689846) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 1130522267014070342) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731956875) (lf 3424597) (lf 9731956875) (lf 9731956875)) (node (lf 15906218155) (lf 117658213859356) (lf 15906218155) (lf 15906218155)) (node (lf 1646665) (lf 2080894) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 1153022668803866632) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626117) (lf 7895891089861657165840) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 94569274638376) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1130538755930636302) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762366017710) (lf 140747421122580) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1409392645) (lf 141303419248833) (lf 135255768875116) (lf 1409392645)) (node (lf 1302683) (lf 8855193843688383250456) (lf 1302683) (lf 1302683)) (node (lf 101717107974297) (lf 109962840309806) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622395033) (lf 972867689868099620) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110512261177481) (lf 3162407) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241189) (lf 9371657643955939688476) (lf 57727112241189) (lf 57727112241189)) (node (lf 17114325175) (lf 116561118134336) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 1130533263338471512) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 44531361898509) (lf 3539297) (lf 44531361898509) (lf 44531361898509)) (node (lf 11142112669538808283150) (lf 6420241643651337650206) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57729259970569) (lf 1130504670667014152) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960348811304) (lf 135249326424076) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 47832447000599) (lf 8855193839290336739344) (lf 47832447000599) (lf 47832447000599)) (node (lf 101716973740197) (lf 105564391079976) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1071941933398343700) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248952553) (lf 8560027923010472411158) (lf 17248952553) (lf 17248952553)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 7305739405685070168100) (lf 7231862348606289805445)) (node (lf 10551816850382935736334) (lf 9371756720948718764056) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 105565196386356) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1130533259983028262) (lf 1810643) (lf 1810643))) (node (node (lf 24740957888523) (lf 3178809) (lf 24740957888523) (lf 24740957888523)) (node (lf 101716168335497) (lf 7084360458003596869660) (lf 101716168335497) (lf 101716168335497)) (node (lf 17248559289) (lf 8265105225299742343240) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 140754334695542) (lf 7315726437) (lf 7315726437))) (node (node (lf 82814444134824463330082835) (lf 3285391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745468585) (lf 7896017198347805163550) (lf 11745468585) (lf 11745468585)) (node (lf 972888033719779464) (lf 1130538755527983112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 98965710602256) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857884217955877012) (lf 7379481350381815316524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 972862741730230294) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724904574675183108148) (lf 118758262374436) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 10134610055) (lf 3244303) (lf 7969885242734605287460) (lf 10134610055)) (node (lf 10773348927599102173188) (lf 7822320290746845429784) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 9224227824150015983770) (lf 117659824472116) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810645) (lf 1130538758749208632) (lf 1810645) (lf 1810645))) (node (node (lf 11611021453) (lf 3178821) (lf 11611021453) (lf 11611021453)) (node (lf 11745468587) (lf 8855301932278463594524) (lf 11745468587) (lf 11745468587)) (node (lf 15369543813) (lf 131955623329876) (lf 15369543813) (lf 15369543813)) (node (lf 15906676901) (lf 130851011411976) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953395345) (lf 9371846796239801221150) (lf 12953395345) (lf 12953395345)) (node (lf 15973728454) (lf 1130533258238197772) (lf 15973728454) (lf 15973728454)) (node (lf 69826438324271) (lf 6051207677487115059220) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945346069) (lf 116557896908816) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 9371765739143089799212) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 12348489755) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 127555697705016) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1106053) (lf 14093884496544902398014) (lf 15972810832) (lf 1106053)) (node (lf 119309428007061) (lf 7379409281792660979736) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558569) (lf 139649520484396) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691760790363645214744) (lf 16509788278) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 84122371432583) (lf 3359007) (lf 1153049060304551992) (lf 84122371432583)) (node (lf 100617059377319) (lf 139648178307096) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 9372026953419035902006) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297))) (node (node (lf 10671497359) (lf 3490135) (lf 10671497359) (lf 10671497359)) (node (lf 11611185293) (lf 131951865233436) (lf 11611185293) (lf 11611185293)) (node (lf 40136939708425) (lf 1130481580922486792) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8560262102494514708488) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 6641530507245635469328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308920467) (lf 95668786282536) (lf 16308920467) (lf 16308920467)) (node (lf 1089988771796639890) (lf 16845537300) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856913489) (lf 10066984982) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630683653) (lf 1157564758318907584) (lf 135256305746036) (lf 4630683653)) (node (lf 10478020865789331144716) (lf 7822194189957278826520) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 8855401021365870575662) (lf 106115288703145) (lf 106115288703145)) (node (lf 977398781112287384) (lf 1071946881670430756) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 7379454313395251101828) (lf 3309863) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 92369446043676) (lf 31338833158153) (lf 31338833158153)) (node (lf 9371810785588483047582) (lf 117660629778496) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 1130537661385048152) (lf 876645) (lf 876645))) (node (node (lf 1225023080250851340) (lf 3342691) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11142328850567594819598) (lf 7822194193255813709854) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 57730333745161) (lf 1130512367248523272) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992019110461640) (lf 7231862344203410636812) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47832447049751) (lf 7822194185559232315408) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447589) (lf 109962437656616) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771141) (lf 1107970730417373204) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 1153011674626949142) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 8781478931584518651940) (lf 2617319431)) (node (lf 105014031999119) (lf 8264961083723387158552) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 7896107282434980642868) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1130538757541249062) (lf 2056415) (lf 2056415))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11342749833) (lf 8855247889082935050268) (lf 11342749833) (lf 11342749833)) (node (lf 1459212463588810756) (lf 123158724870216) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 7852630117) (lf 82472499068936) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161207443) (lf 3539315) (lf 14161207443) (lf 14161207443)) (node (lf 12953444521) (lf 100066161770526) (lf 12953444521) (lf 12953444521)) (node (lf 15906611397) (lf 1130484879725854732) (lf 15906611397) (lf 15906611397)) (node (lf 1639371844329750572) (lf 127552879132686) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 100615985488007) (lf 7822239221555506102288) (lf 100615985488007) (lf 100615985488007)) (node (lf 34638441930791) (lf 7084360466799689891884) (lf 34638441930791) (lf 34638441930791)) (node (lf 65426915254295) (lf 1130533258909286422) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615604) (lf 134151425392676) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 13355901063) (lf 3490067) (lf 8560262117887677497380) (lf 13355901063)) (node (lf 125906229469349) (lf 9371846792941266337816) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575901) (lf 9372026952319524274228) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 972885282054144068) (lf 6510338135) (lf 6510338135))) (node (node (lf 11611119757) (lf 3293509) (lf 11611119757) (lf 11611119757)) (node (lf 15772016811) (lf 7822320292945868685340) (lf 15772016811) (lf 15772016811)) (node (lf 1468220762355195910) (lf 139652204838996) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9003074085041038983332) (lf 6789140484234552836104) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 86321931657363) (lf 3408255) (lf 86321931657363) (lf 86321931657363)) (node (lf 864786797510852752) (lf 116558836432926) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 130856783495310) (lf 1130538755796418572) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194347) (lf 9932767252) (lf 16175194347) (lf 16175194347))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 105564659515436) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 13154607172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323383) (lf 135252279214136) (lf 140204310323383) (lf 140204310323383))))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 127557845188696) (lf 1204359)) (node (lf 972878684850667668) (lf 9371657641756916432920) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542169) (lf 7084369475098456277038) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764553) (lf 747687708499165220) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110512261111943) (lf 3490079) (lf 1153049061244076102) (lf 110512261111943)) (node (lf 819750800968704134) (lf 6641539521041959993372) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8523341871) (lf 7822320312737077985344) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 127553751547984) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11745222795) (lf 3359067) (lf 11745222795) (lf 11745222795)) (node (lf 15906218125) (lf 139648446742556) (lf 15906218125) (lf 15906218125)) (node (lf 57730333745223) (lf 1130485978969063432) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 6051207673089068548108) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 6420178585559972954128) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 29140480991253) (lf 7379517376979811090472) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 882790749048438804) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662138960) (lf 130851950936086) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 7231871364596804927524) (lf 11074084997)) (node (lf 103914386137229) (lf 95667712540696) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992488) (lf 7379517383576880857140) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761939) (lf 828753601303609382) (lf 761939) (lf 761939))) (node (node (lf 1138699) (lf 3457325) (lf 1138699) (lf 1138699)) (node (lf 10920724715757726105608) (lf 94568469331996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1441187619047702584) (lf 1572928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 1130538761970434152) (lf 1892581) (lf 1892581))) (node (node (lf 9731956877) (lf 3260777) (lf 9731956877) (lf 9731956877)) (node (lf 12819226791) (lf 7084333437505344225310) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906183) (lf 1130522262853320712) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110232232) (lf 8707601870102859120652) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 84023517546408279848181766) (lf 9371720687753653223440) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 117659019165736) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662547) (lf 1153030366324899862) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4764852231) (lf 3293449) (lf 7305793448880598712356) (lf 4764852231)) (node (lf 999903581552459918) (lf 7379562404179991855128) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564827) (lf 9371846808334429126708) (lf 1564827) (lf 1564827)) (node (lf 1126021967398977690) (lf 138001057972280) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 95118293049483) (lf 3350935) (lf 95118293049483) (lf 95118293049483)) (node (lf 128104447385737) (lf 7379517370382741323804) (lf 128104447385737) (lf 128104447385737)) (node (lf 14295834821) (lf 1638472) (lf 14295834821) (lf 14295834821)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004465171) (lf 3309941) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817455) (lf 105563719991326) (lf 16174817455) (lf 16174817455)) (node (lf 15839494340) (lf 1130504670935449612) (lf 15839494340) (lf 15839494340)) (node (lf 15906726061) (lf 6789140487533087719438) (lf 15906726061) (lf 15906726061))) (node (node (lf 7895918115861830975622) (lf 105562780467216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 8855247897879028072492) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 1107970730551590934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705476960436) (lf 11140726822) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 22541129293831) (lf 3211543) (lf 9076843009546522525732) (lf 22541129293831)) (node (lf 810742502202318980) (lf 9371900836136794882072) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953559221) (lf 7379562420672666271798) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1130533261996294212) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3227975) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403964965) (lf 109961632350236) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 9372026971011221946454) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 6789149491433807593480) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080969475363504272) (lf 9371909846634584522782) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 62128917192721) (lf 882790748645785614) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 17181081620) (lf 16175194287) (lf 16175194287))) (node (node (lf 10330573011789929414664) (lf 139647641436176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 109962706092076) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1269840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144050111280234678) (lf 118760409858116) (lf 1144050111280234678) (lf 1144050111280234678))))) (node (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 135254426697816) (lf 872488965)) (node (lf 237595) (lf 7379454317788934766616) (lf 237595) (lf 237595)) (node (lf 11511025036863824265240) (lf 7822284274044454305838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441666201) (lf 882795697320525860) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110511187370117) (lf 3227941) (lf 140753863868496) (lf 110511187370117)) (node (lf 1035927981531652230) (lf 7822131141761518780444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12953575583) (lf 9371846814931498893376) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490649) (lf 138005084799056) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11745353871) (lf 3440993) (lf 11745353871) (lf 11745353871)) (node (lf 1433647) (lf 8855193846986918133790) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 1130493675550572552) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 9395896332) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 17044108140551) (lf 86871082516496) (lf 17044108140551) (lf 17044108140551)) (node (lf 64325255864341) (lf 7379562412976084877352) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 1130522263658627092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194345) (lf 6789140491931134230550) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 13221601413) (lf 3260675) (lf 8707610890496253411364) (lf 13221601413)) (node (lf 990895282651873428) (lf 7896017195049270280216) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 864792845361676440) (lf 100067638165556) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1007711) (lf 137999850012710) (lf 1007711) (lf 1007711))) (node (node (lf 11476770955) (lf 3375413) (lf 11476770955) (lf 11476770955)) (node (lf 128104447402149) (lf 95667980976156) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575609) (lf 8855392028460266979400) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 1130537662861443182) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3244397) (lf 1204243) (lf 1204243)) (node (lf 16040452239) (lf 9371729702649489375262) (lf 16040452239) (lf 16040452239)) (node (lf 119310502109321) (lf 1130534357481406472) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960235) (lf 1153011673955860492) (lf 16040960235) (lf 16040960235))) (node (node (lf 87421443301511) (lf 7379508356586416799760) (lf 87421443301511) (lf 87421443301511)) (node (lf 6936804533563976614036) (lf 1376296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 882790749182656534) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 101166076067876) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 8781532974780047196196) (lf 9597689991)) (node (lf 29140078338053) (lf 8855301930079440338968) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056371) (lf 116560312827956) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1130533261190987832) (lf 6241820701) (lf 6241820701))) (node (node (lf 95117487743109) (lf 3473729) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160329) (lf 9371765730346996776988) (lf 128105521160329) (lf 128105521160329)) (node (lf 117111478853765) (lf 117661971955796) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 108860778528776) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801155093) (lf 3277175) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174653609) (lf 7896107270340352737310) (lf 16174653609) (lf 16174653609)) (node (lf 129757137633420) (lf 137998105182220) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906676909) (lf 8560027918612425900046) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026205551422750854) (lf 109960827043856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 7084369473998944649260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 11006861348) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 17181229094) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 40134926016521) (lf 3424537) (lf 1153051257985663012) (lf 40134926016521)) (node (lf 1026919682631049348) (lf 9371909843336049639448) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12685058205) (lf 116560447045686) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 1107993270875504708) (lf 17114603743) (lf 17114603743))) (node (node (lf 9961448974183116652550) (lf 3178833) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059428) (lf 116558702215196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15503909063) (lf 1835104) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 1153012773199069192) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525703317) (lf 6641512492847125954576) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 1294366) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 972862741193359374) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 7305649324896429572116) (lf 17114718439) (lf 17114718439))) (node (node (lf 84122774184073) (lf 7084252369413516525592) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 9371900847131911159852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 15570526312) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 13288210502) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p37136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7941e8828b036a22b41e4c94710f10f161e4844b078947ce11088010ce2126440790b5049547c634184f50bdd47be330867b0d4543e603890f8a3db19f435351eb8d121dcc40c5105895644127b8c46b08da2f6a0eec1dd1ed607c47f241dd83de07d47b841d983ba005c0ec51e9a3d247ac7e482af1fcd47ae15982b51f7d47a67728edb05623b5a8f3d0311fa60e8c7bb51e5807a09da8f1c48b0ce645228f0ca430836311a7b2cf651ee23f940f28f909ecb47847b581ed1ec947860f981e71f15477e0a4818e8faf198431086a28fa31f5c35d87d0a3bb006406c90d0916f253445b51db8dee1c928ecc2e30659475e376827ea3ab169c32b51d3817a03c212bc44f08921a0412b51d1822a006a8e7c3eb07ca119a8e6c7630acd0a7e25284a9053d472e376827f02ea036400d51c989460fea8e3c14903ad471635b91c38d721e1a860c32d100243028e0c8d7127546fe3728948a37b1be402e8725237720dc49851b980520bec13251b7829206528dac0bd024146ce3418656a357201c41647fb8f760e423fbc7f70d7e1fea86fc22721be195a0bbc177235546c638a829ea35f198c8b046ab8c8a159a12ac68b04a91aa635586450d51258e1ef8971118b258c46251ad8e1a204c3fa51ab8cd212ea883c4a9220d46a63fa87f307f217c2120c2250481469e34086a292a7259c4a951a585d2006a8bfc05122fd468e1e9828aa343214441bc83711e613c28cfc70309e1467619e88150f0d466e02e84f2a33322844aac94712a9465e1c28466a32b0f1c21f5193840e450a8c8c0430321463e38886c2a31b4314428518b829e17742c751898cfa15a28c3c05f22b146162d19178913b22748c1c96710a546068628930a2ff13c4043917d91e62594428517b8a5a144c6974dad9cca0e6c6d6490792c6241a8bcc53f22ef00e427451758d8620248b9c7b90cad45c63478832a2df1c14398516d801a226c4b28834a2d7188441944b5891212d28b4c96511e5459e3258558800f001c067516580c202b24c0c0650ad125ee4c38981035e25ea3dbc8090f6d458e365851f09a1458633e86a28f6f1edc32b515f87361b340168266a2bb1b2c2918724a2b7107c4538965118d456617380c10241455e0a48190a2ab070c3438258a2a71a34256881ca19712948655149a2921a5a8a8c66709ae15628a7c8070d0a1fc440d514d844212440d0824aa2971a648a4c4b9228f248c49288e0a28b089c12a41998bae212444941938326004c0cc42d38016001406640b5806e1bac1da82d304f902ce05a800f0165450e03080b29077214c41cc00d107620e28a0c699102244fe859891a90ff258c43f50ef8956207a807c3ed05920a7242ac91510a901de028812b00ee3ffa03cc6cd04c901de095804d1f1e04ac028804b00ee3d2c884900e80ef04ac03b8079009e012c02480011e963f5c19c87172272440c14d900d07da0ae43798fe31f8a1b3487787251fea24cc41d889d04ce0e4c1cd839d1ede40442db86e90fad44f62d9862ca2771c2c14e51398e160b1414d513787f2446a89ac38d08cd44ce333855ca2630e141fe512f80860652896d11f119144ae4b28930a25305240ed481f900e207a465c9471195449e022801aa24b160c32b51238cce195a4abd1210e49250e4b289429087210c4ab51219266447e4b3889ca23b1714307511b8f6a1fe288cc3930871229602083bd0329211e42388a4818708ac061510f866e0cc42334915928e2452427c8990d32213c493488fa21e223a88bc807053e1c4438a881ea22b1c5414e511382920752855c66521554446240823ea21f25b448d4189831205dc00d510d82e6060c00d423f8cd208fa885c6670b7544262b28ffea20f1a2c113811f04ad43d611290f4a20b201c34487851039440e38b829e8b83160c2e0485f92ba217a877c6f321dd43ce11290f2a20323b4439c94710e524fe4ae893ea1ff1ed43e650fd8cc6156287dc96711d143e638b829c921725b448550f7910a247245ac9691169243e492890e921b208c68048499092243287ac66b21e711ec12050f191de246445150ad8cd642b2877c0010d9643b626890eb8e4a30764748967126525ae24684971839252639f87608f2b25243ca48bf92d625b445f47398d6e1fd239bc7370d6e1ce24a5c70d0fe925264b5896d1291212e425894aa1d3101422d8344a1cf03ac12050e5914e259447343a9842a0ea410d50cf890e433a871c84b10d604ba870c8db110b25a444250df829e095286ec5810bad436e0768271063943661c290d4a1af11bc57b50d585ce11f423350d388fe05f425d50d1848208f423f8194a19f0df41ef50cd830a0872865c22703820952864c6e909d1431e44d90c592ca229a861c977096a238e42788e2925320dc49486b4a18320444b988bb929a22ea45cc96d117142fe0a4801aa17b089c12b50bb8442122c25c824d2173236485bc96d111d42d64ba8897924a225a859c96d12d542c625c90af92d625b446c50ad844a03bc855c481048142a6244888b88de087c25c80c911c208d4426c84d111521a610f80c9046a04bc442896910d108fe112817f047d12f636086bd044e09540e181c10ff112ee112823e888312f422084baa14f087c32e846f0465429611086730916092a34ec0a904391a6e34e86350d35428e20884870975) (ReplayFast.packedGroup 6 0x248a440c9251101211646b884490b3235c42c48419232210246ac91911f5218648c886091672534459486b929a21aa41fc969107d190e4b68642918325b44604383928e0e0a469c94712bd23464ae890290bb259c42e483592ca20d23d9c94f0f651ad649786b4919f24b435a4643922e190a223c8d5088d22f6468844690df234c223483f919e111a1c1c8bd0705051e4378146801b20fc006483d907a003241ac83500192106420800c908b211400652238dc6488a93dc22524f5499602b9264a63b19948d351ef8c2a47ba900c06f2401493602e924ca4c7146493151b98da646e28f5c80723d5467e02e919ea2ab089c8aa515f8562457a855c2252155054611481508f7f20243df4819900e206240dc80710352076403881c8477089411d423d844a08f2121c22504851d16405874484a7089c1294259844e0962128c22704a10fe603683f8a57b1a2495e52b58e264ad2807c06d201d44e60349138a29f129c8a75153900e454a881c07122054c6e37c92e8a633116c22a83fca2870b0c09c9142a62f06e400d5315858604e4057531385b24c4609d80aaa61f040c00d52e98a464ba2986c20505b2450a985c2c725854c263da87fca60f1be488a828aa60b018c161833905354c0e0a98216a6030b6409c80aaa5ff1e2c38f52fd8ed61abc39052fb827248fa96fc02f25bd4be637a911524294bde29c85e3241544ae3228568914f1bdc453912b23b549ce3408630a1b3128c86c44c3898649ca97ac393032922c646b88b0a5ab204c3fb48f385564b52453c8a711e60a2c27983cb0b8a076a979c3e108cd219e4ae886701f94bc6090836f236a0ddc06087a506394b4638692d0a5df460439152ed807214fc90652eb8dee46ea974c02f22ba307496f51f5855647d2973c2ab011a44568c0872487f30fe488a5225a44a1c8a1f7c3ef25cb1c5414c52e38d16159a970c29d05360f8488751dd8cd64772482c96912094b7e365921ca5bb0b0496152bf809e1c9495f92c8a5b7438425952d98f6e195c0a7858ea3ab16d48ea52d78d921c9296ac6f924e94b4e93283252491468637b91a0a5a3204c3f952cf824a021a8d8c06d07f246c2966c6f709e14b2e3578722a59300840f88088a58f045c00d52c58b9a13ca961c3ed21f14b0636491daa4ab1c5492a51c190b2470439152bfa382216295ec78521dd4aee3f28088a57305040f381b4a54b082c95251ff80de47fa2d2c5a50cad4ade2b18656a56b01bc2f6850490f3016443c52b185ba4ac2928c2dd24a1002e00580fea28319c48a052b38c0a29ca958c79f0e654abe0f7839f255124f64b3893ca55b1b542cd87c6a55709140eb52a985520f4c8ad808c90c72594431494592ba2512953c20d254b00d4058524b8dbe492a951c0b701fd4a8604687ad12b322c43e388d712b14a7e410929d8cfe1a9a925c5b1249523364b688cd088d495e3849256a53705040f38597005e05aa94cc1f10b32183a94bc30502794a5693e9264a5274a3c04252818b9a4a02948c6ad09e14a3e42c88d711fa13ba940c2a925014a3607b81b6a5031c0c940928b87a24932944c20d250f00d4056491391e62594489860ea48b0174922924c8b8707fc05845bf8b7e191c2e1527180ba49c2942c05d011a491692288b0a507210c3e35281a45e13ca93fc4f124fb03fc90188f6a4f719a411e525b8e0e1cc2474c8e912ce017492d525f8a82497a93cc02f0b2e050426981b511ce21d64b28874a4ef1ab493ac3d1051549ce1d8843ea4e3490c917808ca48f01441f5d24701110f961f283eb060949be36f8730a4db17143fb425584aa46d2935c141036947fe384853723fd44e619c9138a4d30f6c909924d245f48bc47d52678aa2195a92bc6df24ad499637d84f0a4c70144921516b858a1e8c39843e98a661cca1f1c3e307d2119a495c96712561ad2477d16b0f99210e42188ee92b725944ad52618e1214cc92fc6df0e6949763f28084a4b723d48cf5259a48e02128d1c04f011b1c048d1408b8116000404652578a661cba92ac3ef0539494e01284d2a253080489452518f3e1cda8c1c88511211f968c188e88fc31f9435987e0a49f00948bb524b8086492a926c7030515403e385900ea49714f427451ad90261c0c8d687f70d8217143c384f3063e492647d922f0511491e42c924591ae23f48cf52438dfe172c2795241867644e291fc21105b202ca91ec4ad24771a348a2523992721c9249dc93b116147d61e8839f22b647d291bc00f0dd216bc27452358df20f448fa9181245148ce2d88190860b0c4c1828466a46343ec47a522f923222ba41bc83711cd48b63868813235a48ae3608786a4531b1c39245e18bc217762ee8656a44f1c94912d1691261488e3b086c10f9945de36a859509a517de29a91768beb17d432685f6a44318642c185f2a43f1ed437486c2a43b165c269521b8c6613d431652198dd216bc8bc5217809a06d40028088a42b0f6c8fa493b91ae24ec39052138dfe17442795211a3b6014449c920f8112215e48c8856a41b081c03080b0a4171c4c201c0650a09100620084530805482636e8734a40f1f341c487d0a40b0f4c155828b23021c9a901c95d10cd480635f91ff8bca14128fec013001e07528fdc00f03ad47e61548289231a02228fbc6bf067201a414d51f58df2016414548798282)) (q (ReplayFast.packedGroup 6 0x15624cccfc51efe4c84394899d13ba44ac83989990dba16e47e38fc31f823f3c9a58595197920de01591630dee20da99cc2c300c64b4a958c6f700ae00ac41b91629eff4ac41058fc5267e4ce4394899d13ba15ac4ed8fbf0146023c9698f7f1f794ac639489dd25614d2646888eaa6733f14394899d13ba0194905927926664ce24e6c3d105562e5c05189cc9f5b3e9c7cf8fa11f5a3e743658055219d4ce67e292b104164c7e98f8fbea5633e247e380531f923da47e08f1911ca050401380b926892676958806524ee4ce482c851f20dd1ca67a387290dbe266699089468e5326744ee89990e524d227d5cf671f3e0e7c7d54729841a084490c856b1f123f1499f81e10e52028c04792d3137f3f247b48fbf1f9e47d47de4729878a26fc7df8f69073e3f3a393c7290d5a1c9a9a4c9992692082c9a853538d02094a9a8cfc5267e26744ee89db0146023c2b5935125a63ef29a8cfc3233e23d49a7c0551ed23c647c48141004e02e441c53499f8a4cfc4cc899d2692018c9a780a325bd4d3e4ee89db93b64d367e1934b9f8e17347c45349933226744ee90419f7a3efc7bfd0411efe49147e153478dca1572820c3d11f1126e62db90c8933326744ee8fc500ca482c93c93330ada1a2434589b904224cfc8208998a687332c0d78c7c93733f144ee899d00ca482c93c93330a0a1afc35b856d0c9a26e2874c0af1f7a10b49a14999880226644ed89cd13c606bc3ef8fac937300e4274866713720b6495285bd21d23ef49a1cf891fa20f6c63e49b9a67e00e410b81730036030c17689b92083028c82053318f4e1cda990c06524ed497e382856a933b4c840328093133a15ac382925ea643267493b80390dbe13a4333856b0e0a1cbc3cc855ca5031a3412c4947928e15aa4cecfc5133a0194989499d9f8a26749894e239c46389432b499d933a27747e2920b24f24104108932aa1d3109c3e7506d894643a2820c4011f7e3ef49488b9d1eff0aac7e4499d9f8a267427593129ec71a2c129499d814627747e282d905863dfc905899d08023d8c7a28f5507b64cfc4e84f7f83c23e8c9409069266240e410692191efe47d4836499d9f8a4cfc01c89dd0a0a482c99986b709d215b432682c305b2028c01c93210036030c17689b8933310044ce899913461f7c829929120814c8616c82c3014605cc0a8845308b60d144dcc4011f7e3ef494889b9064a3f32948c3d107a63eb2939c841115d304e94884d093bb4d0c9398061264249dc6098035006600e44ee8fc4a4e701849909277182600e40098fc52562081c0eb81db094a49cc85e5345906a239a9a1c06118264d06009928a93bb081c04c89dd267f3d1c0938f1893bb276c8959073231216ec4ee89d90bfa3f1a990cc13002601849458061267e081410393211f7d4cfe0308c1300260274945533d983a4cd299dc86711554ce6294851d20b54cde33e8630a66b1b2c39153338e1e1412998d04b0a26411a997d3131f894cb67e4851f1f81304e60980611f7e081416c80b0a6573f242948fc6a65348bc9264c1380c23f1460980b1241a07fc99092770ad644ac2889073128e3da47e384070dbe1b747e085bb078a3f3c2cb839f18994c867e38fc51f924c842b592d30a523ef41558baea6433f24294932098270b746095327877616e2991c0272493165c2675235a492467a609cc1300c23f1491a8207015a4c8c03082c302763d1c9458fc31f7a3c6402b813f0292467c05c8f6911ea4c960138838a46b304c0308fc5246a3f1c94581491ed207cc5355235a6460a840f081ff01463f1c7a38fc91f863da402b86f725d213c47e09169246a24c4393857713bd4c8e03093218a0a4ad493c870f263f3d1c83acfc91f7a3f4483a8fcca62b052494550738c9a15a2609cfc520e601841038c1301594c4e7e485131f85304e103840700c20b74161836b06a23d1c7e48fbd2516144c28f81491f863f047b4850524321c3c1e28fcf1f9a0e7c3c78325182541ce8398fc48a233f1c2888fc2a0e70a8403082dd05864a0495a90730a523f22980c7a106e14bf6068801aa5cf1a0485e50eb80561b2c8759162a5034a04833851320dd4b8633e856ca5bf15ac969c33b25831c4414d52b1a562419c2849058a56314742889056a55f1a2c25690bca55321cc006507580aa1e3c8ce50739eba41bc81d907500aa41cc046528b83ae076c25292118d1642f2839c6f900aa22bc46a907320ce144c2785073a18a24c445589450df21414387921120e54a06294851120d149e638b8504a4ef1c24282526981f220e291ac6f709e223e48b489151262184c8ed85910d8a13a2908c78f064a4bf28d6c70d235948160f3927891df1b8c47751a98e2a46a28fcc2c125c1467637c9204a2d7013c8fc50e78a364842868c22521a121a623a8868a19f1be4973496d8df64b4a4b4c04f2551259e02e928092cb0aac91a495f80d24c524aec0332625253e02f9300929b145c96049478e0a4ac2497c04f255d24b602c9276924b1b6c8b5492380ba49a248cc05d2515245e3d0919c8467087c11942478442091a126c2210499240e33590e6846b087c11a422f843e08ba118c21f046123ee20490ce84970884125424984420922407c801101d2046400881091cb148c96f489991ca2262446c8e5111921b6472886c828f24940a348d7924a) (q (ReplayFast.packedGroup 6 0x14e428381ff1f560f4c7e090751f91029e16e80a69157068c4f540f590ce1c9a053cfc901ea0b6415085110a0e029c7aa8f5700b21be447983d1115e235498385070d921b2c7b08f59243214d47ae92c51eb5029e07a85111f8a029c7de431389e21e3c91240a785b222ac52682d9208a1b2c70e8e1b0df2014c05480a701420a842838725260e4be449989310796414c87d90c522d22774144919f1e5a0c94823904f0a72276c38985610625293637c805301520a8428388f307a222bc86288d51262467c5268e270a7241d482b4a4d833607b48ae8db90802418c2e78a4c9c4f41d482c4db98e4a1c9c36486cb0f1e413483048ab80a60b6405480a70542141c29a853f1156411c8248923233e25b4922905322d2413c1e5870d1262253488d905091571be402988f307a222bc46a919f20ce07b471390eb1e6103d607a8f4690cf24c440bd169233d03d616c82a10a22141c7e280f51f4e3e747cf86f9102e22ac2838fa3233e45a4498924525220f2c02a8fa70e4e1e248d68fae902f3e9c7ce86f900aa0b646db8db90152029c05082a10a0e14e429a8fa51f5a3e84389907525d245741e58f67126643ec45589dd0ac23c5c189c31310ce205c32b48678f721fe240bc2390cce0642189c019029a052c32b823901e2199c189830503260f0440b930881eb144405482a10a0e03d44338fa905423e0481c903700ae40fe37b84f10d96489a7c0ccbd00aa0a8481f8f810515419634690bca09b417c4a29064a07f22bc86288d51262467c82b8f3b8d961c92433c0f510ce144405482a10a0e3cec7d4d069207a49147c0c3cb03b23de634585689e770b6415085071f8a3cec82390350dee467c8b489310aa63d7c8264f3b8542141c79d903900ae1bdc2789169126248a42a9903e9e7732f479d4f5f8d8e1e443914e278aa6389a79dc0550542141c2a98e2707960f4c7e1919f12da45a4498872724521e2483e907b235a41fa713c055260e0a2c36388af20d623548cf40f590ce144404b80a90a0e14e429a80f493b7412c37c8faa81eb0a847e280f51f911556331855681eb03d47de414f91ca165c47690fb122a24cc30985770e4d03d602a86f913b6416436590750796076c0ec813f0292053c3458f81005e134447388eb218a20d4468855501ea0a222aace291c4e195c2aa857d0f2241c24edc6f900aa3f0483a92e90796076c0a48f6890cf0b64288809701520a842838fc513b6494496f88671e563cec81c92b1206d3cae7988f2b1e5e467c36591691262476a79dc0b900aa32f47bd905700563ea2433c507054202a49288097014e14fc9658f3b03e6219c7988f2b1e2a05247af924490cf049c05c931320723de402b86f709e2471c47b824510cd4c4e7bd8fc2a5bf411c81a8f7b1e594b2e833903b1ef63cca928d069207a3dec79a4f3ba1d63cc4795805724e21bdc8cf896d1e7a45a479c870d126225349148f3b1e6e1cfc90f50eb824e26227bdc0550172049c8cf924511ee0f2c90181d9048a03f24edc2d90a22025c05480a71f8a14e429a89da85a70b4c875903520964c6c7bd42d3a0763e04799906f00aa009c09380b913ba239c475883510be055416950eb83e63de478a8f8321d31be487550758d964c1a820d05b206e3cbc02a86f90516049c05c933a9f53277447390c5106a0a2c09f8f5f8796076a4edc9db262a33267b48fbf03e63f1a4edd33f251604fc0a4814f1f82276c7bc8f151f06015405c802b1ebd276e7e0802f199240ec799906f00aa276a664cfc10b2e442c4c245118a22018c6648fa8906f412c796883720893ea693c92de99930b0c28849dd8056458a4a2c7b525a1219636a84d28a2314449908cc88a2314447a347298b6213a2288cfbd0e52144443289450166048c4ee813b1f8629ac029919f11ee480c7d485110346332a7d4cfa901f927764ee8f88928b219428889dd05b20a847c48fc31f7a43a47df48658e5227740329333128a02cc0588123006600d44328f889f5302e478c49db81723d7a432c0531f7a3c647e6934f01720c9443280fe928b1444032933324160b6483a8fc491573e9c7ce8fa900aa0c943c78289115643144a2893125961daa41ec83d01fd1446394904113b61444318862f0cc24cc48f6504185ba276a65ec6f90e0641a2611c3850781276e7e2931300ca4ccc2888729266e15b24ccc7070e6914467e2851100ca49dc995472993b632f44cc872913ba308c664d2510ad5308e0198c230276331e03182c3015d308e108904096bf11ec25d49db9e8e32f44cc872913ba04ec7e2856b23123d8c4ed8b5f01ee4d346118cc70eee15dc664531f894a09425afd34d16bd43a61e89244a0eb41d47df4faba08a3dec82592e920913d161c38150997b27744cc8065266649e493b920b0e523f1498f813b00ca49e4905803321d126667e28999197927363ce872e937f0b2c03180ae933326fc36f8999128d26fe997899993ba3f14032920b24ee49e44cc820d265526660f0932b042248644df83c508023e7c7ce8fab252230f2394cfc50e52266499f89dd042232f44e68f449ebf4d148b14f45a25615624e6c065241649dc93c8401265a3d147ab8f5f139a3d52996c4011f5a3efc7e489cd1f793dfe41e80fc997b32f47e185091f8132f60329277265920f6901883c933326647a3499d8cce) (ReplayFast.packedGroup 6 0x45a460949db870a0efa479c715053522ae30189ea906f0bbc36146138c9a15b2308c6510ad1130e91892648007130c308800300c64b4c275856a8c230b0c001460d8e8602fe05f82f28a2306ec00d44c38a22130c7e185391f8d130e00180630a22141c7e282c309864cfc7e192d30b9214ec29a90f91f9a07847e48fc107961bcc3c786cb0e3e24cc49a90fb11a223947b481ff1f12014c2bc86cb126624c487d887522c6133400285fd0369130e001806305864b4c261856b0a2214ec7e4457b983a1c7a261cfc50a22000c161806325a6130c2838fc30a6a3f347e086f30d961c7c49a88d10af9130e7e2878f1f990f8e542860319e50a3624f9210827f1c1436d87990e6104063358b5e814f4d242be40039e8e3ef400180a7027e04020b3c79f22dd04fe28885431f8e3f1428880550a0e467c47c8915051a184c47a885d21f614ec2a184c302ce026c09d8f1907c602e401580cd1072133c116813f0b220642261d33f0066172400b80611f124d3426186110c1a07b40f385910b2a3efc7b48195076e3f3a261c5771fa61e9c67941679f8a1444283919f11ee234414686130a76150c2bd816709863e249a68fbf03da261a309c5070a76150c0528fc703c2467c47e88b111f20f2447a90fb0e06015430986431ed2082c0ff8fbf1f124d341e889da8c8723d487d860e8c27184c0ff8f890b9a27aa309cf690c1f00bc92443e39ed24c8c78c428d8a823f020b3c06102cd040628880030a763f0a001c0031e8d02ee25384668007183c05d80a70a223f1451185451f7a141c65e8fc3233e45a449886430006048c99f8fc91f8225143658fcb0e3e0c5c3c4861306f1000e2838cbd233e23d447e88f7240645a4498828d1f92141c8cf9169126223dc90188f521f6015465e894507c604ec41b810101fa0c7c192800322c6417482f83170f360dca41bc13b042226244558f8887c7467c47a90fb1f82277478c428d842222c402a80610b924cfc6648945051a040407e831f064a02e46a98d511e6e3ce43cd8f3f098e10fc1b8847d087a0c1c1f1428da1f6015412281d703b2471c09f83cb051a03e441c88371e5e00bc78a483793ba009c7be4643906e3f248cf88fd116232f47df80550c8623cc7d04837a33e23dc90188fd00aa018410385c9267e20dc66482ab1ef63caa6dcc4c70f420dda321c6cb05561c94499893121f6190c4ee8061040e17247954a238a7e3f1a307cf471f7a144405d85fb0a8a029c65e860f14463f22664c0610b923cd405c80fd048a075c8e3813f1f06009c4224a238a22141c7e28a23267e3f0c8cf855322d23f2c498894494473f142888507144633242618fc3233e23dc468857a8987101c2fd85110a0e3f0c9a6919f1fa623d42638db902a627ac2618caf225604ec1208441160e236c6edc885214d36e67c48f69269e079c09d8986999301842e4933f1f86467c47a88f72406015478c80b901fa09140eb91c7027e4c947b44a4d889a0902511c511040a082c02a85fb0a0e3f0c7b4934d1f12467c47c83c925720f2c1ed8fd11fa64b542b5460f8c1e3f224edd28d0519251636387910e3d183e05d860e8c870154862916911e6467c7d1460f8a22141c02a8fc31f7e467c155916912da49c44988fcd1fa225347e789451fa502ee7de80bb1e8d053e02c88f28177144429c80a7029e3f1c28880650a0e3f1430780bb12ba4cfc7e480551e3202e44ee802b11ce23ac431885f11a203fc067857d063e0bd43c483710c27131c7e942d3876e16e20b3d341015502ee288820504163f2402a81e10a0e3f1416980c51f12377c6ed8f69005e23942cb814111ce23b441a8873122a02ec0b342d38a0e3e2478c82d31ed1183e28885351f8117260199310829f053c7e442d3805e02e4526414f85a6053a0b3d29b02ce184c30784730cba08d434885c90c86220a169c2ab1f7d053e288853500ca14e405385071f8a0b4c0a7895d13b641bc82c90e91e65276e032895d13b63f045118fc8949b05042cb883511ce133a511c0550df21b2c8ae9307126624c41e590fb218a27741448f17064a2e6479c8f3d25aa3cfa4edc06512ba01547e089db1e6a049c05c802b149a239c47f84cf0af617f43038a22949b218c41a80fd027e4aaa4edc6f90d964574974930712660f2c87d912913b5053e28885350a720784052820b1f8e141c0a78fc485a7144429c8fc71f8a1444283853500aa14e40538a4d05a63324713813b1f921be46dc8933126243ec862828b1e62277478b83d11e593cc67d083d12089389e66482d300ca015405580351f921be471391811b7133260329315199228a24edc9dd1e290b4e1698fad0802276c822905320962e6636592f893b74a440f68a1c85a7019402a82d302764c544ed8b9920b641dc79a928b011a02e4015813f24e52e6637c805513b64a2c09f8b9920ea4ba41e98f84973301548318f7d1e5e023405c802724e50b4e02a80650156004c019803503ae076c12283cb208241d41698f35024e25f2526c51100aa14d405385071f8a29345cc8fc90df236e449890c51f7e23cc7c44e278df2276c4798fa125d23d9a5ccc0a503c2141c7e281ff029f26a47e08fc9029e3da2526c0550a6a141c526905320ee418c37c907525d24a440ff8f84949b14d42838a4d1f5a10041ed85cf1731293638080550a6a)))) (q (q (ReplayFast.packedGroup 6 0x4fde4058656a7eb19749b253f389b615329f8c1cd03a2006a9f7c5830c2e16ea9e4c3bd27914fb6252868703a645129f5c65d279d4fa634381c304a54f9e34381c322894f9625281cf04a14f6e9ed8556a7c719749e793e1a1ee1a5a9efc65d279e43dc34c53dd911e1a6a436c86d124d13ee39584fb0a894f6e37489b909d24f660758242a7af09349eac88f0d2d4f4e85990b709324eac126876301e615ba9e8c6830add47ce2c1868309ea185c8f885f10fb2066c8f953cf88ea032411a4b5b8ce219cc5ad53cda47215a22d0c5810bfe16829e5d207077d4f26375827ea78f05fc93d53a788fe4e9a9e2c821277f1dd49df53ad8fe24eb29e1cc53081231f29e0c1c704354efe255881ca77b199486953bb81ca08f29dcc58b02a14ede2808568a76b11dc21884c8a76701a414b53b1a56a49e41fe53af8eca4eaa9d6c1c907fd4eae24c867910214ea60b8818100354e9e0be823aa74b1b9c13d522b8d7e48aa9d1c66522c14e863dc858ea73f199494e539d88ee132294ec82525394e6e3738278a733198c94f46a58cc21a929cbc47b09914e5607290f486030b8c18053938eee04442b65391852647223aac75b0eaa1b0a487c48d101d175e48785d6a71f1204071823b02de05ec047801b234a04e4061538d8cc61a8a9c4c0df27114e2e3b28810a713034c00d5387820e030a9c2c6a90d4619fc41553838ab24e0637284e8a6ff1f640cd840085230a441fd537d8532440c3bf856aa6f71c4414c535d89024d729bcd0b3102124262c38150911b2234484535d8cca4d729bbc5830be14dd6071823aa6e718748b05371830a0f0a9b7c6610c4645823cac7650f294db6332936c8f2b1e54408536d904e47b29b5c68121954da624c880f216a09329b3c7df19e54d960ad8232a6c7062c25d4b5f8cca2d7a9b0c7df101d1a9633d86150d49243e4878974a6bf1bac13c535d81c6090243ec88510f94d6e2d987d0a6b3010413b535783361f641ff53558dc209e2879c66521e53ec633282409df3126c21584c89da721ac44a4ed19f623b4c02e805b1da13b4e7d88ef900b23b4a7d8c04d009e01447d85351809e1464381808922fa13ca9a7c1ff238d4d36370934b806e09ea9a4d3210a76072405853218a764c821f4c6df07d14d1688d839d20f94d060f7904d113a022a99fc031223643c48bb50bf80ce42fa99ec70305114cee0a58390a65f1b34011885310a2447c862807904ce3c5423882e3265901de044807701154cb637c804f1e2a0a2c1be848f10df0cb445d886ea65700940fa92bba57645da432c59b10c94c96091917e868701a41a1532390ae24e498dc6f90e494c4e37c915ca62300ec97e8196a6130084292921ca5f300f413d52f591b212e20d8c85110ea431442983d102820a1c93481b0a5d323a426852738dda49ca96fc5370e6d44de02091369e2f1b6478b52d58d0e42f2967c03b0b6e006c06c8196a597232c20f4f858dda01147c251df80820ee413b848123bd4b1602086eb077a09f2394c5310e514b0636492b1804207bc8734fa7810e215c7d347438e860bca955c02501114a463c48726a51b007c02592cea51717942989278a4eb0b341da827ca4e701142745251803e1bcc09592498f1e47068e08086a473177c2ed86569e6f3cdc133522790ae48e2912c3251e2948460fa808aa397472c07851ad83c60222189c6f3062546060228f889373010c4dc4f89857e3e2289bc2d50dc244b61d9827ca2370e7488d51298dba1cba88dc6d704cd43ae36c84d08df71bec00f812b22fd43a63848732a0ff0e141ff507da25a107a79bcf3702d541ee40b8850a0ef1b7c29e8734a0eb10041e88b96a0e31c242999208a0d701c48fc50698dfa013c0948325010e463414450678e12418e29b8734a0c301b47c4505fa0ba47e435b827d04f60e9c181910f08ce0f9c14b505d861a0ebc13b505b8e2e0a6a82cc30308cd415e025926522fa021218cc3af0631414e03180b090b7216c0675051840e459250ec3d11439413e2688c1d0e454136017839b04cd41262a1803705ae4832823c05924e94116375827c9f5300c42868fa904cd3cf679e8932a0830e1425183fea07319142f950378d6e09ea7e7c6e10a763f3638487349f9706f40a84fc180c208140584fad85ae00dc0318f889f571b8413d4fa9a23e24cc8ed4fa792721c9a7d2c58323653e8e01886d9243a0e6c7d0c8f1108e099a7cfc8670e450c6618c8276939b1c144e64f9d8db2099487884d29f131c2c3708f85853a0a6c13e90d904f53e0e376827c9f031bb413d4f7da67215aa7bdc30f04f53da60f38f67944617344894f6180c208140554f5d806e09da7adc6f91eb3457c36689569eaf00bc0a092a925353d56341856c9e7f018c16180aa9e7b447c1334f398d16451279bc87311413cd601c8541015d3cce0be8f3188fe19ac25d4f2f8d9a1c92796c8d512723cae37c8f3a9e2f00c426982670b224bd278ac6f9055a0a22713c83f11860f7a6efc04f055a4b226a9c71702220a6a4f6c9eb13da35462fe89e49993052498791c686870d0c9604cbd8036072c0904c13a67a27723ddc4a507fd16b62c687bb02a116962d685a4836305040f281b09447016c96247418e2a44da185c7ad22ee1f8c46988ec8007000c7a340bf86161d0405f48ff805615f448088ff21f6) (ReplayFast.packedGroup 6 0x256c3f192570b9634b22dec6510caa089c88981d900de17ba12dc99928ea34d4150844f0c96117432a8d1104b60c2c68e873b078e35042de85990746317239dc2a10ca241c4a1c430b808a4e9212dc99928ea1e8c32586550b7634a412d86db05421cc435f87cc84b7096c4cc94751a6a34440178d210f461b6c1508d410daa45dc47388ed12aa496c6a287010f5a4ab449483a30e7651bc68e425b933251d469a82a10a0e142c8748d2c8017380ca3a8999054208a41138e1b0016096c37393a5062201049fe800f003a09e41c9830b289a387c69c8d351a2235043658523243a165c4768873122a255494d92ad1a2a1eb46a283f103aa077c0f0911c8617380c00586e705420c4413c83931c364ff4a3a93a5008a010400e800f007a096c4cc86510caa4b0ca2492550be6342c6a6830b1b0635fc6b88d851aee416c42a924e9a9b372c6df8d891b8e375c6e986cb2612165c3d692828617012c1858ea31cde35846ce8ead20b604940f1925d28590c2e18585cf1d6a39fc6d786cb26122156880929a86170c2c6d788551ad90c2e02585bf044e35646d08dab1b2e353482d86f5249e165418580b911e22da40d488449ab321546b18d691ab2416c9278d0d8f5a51da42ac1eb0096049405c8f571ce639f482d929910aa0212685c01d1c3e34d46888d0b1a2a343494d81410172014c954400b801651ca6bac0692875002e4cc8e431cb6002c00780691aea36dc09181251cd2358a6dbc2a128ea386c4cc8e43258636dc72d8ea3001601c474485cd0a3238ac01181eb009a4a4a005c2a128ea386c4cc8e43258636dc72d8e2b00463a8c0f5804d0ca2195492a8eb50be63a5c0058851010a141c28c92791d11002e2e781eb009a0a848b4886310ea498c7448d7b21f20c7c19c83cb1aea002c0da4e979332390c72d8123287635d40948e96a58708a43288655044e01b41fc83ed258617bc0ef4e5b8566377270dc9991c363496692946b1cb53496692946d1a71386e4cc82a1274a386c150800f28e1386e70d8d391a420aac6924e179c2e347469082a31a4951d64cc82a10ca251f4a3a86db28f551f6150864b274a00f402285589cd308941158e689c5f39241528e2ea8f7419ca1c5471a5a61944a24856ca467010c9194e439c8651c469c5479807604f2a3ad4751a3151de42192ac9aeb360c1598d749b6f372c1598db6a8e7266468c546f86221d8271bcde9056a37fa70dd46f28e5385e70d82af0552385a70dce37054a386aa3acddd056637fa72dce5b0566386aa35c2b528d5390ea3a8e43054a38aaa3ac2ad0566385aa39ce5b055a38daa38cd21054e3472a37c2b50552390aa36c2b1056a3472a35cd39055e38aa399c7a30e161ccaa1dc22b044e0ce4090542f83fe02aa734c31701e10c6e373831b04f5266673489991bc624963858924933326646f482a1054651b2734c999054237a46ff82b128d9266615086510caa51ac0f0820b04220814a37899924aa50f42f9943b28e249e47348db31be637ec6c68def1c1a016ca175471845208aca34c09f003550ee1088651040a195492a85f3264250e24ccd46b040a084415086510caa50eca3486db0a762664990543ba87651a2a37c2a100be018c032946f28d30a84a34946da8da3772a37c651027e15baa36c037274943a63d186db21d151aea3580330072459aa35c2a10c9651ac2e4943d0ab151ae032894f0c2151a66f182a71bfd4e9618893a4a8cf1f9496452758dd649d2a32c8e7063e5192a10c5b728413cde36b83a31e6d51968628288a8c70f449a25461913a457a863d0c704c91f4e2d787d2a8bf08a411580710035517629989cca8b71944115822702420cfc2b35459844a192c11580f1007e155aa2bc2b503d2022aa2ac7090e61512619c806925a65122a29c2a5010d51461f68296a89f19e412654118a2a5042a26cde3055a37faa25c6c7055a1c8aa24c6511af6159aa23c7a51c25511623794438cba478aa20d0b9096d416e293852f1cdd35ee038905a9abb236c2594d4b8a5a1b341599250916f22dc46f4d319a96357409281271a61357668581291ab9352e6868d4b025635ea919c229044a48ca37dc5150df550fe954816a8e671b6c39949678a32259a742c1eb0b9a4d42734ce69287e14342918e849cd339a473985171cdd50fe744850b1d4549fe37b805724fd50f6114822b0072006a3ccc6db0e7e1e643b0543b85421944a1cc13f0acd50de3858730a86b39e46d38e6110ca4ff475e4da79c5e398489b8da6a86743ec41c8159099d50c63f284ce933326642f942c98e160b22a17c597122550b6432924f1b390b261648730a79301049e4542b85421cc293fc0b924fd50a64298082a84f1864282542580ae49faa11c05109e550861de8196a31f1cfc8c742d384520894325865503220b4c0c7541f8dea1c92a0dc051055e506aa0ec2a9283707d40445419845208ac00d54178452115c22e822703ae077c10483fca82b1e2c390540fa81e46e2a09c52709a1504629685651d11503e451885700ed387e70f80450072347270fcd29006e387aa06c67327ad502e2e283cb009a49ae0f1926aa8131c2c14d54078bc60ffaa02c48b096d500e37b917ea803068c12449138b96244c9214f858e2e01c47c253ff831605fc21a53fd876a09e29fdc60513bd4fe63a987590d85)) (q (ReplayFast.packedGroup 6 0x3ab4a53d0b504954d5e75693570495529634587772939157e323855ea94706141c39490a94303cc2b6549f891651d2a4ec11f0ad9526e0e18258a933384c70a90d8a8971e14a2554978cb2434aa4ac80b05d6119aa1fc221216e22e4a1f88cca84719e4a115317837e4c5aa49c05f015d438e8718894a92306e448451d182364742a47c6891039523610b8061015d3a262b6811b1d114b1e24a824c8233047496341138232044aa45c27103020f12a44c47f070e05d40a883c30b5a161c3e653d9830e4f629a0c0f7092a4d029bed3b326f9521e1418fd48eb711f43ad827306395216036829aa9071a3486554818456159c2b684f9024151fe3e683c2a8fb05d40c3801aa8f71dd4a3bc2250d1219ac3dc8566a8eb438425c547383820962a38d0b90971445e85c824ca0cb445c0349064a8df163c32b546b8cd61572a2fc45b089a0f02089c113003551768a290df03b51efe1c487bea8ab0f041e1944d808209ea440c88111c1512e255936905ce047c12c834707f20d12a24c387003550fe19383d7048d45ce8b986c2a69f1fbc9a7543b82ea006aa1cc7130ff11ee640390ef0cae1c4c3dc85e90ff13d3e32594590ab93d268068fc5054e3f5a7a3cf491e8e0a9c7a74837906e119aa1ac03d1f5550b68708440a8570e24233542381ee0932a0ec5350ab51bbe26e87cb0ddd506e35d86b70ff1505e49f889ea81f119c17586c2a80351048a6505988fa0e9c82c53fd80c60a5a9e3c0c105e54eb626b86250b7d4e2e1d38466a6d31a34256881ea6cb062c12153638f021b0a9b0c3a706394d3e3f486c2a5ff199c97f4eb58cd23ad29a6c2eb0e894d1e1f89144a68319dc126533d8916093298fc77b0e894c4e25284669ef700f47bd52ff89ae155a977c47f21e14ba60d7867704954b0e7c0827b006e1532956c45b06394a6e3b787710d851eee1c287baa53311fc25d41b180b206c23cac4970f294a562ba92e8a517142497552518a5a494247fc50911fd417e15d905ea39701148e551419002450278acec11e2936162868d849a8b1c0c6a24d298a2634a2941c7a505a54a0637c944aa4f3013ca0e525d8a32506a92dc029281d41ae38b906aa4ab015c94a43138a260c4a7d4c6d91f51418615f90609827147c609503f8a1a40fa8eec01123b9493e24b938a9ba719bc6e94d6d8de635b26b0d45f1ac148d6364941e9a5b1b5c696522f8dbe5172912c4a72759487633b9400a42719e49b4520f88e64d9203bc01f00ed47d615593129bbf14bc6ef4d5380e2354a8ebc04f244943ae01490ea9f3b00c47ce4803805e48720a3c223028d1ece40187b2a3ab07948fa4ead8cf23ab2751c4931d454736331855ca24b00c48754733858a1cca88ec05d26790fa638483e8a23314949274865805e2192880c061269d43c633493628e83179c3a0472980861ca218cc03d06314176166905ca1bb01bc945507180b6484a82dc49f25cd240e1128902847f11ec11f42598d1609627c0c0451f01413616b934c9eaf01c493c4f17808a475a78ac68d22a6371c865870d0ff13af624c90b721663af2760c49f27cd3af633c8ead04961f640cd85f29d6b12ec12080bd03113ab624c880e9d530a3c8e44ea38cea4d82750c65f279d3a5e33c90b72166092c1ea880e84b312a408f82589d13159c32b8e7f8e2617a42824e7d8ce21a5a73cd3470ab139ce41991049cdf03949e34e698cde197434b4e6183a64c7a0ccc1990495396e1268ed30261392623f823e9c5f009ca1f4e2b8cee068c1254e1f821e04f270dc6030d35385e3458e03821e42f26ebc697227e203a6e9c5fd21b9372e24687949b8f1a34256881a9b7f1dcc8a94dab9b5615b26dbc04323aa4e026d7c66b048136ae8da8da780d6159a6d0d1ab1d41367625692809b2f00dc16793a49b13153c32b4d85804a1b2c87386f70d96476c0128933126243ec8b484d30bfe508a6c1c29f228935fe01186cd21cd35de0278f149ae343ec88f8f169adb1b1c97f491380b607b44894d69a6421a0c36f85f70cce44926b1c0310db2134a6b0c6df0a6601c427492771ab3199c7d24d4d80c205240ff81da9a8b288c91790469a83068c0d38b4e9a2301bc95a8d109a6b154c7014d2d8746099a694c05d0625348616683c29a3b135c2a64d1580de34462f294169a1b4bbc1444d0b87a24c1a642c06703bd266636c899892f301744bc4999806226624b6c05d12d9266626890f104c9263e4a881ef241e228a4bcc7032469256e36c934092a31b648264915922a25fc0ae898e922b05940af897890ab226c43a81b48e77078488c431b8d96134212dc03d0635002e701825b00150b4e263882a84b70b4c328873b0e12473412d473b8f461b6ca1545bd9bba0a946f142d38f461b6c150925a84b70a8409f82d304b61b6ca3a82a11c9238bc7548ec1054a0aa49d28311061639846d3801d04f239e49fe83930a4a3af4686943485a70a8436d87a3286d096e3d186db054250dc4cc825b1a2a3484a3a8d350f461b6c150865108ae117432a925b0be610146a283db0b9e321212dc9991a420a8412d82d31c2e01049d242d3a8ea1e8c36d82a10452194432a822724b608042de873b05a6003c0eb94550bdd1cee1e5899905421b6c92d8d450e0244dc68e8d3504520894021873b0322063c6a0859107261b5c3d687c712a2) (q (ReplayFast.packedGroup 6 0x573e2839244ab9b5494a6f55cb806e02aa325c4f50ad1006600c801702410c162ab855b0c960c12ae4c13f0ab5571e335817b2b8d56760dd959c92c706bc4b1539d885e4e7279cc49f1e71396e07b8e5aa90f102ca434ebd8d063af2ae3c0eb0479074e0e98258974747445d1801aa2eb1c4c8ba4ce59126231467254a985c611c441f4ce586fa10346724ea989460a3c24c86791d5252a41fe55b192921cfcad854a18d1619ac48190df2941571620b942d241d570e2049440ab83189434e50bb81ee42eaadfc4e70ab556f602e903eab77129c34487bd0ef2207aadcc813269a4d3a1efc40d07bd1ef634486c3269e1dfc40f43918f7a162c1c850c3871a0ff21c7c6450ad906de24690c2836720241c78466801306dc00481b2ab6f2214acb55b5a1c2565aad9c41725b6483aad8c6b70f0d56be0d38962ab5b0e2c1ff55ab8fe24af28b5c5190e0645aaad4c0330431569e19d856ca997129ca6555a58e121b0aad1c39705f95686147906cab3f122caaf5559aab2221aacec38b1d51566e19f83748e87161c2c2839086830d043a1496389261f7c4b18ea2888b1b8413e432f86624c62195c32f088a0caa910c1c90d064882accc75d2265565e239865f02ca08ca974c49125d15656972937b103d564e44282329f0701147c1554b8dba1f3aa92c013002e02aa822c03d20893f9ea928fe69e9b402c77181291e994d8eaa588d885ff11b417f4d219a420f1a3bdc77b26c556460078190a1231fdc84854b584da52d2ac7c6790932092a74bc4991d2d331e0198cc6a89f1264a27472b8e5613dc2a4558d89ca06348854ccf88fe333a97cd56b006e0efa667c17d25f24e9a541cccf150555268709548a8ef1e14a3b558b868a43e42b7558986ae20a2ac3c7770ad93bfe1558efeab0b1a3408f95838f0a15b2ac0c2ed01b2030aabfc487096555f637086dd078955ee27a94d38d06534aabcc175277155de36086bd0ff155d630b85832ae7135c88550c3a1862042ab8c2ed018555be342881eaadb11fc9b2818b25f155ae1df955304f51e0e37387608efb1df43c186c2aad3160c30b866709ae16e2ab3c6bd0ec150ae3b193aa9e4b073c0e5801a87b3124c33c8ead07b2092a791c80928553c6e01d803d07893b66212836e9daf3b9476c82a71dad3c6678d8f231d920ab478d8f231d923c6478f8f2500461b34133852d223e24cc9405565825640523a1c0c10e854f66335847f27b13a269b4868d100e3a22ab1c885279d1ce63da87390f9955862c58656a97311fc0c394b8a9431a2ca50555f88da12e2aaec15303ed556e449955990fe07e2a1dd2ef08fe08943358f3312064774a1d9298a5f3554c97c83beaaaf03ccaaac7631ea94d5e33c8499216e42cc9ab5553877e1bac1e154c58d165312aa8c06f03b50a462528290a6270e1498941998cee17fc0cc554f8d8e34a2aa6c3c10dce5152769ced30259552e8598eaca96f0604a5b5549891a12e20eac06703a954ae250952aaa8f017c0555545807e474aaa1c4a110464ed2aa0d1b5001e474aa9fc4ad0d1a54f68a2868d0ee64da495a8566aa771a24a9cc7730ad954de24f90bcaa6b199c2ab55339af615aaa98c68b0ad954be38987f4aa5b1a2c865484d909a25d277ec87102d53bde1408326907720ec0444eeda78e119a3b6cef71dda0ac477e47538eda1d4aa95c823291d549ea798edb1faa0ab47f3550b8e0a542a43ec87d03f9322632f9526974706fc7b14a25944a32245d155298cbe11bca93c15d046554961538fd4aa4707149c854eb82ba1682644d4eb191154863888786aa3f1a2440e881b0ef24d3aa54c7d9033652a2a8ed1d11ec5546e27b856a8eab1d543a286c2833316040cc54a7893219e4a5393aaaa330e141fd55178d1654568a280672179544e23e818701d208eaa88c0330155543e8e88250aa1b45bc398950b8e0e207aa84c4f52a05541e01980acaa0b1f341e34b9b97363bfaa81c6830acd540671b8d18a9ff1c1c3fa54fd80be02bca7dc011024153e630c8216a9ef19dc24c8ea3035e529a85ac495216953d6a7a82af05523ef2a7aced905463b5aa79d4f305560aa477254f39fb60ad476c54f1a032406c3c59016a9df0eac23354eda3a20e1c23354eb88262a0aa74c68b23a215b2a73d0831dfe0abc82154bf8d164514a5f90bca9cb0ac47de54e388fa09c40c383be9e8701a40368f42a9c353348e854df80c2076aa6ec06722b1536e031829ca84701f44cc50b58eca508c85a93aa8523073c14854d98cea493a672c1a107bd333e667860919c94d963349364a9af1a0c25387f1299153469bd94d0a9ab03bca3554d3a0e617c2a68d103276615aa5cdcef5054e3c42527c35f08792896512841b08222e6a512ca4f081e28928ccd1990f8d533e34684ad20c953361c38149077d532e3f8881e87e31294346914507e253263b9881ea98f46ac70a54c588a60e1ca50d1d121791d463b194a08e9f4b6c11746af8ea21abc3a754c390623fc2a60c6831ead1d4e3a98744a55b11f495683bea97f06e48e854bd85de1d12a5dc4f50a8d50fea1f863f049942ee33b90baa97309b41df54b784da0f12a47c773291d52d60c083bea967049c80a54b18d121dcc6d554af80be019c10a54ad84124512a55c4f50ad505b6314821c82d3071c27e85f4800b05b40028168a953) (ReplayFast.packedGroup 6 0x524c1d8c0390066156a1d4c21b075208541d88f4f08cd1d4e059843d23d2419480b900b1f223f647718fe50a5a0f440f48a4a8ba701ac344877324e6174c95e834d297a1c4c28287e70d8609d45d045d3a4e636ac2ad419180d6208c0c580a10f4e1e9407986890ee61e241c99509032225ec81d92bd069a0ce42e993d707121ed4b0583c7078a113c20387b90cb22b543a98535013e2e868e9855a95ab17ec5d08b570ce6503424889cb97be272c9f18ad49743293c22088e111ae2dcc58ec66f0d2d1d4e2a682150aa2066c78c8ef30ea6584422088d9216e429486845d3a57a1f6408b84ab00d61a244038385084e0fec0dd946909d603cc8f4903d0bf614c410183bf078a11a422792d90232196402380c50ba62c745278ba0a07b582c10e503ba5e23d9623e836e92f7064427b87732a1201ac41180a10f4a1a244bd847d069a4564187827329021d143618f23094e3214a0e8f490a62156a7a4c2150766086a4bdd50900d60dbc7c084ab257a045c19c94bd12f6506c13d803d0ab525ee1c28427269e0fec13a851083231dcca84806b1046062c050868f0f4e1e94344921b1e9243e40ec843d207611f41a6801925e236ac13895cb03223d944bd94f3145125ee0ec8f8b1fc63b6c78e812b12f540ee21e87732a12141c7778cbd1f8e405c7f28f911fb21b34158903580b2342a7a4c06b0ee61a244038385094e3d2423e834d22b252042334f498ee61a24253881f0d1e486c035836f297a3d242e4941c9e93153426c934e9de73b5c7a4960d1de13bbe7c095cb0a99028634487730142159a3b6cef31e1e3bbc15382b30ed93c3e77982b505561db2777ceef055a40d2779cef31e1e0a8c157876c9e1f42041528f049de7412c81e82a91de53bee0c0817123a13bc67878ef1054e0acc77d4ef19de20ab481d4f0fa0de3c3c1529084a0cb28a43058bae8e83089c23e830304e253b22d6c5e722890c1690f83c0814312b43d387a503161a24182953d06be1a243b993690e265424050853509b214c426d90ff06be474c3b9950905424da408d8115023e12b411386890f120e4c3a093d720ca55dc9e391d11e4616b417084331e3232f43a945ad877216b40dc9251997a337e3a98f20997b337c53d85fd14e51d4e80b900b20363f6480c8ee30d8e013c9284741895a1fa49a3874128be1d4c3614741857232f4a8c40a1a6d212b4347855b23a600f405093f30c5a52b478d82e10e8245122e9c66f0d2e246c48e890b110a174c11a858116010c1608f84ad0d12208c1b7953d044e201c256847d0ee64da43d286891046542418284d909b656e48e893d728720e1c3da83032c260f02182c55b060a03b4af556158ee61a24a6b84a70a0a1fbc40f5613878e05c421e56119b4e32bab07c5050d7e163ab06c12b2bf5582e0b881810231581e1c39606ac13181c3058cc0ac0f05c40a850f18386187c2f8418b88fe43c43b98689031615b2a1cc81f1e4650e2b02d0b72299580ea248466ac03087410985e50c5157feafd84f52bfb4fec4f255fb8d1e27b2afcc453103d57de35f86b70f99062e0c594d58eba5352af7ca130c0e2db21f2c3e5281951ee5278441164757bc59150d196e617f45b643e5949e12542488c168317062c085810707c936be0728dae87cb11fc09b947d0475062e1f284ab0316006479993d90cd652c48685299aabe28c21f2c3e503161dcc344881f25321e94a3d866b2962157294cc47f0222042c08395f328fa4a6411d864701ba4f5c2b3801b256a3d12afac67309161a64447824cabe711fc11286c1278e3c8aaf8cca70c0a326aaf7c40f169d55e65308607194d55b6a20824caa0b1254a0654cd8dfa21e2a44d55f16654f5ea8494390acd369e2fe8ca687cb11fc87887730d1215b43b98689094e207c9eb87e908fe201c112838508ce030419983e502ea369c00d43e5870a11fc1128309084a52241f2823aa9130bcc35c827b2a094f5ea9d8187094e11fc4038225070a119c0c5800f00220ccc09080dd04753b66339933c949f19cc24593d68317062c95743f194f61804535430987861ed49b2418b9db255b40c583f1095a1dcc9b48807149e474423f8225070e05d4a668467061208ea527d579283652248e843f1895a52fc4118a4e831755b476c847f100e0894256877326d20e143f487ef2a76119ca4a811b03160fc49b2947f82ea46929b2d55328fd062e23f818b26ca0c241e395ed8f961b0aab6d5131db1337e301860719bd3b66883847f100e0894256877326d2208c34495ed070a119c76c953b268e04549e386b923a23c94a444ed9870a1dcc9b487e92bbe3b64ab655ed8ee64da425682250d12201c9ec866b0ada57b4a848e88abdb11fc1129577278e53b2abcd1d1070e55e2af5c38723a155b623f81872972554c1e1956d0f99174e33785d2abd3460c97455e7821e4fa2af2c017001e065a190c49504420c82af1c0e7226557862528e16abbf043c957539b892a38aa8e1cf81273647942ad4e03a2de1c148e143dd8d16127c7014321a16e2304466824706420f721f7c3ef26f62062aeec37d2951576e0e28293080157668f2935904750fd61fa910e99cb124467255d78db62522aeac6eb0f9d263e012898eaacb3bacab28f28a9f7017ca7d80ac990b006464241d580320752ae9c0e902f608eaae8c4391fe1))))) (q (q (q (ReplayFast.packedGroup 6 0x5b62c5875281831a3c050882d06d21a3c0608d53014220b4218847702da3bcc7a580f30f120e4c3d287a706ae0a6caa0855d0ab61aac939960102a6549c78c84e115622e1c0648aae89c3138433886971236247485b88851522513c1198475163105b62188ec11df605b2558d5ff2a0657ea548cab1289e2a42779c43121a605f4b0086aa9db355f476c4d5381421a3c6a983691059354e3d387a52096030405087890d1e20b423b835709820a6c6a9952720c9354e1c98d531de50a6e8fb829a9de71a3c3198ef323a600f477889a9201615cc5e14d539e9e1a3c31993d923ba19ac9ed95f31e263c7c14d927300d63bc46a950818b1a4d9214dc06905364ecc35b83850f9a5152837c6dd0dc20f02825c0a10d1e131c41649d9a7f62f7c4ec503b8dbe13a280cc65b19514006136804307893f663ef8cae9f972c0c3038a0a9d133a2452c860319413a2630385fd14b5030606083691ec92f0e80b8ee320323f647e386c72502008c79e40c181822e461b18f6489c32e44a828b2481831e9406086ab09c22f0c8e9855c97870304355868f0f4e152c86995090c591d1667d85fd19dd138606087a70a92138402180451eca11dc2638e8881833f2c3d387a51eca131c1ab836308ee13045e191d30ab613dc03585631f024004090948101821d14791901b89b21b0a800c56329c245125e1cd7b01424fcc2fd85310ab600f43b689a9178619c455793e317113f9e050882c9baf19c46eb4fcb80d650ea76cc27b1db13c861c38f209ecb0284347882c9e43117c1c4946e9e3f11fca24947d07853c4e33585569db355ac90383c49d134f2c1e2427595aa50120c5c19b0321028634487730ada09d4050818b0f4a0dac1af86671b0754d42ae84e523a5354e805901b1fb2406480b954f2001347621981852b81337e38a91b11b050926339884f0491332e3b982271d112f7e305898884eb1dcc34482750ad922ae070801a84eb09d405087a5026e44ca3f4c6e726951d4e1c38fca8e831e9c68e46ef8ce64f54124463d891612e213ac2752a750dbe3e583c084eb0dbc3b987a5023a4af434482750142159c38985e30a0a14c4a9a459d8ee61a246d591328a2301a478f43f187e2180c3058cca89bb01a478993b284eb02843b9868906de4af408e811709ba1e943d3834d297a09d42b344df9fce3efa13ac4df0e2609d42889493241600e43f395ed0b7d144638984df0a6a1bbc2df87c90d8509d63da92c30d7609d226fc185031a02aa26ec36f022e047495e882301421dcc34487a70f4a0d3419c94bd0ace1c4c68e9615256a14143f384dd04eb3e0436187cb04ea16fc0bc801a89bb1d4c0c28bde86df0dbc050866729621e942ae44858022003c09043e5915626221b7c4ad0d1242f43b9836f0d12159c3b9868926d212b495a914486df1dcc08d811f0d124da425680a110460dbc26e86ab090a02ac0c684df27de0f9226ec11b023e13d41f28485a946027ca7443e5a28a572c05595cd031a0e149a38f65077d0dbe25686890142451408d81150ee64da441187a706de15242a585af09ba137c31286170b62121421e81db078a0e1c1f24485a68e072c89383c486df1e9c05084ad06de18942a684df297d0dbe27a87a7095a1a24050914502361dcc9b4882306de4f5ca0d843d03b60e243e4801302f20f141f2c3c308fa09ea1b7c77326d21c4c08f84ad044e208c40383850fd21e941b787410dde11f4a0740a181420dac05086890ee615b408585670a2258549c98f21020e043c079818b10461e943d38365026e04e42ad84cb1f0212143b683e50bf641949d4821c87cb3d2c1f28b20890b10f420384852be2110446c90b7275217ec10a819b214a2dfa242c43d1e961a3c77983e50c52178c107881f08a6112424283c70f822d5c7a58ad528f6452446d863d16de24142ce451181420dac3b980a10d12159c27a856d020e042c08780f31046354c3d287a706ca04dc09c855b1f02136c298903b0a2240742038cdf2c22110446c90b71db2434266fcef119bd144625384270a22546281ec5fd23c540ee65e8ef2a03b087410d817103bd3d2e32e865b16013d2680b8fd905563f92790d61522053c7e344937d1e2723cc253881e9de7405c7718cdf055a3f62765d2390c513b262378b1296472c8c5ab4ba1894e1fa48614ad588de11b455c40a18ee61a24050856c8ba7174c56a8ba11e3d2f7e10a8752974304947704ad5824e04a476447b580ca00dc0574659911e092a2e9cf4b1e2604ac76541918ce64f5412540a18316208c3b986890f4a1e9c05081910ace1dcc1af83530ba6550415080f300d6048400880c10e8a1ed4b0a91030aba156c32c84e90dd22b5416c94fb078a07840ff9289174257c4aff8b7f0ce6122cafa824d0ae642dc86b92f497433f1c7ec8f21203a3f947c8802928c52b56150868f05c2101c219863319be57c4af784410ce625ee24591168f6b1a24a84855b0a6a14c426c87b505c2440c25387b9a69e207a3dac2a108660b0492845d38d120ae416682cf0ace55042e992730ab5174e0358121018208acaa082a12a12156c2988cdf197a3d2434e8c85077202ea0c8c7730d1206442b343a9875e4e2a05dc807070a02ea0c8c823031602843d387a5100e01ac0c8961521f2174c81d84ab257a0d341998713256a14142f187530752) (ReplayFast.packedGroup 6 0x39d43fe85250bc63a926eac809100e14bc2938e811ce2178c3fe471985a2117c22c83fb059e0a8440488070e3254f46ea95f32bda5464ae087fd2a361714768851b0a4e39aa768c2cf2bfe34ba6eaced11012201c6ea87f51a8d375693692171ba949b640488070fea376290bc3d103d2485c48c814f1d15485e4048807115a22bc1e48857242e02242e280250ffa3a026eac809100e556a38cc2cf1da20b4422f845907f60a8440386f10e3239146918dbb1c7a393c28d870d1c963754428916924da13ca6eac1e90a3601dc0448d5500420c3c6c993c91c9a1b246e0c3131c7d1c6637882cf1da20b4415087190e1a3adc6a38dd91d26146c0a781e9115e431442b89311b4701dc04492d71ade0084762830f279236c238cc2cf1da20b4422f845907f60a8440387191b460f4468b8dcd1b821fda6c5c1f503de37242d88d8a9b83370c28d86b70de2202432786530b8a17c427988f511aa43ec49c92d71baa1f342d785911b821b2c9294da38de20b4416782a10c9e194c14588ad115e0f2442b88d52ae217142f88da31d16370c697887903d2366490b85070a4e57d47354da3859e0a8427985072bfe146c6e6951910f249cc2d88da2abff141c16782a11a76345c28688791a56344cafac5b124e550563639414abe7351c749850f1d0157b66918e3d0a1e38eaaf5ce391b7a39544918e66ab8356e469b8e870a1e39c2adcd5b91a56146473555b98a16149469754ff9012201ca7f4c878b661f3261ccdb123aa3b124acc9591b7638f46c98e4d07aa17441cf8c3892b30f4c6438dd51b16370c364839f0f5a25649264c87990e174474891d51b31321e1e98c86ab5f37f42948df88e531bb4394559dab3a144c28f8e6aab3b3a0c2868e6cab23144c74a5571900e1fdaaadc7f51c9d553e38985ed0ff954f640588090dda1b0a367c6cf0b2a1332a8dc6f70df238f2a8cce8b1cea143c69d55058d9614348ed44f18a121b44278800109a153ce37082d1062209e2a76c78d0e7a0bec3a65301898e4c02686c6f91a193ef676b82b3055a3ef2a3cc03528f10c86245846b06fa12cc19088d8a9cf0574aac8c88a9c3198c8f64443891212e4221832ca2831d948a054bd891619cc8a547b989461ee2a37c681093e4512822c1a1229a1034aad4d45876a41124a9c2a31a89170e03080350b85232644e911a918f0f4420f88c71192431449648c99192231c4a990c528dd1f1e22e845707f51ace35987c6a2b7456c9264007800e020a77ad4e705520a8c77a54b781ca156aa51c05f015952061689480a8a7008ca295491861e3e02a40c30f2869466e381919aa8f70f2ca6d546f8f8e1acc82354699f7e3f541528edaa8c751d4853545f881e10445134a8194e22a043028a68a8b3199c2dc5439802e56424d3cbad144e01f44d3541d834212440c8536188fa116c9b0540fa41e460c71553fb86fa56ba9b8c385084e4dc29fac84b12414fce12e8fc4a7df1dfc3448566a7b711cc11953d780d250229eac4971bad35fe1598d7ea4bb008c92e51dd844a4772765c46f1d954f4e216959c998f04ec66353cb886652da98fc17329210bbe177931e9a5b00b469642c98dba0b229d8c47327e94e4e08b9570a65b0ab4996532f855a4cba453c05d114d4e2e34193cca6fb19e49e94cc980ce33229bcc06f2761295e9bc8c970c0e295a9bcc60b0c0a296260bc493182d05c62378170836708a40d9534b8ce22e029a3c65b218719c486186969fcf179477740c18d1e03041b68fe698371234244848718352886510860b0c0e2ea2510ca210c0a287a989ca310c06300290dc47504693d964428a90909b21348534f198ce219cc5924ecb88ea2fba5c8c7130ff905c696d823482db05c40b643698cba2c4a178c6710ce619bc5bb40c19eca03043d084e1071e15ac3d387a505e23c64347847706c6131c1ab836909823b2c90d934728b2155c6ac8b909d9735ec34793130aae3d3c2988ecaa68f35eca9385d313514c4e0c286190c4a0e1c10992b500de44c40ef52f58b5e0f0a96cc0f72a094b1e2458e2aa38f01b48e3504b9eae15aa80ec0f7258d2e46298863085e32e4417844e18c9e15b2182c6830be10bc63d087a709c2412c10e81710302086c78c80c10ad601bc7b28477003608ac2b68f550c9e40741c2849b06ae0da423393b11af60bc4a8d854d26323e041824f4d870a077a777c06f0a0903c600a800f01e1196632c86988e831c5c36144e18f42030427087411dde3d541f84eef81823d34771900b0f4e3bba270c7a109c13bbe80b852d13bd138677784e0a5872a343058cd89ddf03047aa8cbc89c3412c06083930ad61e9c7b284e10ad60d5c1b48d7b1e9a405c771900b2a4e14b44d244e18f4a1e241ab83691af613d427c8eef197a13823aac6c305d61d52928c6712295487e237914aa4171adc28251b188ea08ca861d379123542168818e611ead3c6634580c101421a3c78c501b8d363c7e8a384409e3342f424f882c81831e840604f13a0361522779c64f0acd3bc632e89949b07197457b40c1818202843478ef10cce4bbc3d28d82870f004c1c381792ad52f7e5ef89de9de30d8c4164d53844e4c4a270cef109c12f0e939830f0ab503065c880c0963351f425d4ab1a3d24192548c46f04691d4e9f18a9a89c3402c77190170a5a2f0a14dc051207d)) (q (ReplayFast.packedGroup 6 0x145c9388d470e1a34fc61c80f48fc70114a104729aa7a1bc437682cf1bda0a8440584650c9e1164324880708be1f8c6918d2f22ea1c3c1fe8d471a7e0f4c61c8d490e5234dc469892f0f06323c69e86c70e7a5054499892b0fb613fc641492faa7a1bc416782a106be1e9478b93c91a7a0e4c689941503e64b2c49b48d39a8e0a844038d430d921eb46458c930e420d4c4998c190ece24aa394c2cf08a2117c39485311a2649cc2d78d431a420e7c78b835f18751f8e6f682a10fc624bc4698e3d1d1a013c2a98e831ab614b4095801f1f4d234e4978ded0fc61bb440584650c9e1164324845f22ea0ff4469895906221e0c78b836b0f4a0e4c7288ec7009e0f4c4b4919d00fa27424acce47204e3a9c027852f2339234e32786ed0c92202c232917508a2117c394853124e616bc6908f170622391c4699026925f0a846f687e30dda09fc405846508a2193c22c864908be25648ba83fd125e1ca429892730b5e348478b835f06b631ac6598409191524bea9e870f0c9e1bb4324880b08ca45d403786c70de22e644978de497331b1ca9e86f11c9e3b0c758804f0a5e07d49148d0d12720c9442b8d871bbe01dc0458db11a2e35ba4acc6c7054237b43f1953d0de209fc71e804f125e3a4c3868e8f12b224c449c90c510ae0a2c8eb83cb1af2019c5cc8e870a5e07d46ef8077011636646ad8d1782460c3c05e91ca9733201c2f387f692b354f437886c7125e3a4c38694151d1d24be49d91a28fc754f426587890f06256471e8e8d009e1b1c3c58e8f0e1a3a4c86785070a5e49cc3f185b10b5e36644978e9092b354f4376880b08ca193c32491750e1e2564761878b204d2566a9e870f0996248c75c8e4b0d8e013c86785070a5e49cc3f187290b5e36a44978ebe92471e2c3c78e9a91a736944978eba8e3314bc93c46b1803e04ac04344f38bda107e38987f284ff0b3c150880908b2201c22f83fb05a209fc6938e391cba36f402786f9083e399c38c88d31ca61ac449c84f310ae3954759871303d61ff42f18e588d63202440393350f121e0c4a586b11cbd13ce37c804f126224e4862916910ae493427981a71d65234ea9e870d1cc6193c324880b08ca1bb48ba8e55059e349c1688e5d054220244918e6511a609a4aea49238d9234a472b48d39e2e193c324880b08ca1bb48ba8e5508a2117c9e48d9500423a1472c85af06111c66293851b1ca63954389953c883f0b3c13f8d271c72013c6de82d11cba0a84228845f242a22bc86288571262107c38c85070a5e149c28d8e591ca639543948f1725ea49ca38cd2351cca4f246ca80212359107e168827f1cba38e41508dbd242a431449886f9059e349c188841f1cbe14b47af441f85a209fc72e8e39054236f490a90c5126222a487d86f9059e349c188830f1cbe355c20f87190a36395446994151cc51c663638e391b7a485486289310fb21be4af5872311a61ac63c58e62883f007c363941284ff0b4415087190d6209fc7228dcd009e468c0f488af10ae107c73a80250112148474c441f85420b4472291a3115e215c0f4841f1e2e0e4c4b448ad8b5e1f3220fc2d11c8a013c150830f1aca007c041812b1d3109fe38c845f08b20fec13f841f0f0622b46dd8e4707aa1e2c64548ad883e1bd435882a12346431449894150f06381220fc6b105421e241af841f0e4e141c29685271c7e39b49398f17072625a40f48d8a883f24c449b8939218a232c42b91a31b7601341ea81e9083e3acc1c98f171c7509fe38c86b108be11641fd82a104fe0d7c4568e4b0f423942456c9230dea013c8d1919d218a141c296852f0a4e146c49887e30e421b14456839312d207a46e248ad901620244568f170d861c3c73d427f92461e0c4ac86c71b9e09fc72349598dea1c8449890c512b214b48d18b991c9525664ac804f219d25666dd83d51915248e37a87890f06248c7238dbb1c961b1c3c8804d03d22e643928931127245a442b90711d6625625ccc5270a3625664698e3c92471e243c186f5009e0234862893104fe37446e792290f22149c28d88d31b851e0e405878284ff013c04690c5126222bc42b86f503d225a41c98923219e022403b92290d8a007413f8311061e359a491c1e912d20e4c027808d115e215c75985070a5a14bc28d87e3115a234c73d92730e5216bc6d491d51d7d234e387953d1cd922b63ec864f0ca617e473592730b2216c42d789588fc73a1c7388eab0e1e54f2358c2d1059e0a8469d8d231a2e1be45cc86b1187234fc3878d2f12461744aff85171a6d1ac61509215218a24c445688d300b20f4c37c82cf233a1c8428386b10d961b243f18d2b1a86173c93985af1a6d30e640587890f1634f43c1c3110f052e6615082cf2a7a34ac5cc851f1a651c66168845f08b20fec16782a11012201c38c8c392a5e351a61cc80b101211943278649100e30e47228dbb1c9e01340f4871322ea54f43fe86eb1c76178c7268eb31c823b444294c39809e375437887131d6e37640a781e9115e431442b89311d663a046d185070a5e49cc75885b10b5e30e2759c52725553756027880b1012201ca9e86c30d8a1bac6ea8eb324da1ff42f19216a4db342c6ec52179012193c40386530fea17ca759cdd51012201c6e68eb71cea3acc0f487fd004a02242f188531d4a3b4687d91189bab20244038dd51d6e) (q (ReplayFast.packedGroup 6 0x4347304c87990e0efa7d3ce512761370e0868dc29ebf122425c4ed181ce43f2763c49921853b0e245846f09713aee96390b928093ae60d18f9a9d6f197423794bc90fb32240ae887c9d57451c25b4ea78142523a434c65d10d1223e0af90448d2b223c34a4ea58846132272dc4951cb53a7e33580e504853a3625693e69cf719ac9dd4e778a1e3b9273ac47708620d9c9da845306c255aa736c68721e139ae052821c9cbb43841194e57870a108c24d83fa9ca343dc34d4e47892e430a107c3c7041e0f0271cceeb054a3f7a6ecd4f528d13756338890e8d2744fc34942d785ae09f26e8d0ad0ec1373e24f92d49b9b191425d4dc58de65052210c07d0841196633984910cb1370e25490bc9b8319f432b4887910e241c2cf4b93891a12da4a5c1c9129513562cd84d493bb277428f857a95530f9c9794a1b97262aa40ae8a1a9b7b018c9524dbb809604a429680869b4b01346d24db18f222eb26d4c6cd0e45369601181e9055e02226d1c0b9024a49526cdc6d11aa917366cd8b208b97172c7c685cf200d172e2e685cb1f31367e0a0916c9b371c745bc4d938cc21a8a6c5c50911d323a48924d878062134a63dc64f0ca617bc6918d471a5e34dc1e985cb18f5234e34788288003234c00044e1867213826c0c21101611b3e36790fb126625126b7c13b270d35ae030942e9acf0ab40278d0c983b45dc60e915c9acb015c09388fe9ab7015c9664d57a2c6307437b87912669355601584d089e324cc49890fb22d213c26a4c707083d34ae6f282ab1bd934860f68f669a2f0f2c2e28d4c9a1f01449664c8f80a200840f78088990754940ca4c3b9016201c19d9520987301048964b998552468a000c0010c92156412d85569723201c414496da2f634cc28d8e8292b3193c2b749379d1639d42848e98925f3a1cac88ea491a70004324830b292215723a6c73d0f161d32433d0f9280e3d5a3fec04d03d23aca3a0c80b10121d023ead28f0111000615c80008f07179c38ac809100e1c543f946eb9012201c37547299012201ca9747199a6614a469b46eb8e26178c3f944f38d96149c9294001859a00020cec19d1071107e40488070fe61fd42e283cb04fd000600082d11c010fae9e18c9a84ff4ca48cd40f58bce1fca046c80b10125692000cded04fe0b3c15080f507d6348c69586f90d9613cc697808d00020154687841f0e4230e42b28d3e883f24cc87d82cf22c634ca046c2cf09e634bc37c82a11012201c20f8931218a02341458d470796553a20fc2cf09e634bc03786cb0df20a848fa8d370bca107c6a390cf0e42141c61c93331a7d107e4048807083d13ce15095bc87d703d415083eb00a240fc28d86f709e61bac39344f38a36014497543eb81ea37b413f82a109e638ec02783eb2346431449887190a5a39b238cc6f9233a1bae91487890f0639da1f5ce6b1012201c74083eb0bda1c4c95a86c50ffa141c1e5930689e70a84365852709e643ec499872726361e243c18e470f2238fa279c2a104fe37b437587d50a4e1b2c38c885712724c6c2794719854209fc6f686eb0faa149c38c872910ce39344328d9290cf149c3658809100e013c9838eb3079607bc49b8d990bce2e4238cc6cb004a149c9298591054209fc6f686eb0faa01040a484f3009e1c649838eb3079607840ca826f1bea202c232864f0c9255448ba85e51d6113ce40488071c7a13cc72747d58a4e1b2c22c845f0fb21bd41fe8725126624c487d90c5234638f4726806f223221947208d930bca052410181da8dd7149c365802505421bac37a90ec8de343ec26846eb8dd6149c365880b10121194327864910ce1b0c8ba86f10e4a24cc49c90fb10ae494c3948591077a1f52433c5270d96202471e931b126643ec92985910f991ca67278db1009e07bc75943eb9016119432786491d0245d473540f59bda1ca407a886712b209fc1f581490a360a84469892f003e2e6436386c91d5e3aec4b692789733007c28d931b21ce24e40f081f510ae229c94680671b0125661f585b712b124be5cc86c70d9224ba5ccc2a11bda1ca407a886707d6234c28d91bc91a70144a9e8e4111a6007c6aa830f27923934364894d126245a49318e4f0e1a370472548d39c8207d446990e706221b249e48e4c87d7146c02882a107d639046c980212592234c4b6c8570f0624e494843eb926e146c028953d05420fac28d802112da367c6cd855324e236946d886c70e1a34a46d449598dda20243e6493783ea07bc6cf48d39c82391c0fa86c721cd219e39480f50a36014437682a11012219c46988ad1c99234ea9e86f123764b5a433c0f50e5254f43768ded04fe2024469870d115a54f437882a108a2117c49b8d211e2e0c3c4ac896d173207bc43386fb1a9d2e6628d924692db007c0108d4e92b33afc9608da890cf146c4338e9e926f146ca9e86f10292080c49b8e9d1d3e25b43648d7d00ce229a49bc51b102e24c496b8ebf0f1e1bec940892f9ad6154c75d48d38e5203d428d953d0de237b415088d3125e3b14433c86725ad24be37688091159234e28d82a1250903d639486ed059e37b44048d2301ea22b402e953d059e0a84228845f1a861b2446992730b2216c46898d21073e3c5c1af892f2542351a497c70d1a7e30e463648d380ba141c8678d331a8e34a43868d3e81eb0b3ca9e82a11a6e) (ReplayFast.packedGroup 6 0xf4e1a3834b015d06363278649100e4aaa046ce151c021e9c04682dd0e6d03d649a8dec811b380470a87a705a6023439b80f51a6e349c3d380011012114422c845f058a06346a1954b22520efc383870913720ff4adc8c7a831b348c0008d1f1a4e202c404845108b2117c3e0839d078206346a38707141a314c36186df2b8106363ec83d307fa30f207ac0011a3e349c228845f2662321c16283c11a86348c07a839d29fe4a846a3408d9c0238543d382d326620a840469215190e12c41b38e0925d6000422f8451190e0f046f68023073a446c4508c53138a232c210408d9c0238541699331058a0a8400085ef1c5222740c6808d1c652276000852b1f8902360008e19009e387432786490ca64cac71086df011a388c9388d491c6917be7008e1505a64cc416282a1004625b40c685ef141a28e44898eb11cce22747274913804617bc5068a3908be11641fe800108a20f044898e591c820e741e98c36922737b40fa8913073a25a251cce651d5e39347629279231a2e62506c45908be4ad41fd94fe9227393499f8e3b0dbe02322f7cdfd1bda008c2f78e911c7a227688d889d24f117be011805124ba214c428911f22d2446c9218e4d1a923b120c6ce01058a38543d382d300022024228864f08b2201c22f86530dba552c89487cd105627341df87070e1216440bc818d22f60d9c1a785ef0ade47446428df51bda37f470889131b6925b64b68dfd0a3237d24b6ce011c2a1e9c92b8dfd0a4a37c249bc1f522d524d61ce8e08873f000449a8e1d1c660e7c6c849359b5a0e741d18d948597018c16592a68fff079451c8a0d035e28fa3f2c9b90dd20efc3e747dda1d61f94358473b80c202c4056836b06ce20aa394c2c320a51386161933909c11bae027945288c71c3470342e586725142169ce150002201c37582d30d9a1b1c9418e2c85a724d470a8e8b08c61bac4b689371bca013c1e5800105ca0b4c49989311272447c8b48857098e1ca439d8e348e53013c00088070e521fdc2e2919b1c4a1cee01182670e760222169c6f9100e0b4c39142e58dd63a2c231893512da379494887dd0dd63a2c6f286f9223e0b9449547dd9d16118c375893512da1f7449b42e59c2a3a2c77984630dd624d44b68de5100e336c37c80010ffe1c944988939218a215c6bb876705ca3a747188d090046099c03c8dbb08e24cb23eec8070fba33624b6c001055a0acc70c4937926a1bac2318e151d163bcc0008807126e38c472584c70df2013c14590c5105624c43c48da8926f24d437584631c2a000440386f312da013c1458937218a3f1449884c70f1e4a0441587a51c5925b67458de4926f1bcc14590c51262201c6d482d38f120b4a49ac9370dd6118c70a8e8b1de634cc6918d3f0f1e000468f82a70df236a449a88d11a66131c8d5868f0af124de37584631c2a3a2c779864f126e15b2192c32500aa343249bc00108a2193c22c805f126e04e426382d91b6a45146f28df91c0e378402c92f10f1e1b34153831f1a1924de09c930c8dd74b2c7004463a596380474592cb1c2a131c2318e3f1c8a4bd4296851f0dd6348c71d88ad126d118e70a84c71de600043278459100e1be42318fc51d3a1b341538da1105634f43c487a50e423a6c4998931223e43148dc8d5f0f5a25b469991d7009e008c6bb8d7d0516099c18f806b026e46d41e58393295a10e23d6c13b247d118e2898e1525963a2c2638ef30002118c32784590c92194c8d58d3d0f5a1bac69d8e8f1c460b6497d82a7068a35e41928b8e8f5b385426391ab1a7a147c29685130f5a3a046a38e93115a465269ec64f0c921a8a3d6ce15100e131c41587a50a5a19243d68557115b202437488ac8f5b38549658e8b100e131c41587a51de63a6449b87ad1a8524de22c845f05b208448ca843d258224da3d6c7ad0df2000469f8d1f1a7a0a9c39e9415125624ca97ed4a911b54656000845108be0b640328211254a4652779c4c70f42485274cc0010d9a1b2471947198e3214b42978e949d17385474587a1187536061638d80926f567449b4e8b858213847794d3b92da3a6469d85151d1513862708d7a9c8b391471e85131c7d4bd671f85291c814bce2ca8cbea5d700046f052d58b221f42965ce1505b64cc2960d2ed08094aae351882881eb202422c880708be0ff41fd870701e9321e000880908a2117c36e8c872a954a861e98c3ca52324cc98d52858d6e1fca86fc14d21be112425d526d8cfa1e14877947725c2159c3f787f1023a14122eec2270cca4c742ee9144a4c7122c237865d28ea08d275dc4171d7508c60ae82309b6f15746db8558a4ab15dc8a55253894255ba923c45b089a0efa90bc0b924a94856403882a9157035445551fb81ba4bf2744d479003603440c74b9594522e5420b8ba694bb3a2452e4cad804a50c40434ca3802647ea52ecca3195a17fc52e51f5884e410280dc5772035472e32d9148a28f197473e9147172547262bb869a9bb7376c48e51bd88d6105c25b46938ae21a4c92751bb8d0e370a8d6c82b23d92e4e2378b92931f0abc4c751a389324676715860327b944b624d912ca2f7108c89851758ce2493a8b6c497228145767ee902b064a3d421fac3f5239144fe23a8c88a25b108c83f50f1893238aa870cb9b054a0acc8434e399c723f4a838d5631239000e09c8002a08b)))) (q (q (ReplayFast.packedGroup 6 0xfb41a24e4b9d561a5a4b1c37d12c5391631386a89c83122cae192e89c7f11bc24586731d6e12e409391168f2b19c43ca4e3d88de518a71dc46d1b1d38d624692509a1313d46844e338c364582718c577228138b669980f721c538a6104843c9c4b081410885f29c47131c7ef4e218cf64e32436c42510d9387633191a69c3319fc9e24e0988de4b6ca944e058ce22042700c60712b137f62f386309bf3168c9334df18a3e413a6f6c82729c137967de8ed71fb60a947e44d5d907e35726f0c4732b6537261cd915f03e641f26d6d26d0c4e46ba4bdc97b08813686a238f4e87bf0df41ef4d998fda20626cac775103d21b61479130826304c443686988c971a0c3254d91a882092a1e1c385084e0f0a6c7c48b28e240726c3c6011b0b15cc34d4d7d8346180c0c84d79821e3d8a6b9c7630ad5357ea69856b03361d8ca534d5790da04c26aac6030d2d353e08190be9a6f11ec3328fb11a6e12ea6a4c68b217a545475a4d478cde25626a1c58b039a17ca69fc7ed0fce1b0a69ec6031cd134ee32e8e7c9a6f51bc63d905a9a6719cc80e49078b42241c7154d2f89ea0c12695c46f1cba2e4a440c1fd110212da693d0b72149206634288189a4712346eb419983460662483c9071125347e3bf87790d85346e29087dc9a270fb49fe4d0f80460a9402790c705151ffe1cd87fe9a1b027c04a801a9a1341cc8f84c878dee1b2c286871e89a700ac2694c858d96013c15693231d6531ee05e803b217d314e2929210987742f461bc449048128e602f813525111fa67c087e90ab52836a1693ce92db1b642cb8d8689c3078c270473f8e7e1c3c3614969a0263d440948ee892b3196c34b46798cf225624b2c4db01d615624acc499216e42cca27881101e61d8c97049358b0219bc2ea492f8cc61a9a489c1bb038a22aa479c6890ef215b2456c71106762aa414c489d8ff202ec3f947e58a4244923c1c6f9009e1b3415780230f060a2c3f28089081a3cf498d47e58d9a489a3c1c6f90d9a0abc88a46c5809e4cbc37546b380ca14d42828d590bed193e36486b325ad16ce094917e88c7080c2f28531083f16c431743fd80823e221cfc06d049e0fdc889432585723e1216bc03705ad0b4ea339308831b1c0c02e9295251636a207ad3810ab90236192839f031a0234169800108a2116422f8de51bc237b444e8df90a5a147c68d8df124324bdc1e080f507fa4a847084325873e0634046871b05a600042d9832505c234ac0008df91bca37846f68d730d9a01548678e1125ee37d46948463083d16ce169808d073e34ac38d80010b660b845d745b380be0b4c0c6800108a2117c09c9289077e37846f68d8f07363152192c2d3011a0e7c192442180b60c4a1cfc7e51c2a0b4c0c686c508b2117c1cf806305864ce43278959040e450a1cfc2d30b6623cc70a808d031a1b144568001073e1c6c489878323d21082489c00108be11441df82131b6a28ec68d81e31b1d108600089131caa38947488e931b32108491a49139d3200048ed89331262447c8b48d0f1a3e349c8af8d12915b000422f8451077e1b1438d88090f9e22b449745b391e63854169808d031a1b1438d80011012114422f892312260f044dc85b30f9a24be37191e9000237d46f08d1b1be237e470280231aad248e03182c3254d244e70a82d3011a0634479891326b61b1438d800123d237d46f08df101ea3ea2489c6c50b62244c89781491b6a37b468d81e914d5244e00081e11bea37846bf8d1a91e73854169808d11e606323f2ce1505a61f940c648f38d8a22766fa85131bf11f96362833b06722562362c45f1eae178c22c87171fce0ffc8818867100e0d3c1a9882a8a2f0cec881418d831a0b4c000880908a2117c3f282d30a2d193e47983ff052d145e28b800108be11441e08c5301ea3782270c023009a02220c6c517031a023416980010c9e38a472c8e71113a1b14429893312264ad46e48da509c234da489c0011c52396415886cd283e3ac2362c0011c5200c4362489d800238a40188e5905621b3474391db12661b1687d91631d29193e28b818d011a0b4c36292eb1be237b436688090c9e201c32982b1267e22744918d85122600c487d91631d05248e3668d2f1a863ea48ed8393126643ec96a8d86913b22746fa49139266507c8d48e92913b0ac47d186cd0dee476c499893121f645a45118913198e2272489c7411b6922766aa8d4e8e8305240ff80351ae11c663c789dc8d8b4bac0c687410a2e02341698e1509c21c6444e8789187637c41588031267e1b1448986e31d7e1bcc87649139246381a44eccd10c921e942ab47198d8a394c693803105661c6448987a11139244e01887190d8a30ec44ece630de6413a38cc7891876398c379878b183a397c3718e648a2f02340c685170e321c6c49745178a2e14a4741871989c21c62210d12122bd0636046818d0e32023438d82d30002063417083259a562eba0c6c6491c2a06343d2889d06be0dac19282d3011a56bc210855d08a2192401984bb23a51086403842112250c9670a82d3011a0634ad787a10f1234ac0008de11bca381c6b986cd0649227604695af1c2a0b4c046818d0f4a19244038913084222742ab49139b6a37946f689651c09227601c86490aba04eca4680b28e771024abf45ef8df221e2210c03503fe1cea0c6c18d1c29) (q (ReplayFast.packedGroup 6 0x3f441cd901312d214ac042898710a6401c88f853304ce260c3699059027932667a88075202625a42958987200e0fa43d39032930f012c042885122d2467c82b8fdd248240aa039cf75203e07c401082631ea2012c03a80731f3201bc03690071fba14644b4925880e73dd480f81f10042098c7a8804b00ea066c10a807305420b6c1628fef1fba06c44b4808280e701d480f88791fa223147ee8073054a14cc7de8a1e918b3d44025807500e2401c2e589690a324a4a43cc00f00ea407c7a894811e4e049443c85f50b9604f44c34879a9024e942998817a26649ca131cf7504c6019c02f806b00d23e6477490071fba078c01088171fa2231480f8ef30a3221e48be919a918b0b4429e889fa66240ca131c2631fa2011444f901f0a7a49cc16893a5290244ca44fce111c1a098c7e884b3200e3a547ee8f7505ee3ba401081f10a3241ec43cd4811e4e013c2b1c0850256404a259c53324ee356493942639eea12cc89c8fdc800f098c44f88a310be215c00344b385ee3ba415288c5200e14cc93b85650b8a40ac80986fd096604dc7938eb3204e43a416d8fef0ac621e42958d6d1f3123160169013117b1c0c17b8ee9054a12cc28a9324902f0bdc77482a500461b7c007806700d63e648038e85203e14f4925923709d23dd4817859103c6050479b44b380ba408c17b8ee9054a12cc16d8fef102e141c28a852b200e407c93b8565249617942e2902b1eea53347cc481780ba408c17b8ee909660b6c7f786c5054a008c027808910a6214488f911b205e205c7ba89b90a6617aa40bc05d204612cc16d8fef05ee3ba4011804f054a1b14044885110a6447c1cd82670da6409c3d192570bd7205c803456385ee3ba401182a5009e1b140448853223e446c817885122d243147068e110b8a466c8038533137215942b18f7520560e6c37e8267208e1b4c7cc90270bd63622362c1f503de407c9258f748967017481182f71dd20a9401186c50a7a407c259804f117a214435880891dae3c9a45ec05d20460bdc77486c50a66401c25988168d8b017481182f71dd20a942598023009e1b7c7068e11134a04ac793803f017a1544274801b0b0e195c3419277200e205c428889b01123b5c80f924b0b5e3dd4696902e89671b7c28a852b200e419c80f42f780be04e416e8f3480bb0174793803f026e154c813879105ee3ba402f84b30a0e14a4057901f05b248648288a3920fa3fba259c05f026e00fc15386f90d9a1c8c4998931223e431440b90070a6a02bc05682d91fde457c823906085ef017479381370aa6409c3c882a70df21b340798e0b1c1a3844707804f004614b43c192811ace3fbc499893112720c7c88f90c510ae01e4133828b01120be417b837d091e22f441f932d0aa2231446d8d2907be12cc803819b03d6069c0358255203e12fc2989239193101760798e0b1c1e0174774804f0a5a04ac6a586c480bb0a9c37c86cd00be04e401c9035200e0174189851320560cfc863853f203e417c4a78fef12a63d647cc8f750292229a82fd01f054e401c02e86cd062640ac28980a920be3fbc6dc9032a18f00e405780ad05b23fbc82f901f24324144944907da05e3e648ea8f74a0bf0a9c37c89531eb2418281ac0390272017c15386f90d9a383470885650a6a40ac05780ad1d660b648138fef0dca153c82f901f0a523d6481a90619eea07fc7cc505fa30a4ada82dc5651ea141662a990269f7b14ac8094fad8a42404a7d4cffb1f1314248094d178a26404a3a0c70300ba1d0445488f50516345c8cd4d6d8bca407a4a1c6f30f1e0a8428f9335126643ec3658df1224a00947e882cf1dd11d3615a8ee889e34ce481586f31fde0ac47e88d97204e1e2c3a6853f0a723fec803901309e2321a3a6c2b11fa2365c8138507267240ac161876b1f0235b417a8933127a1d323b5d01f0e363fec3b5854483cf1bdc15082a705563f447f780371b2e02d47b09027205e3e642ca8a231ece23d40f390fb1eea366c1d98f27061e3d723b5c50720261dac7ee86f9054e0aac7e88fef1b2e02d481386cf205d1dae03286cb05424ce46bd902b063e1e3c37989dd0e3e3c9c49989310b9243ec4a188e50ed63dd439e820b204e3fbc12d8f8585623f4279ecf750e8224ca4c7c7dd131e3c867938f0f98f63dd2779c06700d6172a76bc1f103d63dd463d8f989d8b16148914c3784a609443228c368a4b009429292ba9d7f004c00781da9d7700dc8294eb38da646e4a0b94ec9d634ec487b8d3c9d5f3c9412c4eab88de452274ec46f11b2236c85b8885214a079c1194d0b856a4ac202cc0591a1524d62fe893492cb19ac4b24e9b88d63aea192c001064908c632f823087fb00041fe44d5805e13523fec2b50ff91d36363874c9d3310349fd4e9580024602749c00120c135ae01a8d6a9a871a1c6a14d9589563652748c49b22f50b2e2a182ca9b7b0b1c6de4d5b8a26356a747c0011f590b5e37082d69d171d5c9a64e87aa2a5172741c02f2865342e1558d0a963311fc58c4755a5361d52740c45d1e412f0e1888bc29ce30ce4ad347bd894e1ef2733c00120b1256e157895a9ccb000482f43a980020ea2731c4071e1d397e21994b49cb3129ca8f4e559ab2184411582290a0222ac00d84e522cd394e3428d3f1035393e2b985771759393634195869a9f48ec6a792ae87db) (ReplayFast.packedGroup 6 0x145c0108fef0736093c15082b505620aac7748fd11fba00e490c8ebb0dda49cc13d827d00c60c341e9937127f9093e17290070736093c7cc805b04c600847f7807320463dd4270902f1a1647547748fdd267240ac189901289c30e6c172900700423fbc28b807320463dd490c85af1dd249cc28d8c8f28c23f421cdc2e5200e00847f7851700e6408c7ba85070a7e3ba415a8051102d093e0108fef00e6408c131839b1f0a093a131c51700e6408c36686c91fa2098c817424f85ca401c0108fef0a2e01cc8118f7507363f448af88a310ae093c81792191dd2146c647424f80423fbc03990231eea0e6c7e8915f223e24cc1729007049e345c96b439b85ca401c0108fef0a2e01cc8118f751a163ba416792ec85cb093c0108fef0a2e01cc8118f751c1a384429882e51fa20c949398fdd0b5e16ac2d182ab205e1b248ea8f991fce1c3c95b902b22ba3d4402a901305121e3c49d42e58a2e14c412780211fde01cc8118f75005a1b348af82b1223e24cc1728ee9243240bc390839b1f3247540f28fdd268a1c5c161947a87373f9c3878d6c85cb00847f7807320460b947ee8d4b0f050b960108fef1eea01cc811915f1146215c28b90dd1f3206c46d2424f80423fbc28b807320463dd470686f70df21bcc8038fdd205614c419290dd1eae4ce419d8fd11f321714774910322be01340f1814107962152010c07320460084022c6f7128e401a010c51700e6408c7ba8e0d1c22093c7ee82c109c23ba417280211fa20114376905d064a39947bd827b200e01a40368f270606146c7a88f99115a04940f1839a85cb093c7ee82e500e6408c28b82c109c23262172c24f1fba0b0428b84e11dd21c7c969902b00e6408c15982e51e4e154c813873d0f161b347ba802d1b5224cc88f892b1a5a099c3d5902f07261ba43e9471f80e6408c1598f75005a01a40388f51200e16cc80944e1807214fc108905285cb093c7ee82c10a2e3dd438f902f24323ba46a58ddf09c24a347cc8f511e860b9238fc24f1fba0b0428b807320463dd4696889b10ea255c6bf8ee900721c7a6bfc5070582146c80392dd21f23d5ca058f9892af3dd4696911f126601cc7979022849f01cc8118f75049e3f441538d7f1b3e3ba40278957007e3c9c7128dc9205d38964ab803f1e4e093c7e8807320460a9c6bf8d9f1dd2013c6d88ddf8a2e16bc03990230d9a3dd4016885310ae447c49c807923721c8c17a90270f12488a6e4cd2d1146215c6d8c6b12025255e1278fd100e6408c1538d7f1b3e3ba43668f751b6240bc4ab8d2c9b6301cc81182a71eea00b428b86e90b5e13a42989013200e01742d98f509b3f3dd40168517007214fc90c82d925f6084497680b10f5a40bc7a88f9900923c9c69680b91b3d35fe28b80732046352c774803905b21c7a6a5c0730362408a127c51700e6408c02282cd049e1c7c64cc1b11dd11c7e283821101621abe03290130a26401a127c045059a4e94376827b0a2e01cc811824f055a3ba429f91792bc648fa127c0450dda0b3413d8e0d04fa399c9d290271ef63c9c93a902f0a2e01cc8118f75049e3ba429f923f06ca36c4809424f8d92013c0138725260e24c449c83cb218a215c1448089010e4a3418f81e103c6048c7a88f99049e075228bc07320463dd4706901f0d5e3ba4297871f200e145c7f7894719323f440229275064a40bc7ee86c9055a4afa64cc07320461c7c80385171fde251c80f86af1dd214bc7ba86cd0566326495f8fdc993301cc81186af1dd20acc366871f200e145c7f789471eea407c297802125ba01c41608f9925a635ec026902b0672404c4b49248928f1be43798fdd205601c449ec2c125a5145e38f900700e6408c80f86af1dd214bc7ba82b5127a3f443c18f591b923f7437983cb0a2e40aa49ec0732046407c3578ee9056a1c7c803852f1eea38341928fdd0df2377c42b893924521c9c81387890622404c3c791bf20551c7e7ba901f0d5e3ba403990230a5e014438f8fef056a205e8d08c8e8e3f01cc81186f71eea407c3578ee903e214bc0108e0d0e3e3f440229275205e1b242cc90e71ed20ab47cc8fdd00da399238fc1f11afd1abe80f86af1fa2251c803807320461bdc40b86cd1eea24f464c8fef1a96235449c87250e3e0a9c7ee93391adb40ac6b3c78f2025352e03990230dee00e45118f991ec204e4694d0131ab63d4264cc2b11eb124f615082d91279251e80f86af1fa2205c03990231eea251c15082c305b23f747ad8fee928f407c3578fd100e6408c01c88170a6a251c7f782b1175d251e03280af027202c45d782a71fba4ce4a608f570c26389249ecf591fdd205e03986c520451abe80f807320461abc362c52920251abe35790070a6a1b12357cd97204e1bb4167803904f60bd4039902320261e4437b86c70e3e24cc49e86ae8d8b365c37682cf1ef6205a356d19f1fb9098e2d79272836314b480940839ab23d5a039c2630dbe383470880730a7a020c7748d69128d020e7ba826300e6404c7a880830362497c83b439ba0ae40aa0d8c6df20cd020e094802100960a8416d82d1058a3fbc7e88fdd0d8a0e6c04188530362447c7cc826723fe1ab480385b38a2a16ca039c26300e63ba44c1ce111c1a35a436f8541128d01ce80f82631ea23dd403a804b004207c40398c9905420b6c1688fef043a))) (q (ReplayFast.packedGroup 6 0x52403081ff224e02dc0338fdd057a02ac13d827d23be048c8d283ab08ce0fdc1cf93fd1ea20c7ca124067803e3ba40148021029207fc033902f0d9201842838059200e229c15082ab049e3fba033c5b71149016600f8ee91c1a38446b485350052408a00fce0d1c22016481180671fa201cc7cc801f200e01bc259401f8042016481180671fa244dc7f78e0d008601cc7cc8e931fba0aa4027924b203e07d40a98e0b1c1e146403c8f5118f642fc79380b7003e01dc41d893726a2214c42885c710ba431492683cf079a051c809812b019a033c23a82e3088d01e60338fd100b2408c7068021008601cc7cc8e931fba1c0c89b8fef055252047939013003e16ca039c02100b2408c925901f00ce3f4489b8fef03ea01d4706819b043601cc80389671fba0ff415f806910f101ce01080592046492c0338fd1226e01d40cd821b203e3fbc0fa86df008638347088533096635844dc84e9002e3f7481785910552231c1c98f17215a063a033c02100b2408c925901f0dbe010c7068e1100ce401c29984e90b6a169c03c8f9903d64adc03940798e12356477740739ea2404c010804300b2408c7088067200e35847ee804f054a14cc4dc902f0046492c80f852b20d2022481588530f3e447c1f4911b05b63fba033c02300420164811924b203e01d428c8067054a0abc7ee8fef2272403c7a88f9912d207ac462898680cf008402c90232496407c28c805109d6008c0338f990b9607ac3ea406780ce3f7401080592046492c80f8519004601d4807806d1fde07d489c8f5112d2261a033d0130046008402c90232496407c74287031f3216cc7a880671179016602c8fdd00e6401c014850700ea008426c901300f23f440ce81b100d201b47f78f5112d23e646ad917d28ad01e602c8fdd00e6401c37b82b3004616cc7a880690339016601484d900b2008403c808b1fa101e6809826310a243146bb831f10ae24e4429911f00b20ab437c80290a0e01d401180791b52017417a87890f2240cc81384c70aa604f41ba42638052141c03a82631fa21bac809805d12d1098e02c82630041022e1668c3880b30ab437c80290a0e00847f787831fa20ae414f8f27061e4f2481786c925ae01644988f9922d231ec283807512d2467c045900703ea14c480f42b98df200a4283802110a2215c8628939029e4b5c7cc902f02924f2485687e2853f013c2838db080e701c403941b1857630e20cec021008638340ce82b505663fbc7328fd0833b01cc80386f70052141c0108e0d033a40ac388833b25a60ae47e88023202616cc7a881b1024604ac7938c7b04aa0a7c8da41b18046500a0cec073200e014480983130df61b1c82c8f2680e700a428380211c1a14c480f901300e640ac379878f064a3f4415980231b5224e442b8dbb1ea20ce46bd82c11fde07d46d280771f3231ec793407380e6020e15092d280e701cc49e8fee80e700a48098531203e141c0108e0d03ea0c9419d8fd122061b3401183cb268a40bc03990270f22496c3938f27126624e488f885704ce36941c98f9902924b3a039c6e9231e153c2b087b68053008402189b9205e01cc0ce80291dd2020c7e880232236447c49982e52702409c0d88727061b1e4480942e581063f440ce8021137240bc03980291dd2008c88d911f126622844aa839d0b2216c4327852f203d020e0148ee905ca00844dc902f033a01cc36480431c1a384493985910b62020c80f90070a5e07d437b8f6721ce29ac7cc801f02e606140368f270036036c78b402985ca0084021806300523f443769273057a09f40c280b080530c3480f82e5033a01cc01089b9205e0e741cd85910052228488f895512661b143274029804226e4817911b00520e821cdc02105ca01cc0219381204e0e6c8dc83a1998e3c9a1cdc02100864e0481382e500e6447c4998dc507334ce4815430d85ca248c01042e5804226e4817819d0d923f7418685b124e63f441cc80590f063e6477481ff05c90e66010830d0b6249cc7e88fdd033a01cc4dc902f07323ba428d8023200e446c231889b1f3243140a743999fba008418685b124e63f440219381204e0674039820d05ca3e640a788a9223e46e41cc8f27027602ca172c04302920184172801a87330084186820d0086067403989b9205e0e6435780ac861b407c362819d0e3600844dc8fdd0df240bc03986c900864b5c02c8baf126624e47cc911f10ae0c34774806103fe02b41ccc2cf02763f44793802922350c362038021175e407c03a81f505c201dc53592731e4e06141878f16833b00847f7819d1fa2098e166824e833b3fbc0ce826305823f72172c04323ba455a131cfef05ca06740398021137240bc3648e0b1c1e1be416c8ee90046013c131901f26364c1c49989311272447c862885700f2099c144808907320e8424782e303d6389a131c19d05b20b9401080430b624e04131902685cb067416c8c98833b067477481b100e62eba131cee9009e1be40118073004226e481786c9202601743c88969238106760398021008636f47e092a504163f747cc804900be01940598f51200e04ec8098f270a26356c05c8029143e23d40ce924480e7008415080731fde093c7e882b3054e3ba46de8fdc849f1bb461c40738542008402182b505620aac7748fd11fba3aec3769273030a09f2010c0732046) (q (ReplayFast.packedGroup 6 0x1b8416a9067200e00a47f791371eea0b5437080211fba013c00f8ffb29023c9c809812b02ce40ac8cf88ff11ea1e243c690fb0e6e1cc4813903310ca1afc26388ef205d00a60108fdd009e007c7fd80250552013401488af10ae235493c8089203e07a47cc91ff00b900a60108fdd0552013c00f8ffb004a00a447388f110b249e4044901f03d23e648ff85ea805300847ee82a9003e3fec01280291f3224b42684029803e3fec014900700ae3f448ff901f223240bc039860f1ee901ce16892c48053015c7e880211fba0aa4027801f1ff6009448c911d249a3e6418f83cb00e623f442c80290112021c7ba81e1024601040a4807723a2075203bc07512d101ce01086ac80af013402b885300cf43ec02c405da33e401a02cc01f224a3fea02bc0211fba013c00f8ffb009a0aa401280751b4a021c7cc9013131e25a2026c01f1f5a3fea010c2c5004100a62878c8e804300847ba801f1ff600a477490130a4201640268fef12b63f4402b802f227252047a88f27009602e4042885310ba3a0c0664059a27225a2026c0291dd2403c7cc804d003e3fec290805700423dd4017808510a643ec432902f00b23c9c6a287e51fa1016600f8ffb21d6133c7e88591076a1f4202bc0291dd200847ba81ef03c63fbc8078f988053007c7fd80211eea00bc7068e8f00c63f44a04831f00523c9c89c8f510172404c09393392056015c06782fb204e1ccc283853b242e401a02bc6d910c2217c4a088eb29da43ac81385070e6500a689c8f510066404c0148057200e14ec66340579f32014c00f8ffb1c1a3a3c7e886d90e16536c1e5806300423dd4275850900b2407c2a18d8100ae02c202cc5cb2409015e0108f750e16085c02b8543241240ba014c033003e3fec7068e8f1fa21b6438594db00c600847ba9349200e14242e48207203e00a44014057803e3fec28488650053239c8b4926507310086385801f1c1a384401085c500523ba4165806329b600d4990901f2812128c2e5814903fe35ac88083f30036332485e82ed0c9a191423380c3046e3a2499391568053404c00f8ffb1c1a01d4012852100ae3e6402680291fa244dc1fe92c51fde01a481781e912d21b5404286f110a500a602b8f99003e3fec809852100ea1c2c7068e1100b23fbc89c8f5112d200a414c83e707c224948138077205640cc98092971b71016600f8ffb0a4201cc6d24057a0261c2c7068149201e01b4a428fef07fa0c7c02c8fd100ae401c8ff901f03ea017400f8ffb0a42009402581291a36022479388510076218c951801a80af383403683fd1fa2403c7f7870b290a01640a4801f1ff6404c290802500ea13ac0288d1b131e3c9c7a889690076015c043854710a6080c6b840499b4a0abc4644021803e3fec01091371fa2404c03c94091af6012403190071dd2143c277806711e901e600f8ffb004244dc7e88031201e3e6403c8ee9059636f4105901f0a0e14ec803805b09de23d487d9177205e0b241db8357087d01e601091371fa2017480980298252007c7fd8521067640ac0148077a24a1e340534057a02604a400f8ffb0a4201e2010c70b003e3fec7f780211dd2015c89c8f51202625a4290807700b201e64d283590e660cec5d690270f1a40aa03bc01f1ff6148402580251af652148038f9903d24a4a02bc0211dd23fbc7068057200e14dc0388d7b203e0ff402c8fd12272007c7fd8ee9202625a4629807390a6019e87d87e480af141c00f8ffb00423ba40128fef0e16014402b93d7290a3e640f489692525015e89c8fef00423ba402c850700ad01667068e11055e3f440208fab088a0cdc1d590d480af3ba4028801f1ff600944b4928f010d0086031803528120c7c01085c3029235ac283853b0036048c0829007016e3d4402b927d09dd008603194090e16536c2518e0d1d1e3f447cc904107fe0084283853b200e016c02c405da2723d4202cc01f1ff613bc47a90fb224900a64929026804300d4031870b29b60e2c00d845b281238347478fd10596407c00f8ffb137e02c41a58021200e4c849109311270d0086275850b0bea2eac627825d17e9007e0109023003e3ba417b898280430164803801f1dd20084014850700ce3f44039807711ee480c02e8f5100ae022c03081ff1ad617240918f27017203f41229101222617141e580791fba0a9c13f407980b2401c37b80290a0e01747a8801f1dd201cc010808b1ad6048c809806100ce3f440ff85c91e4e02e4a12831f00ae1b3499c8d1300f1022e00f8ee900b201740458f7d1fb9022e02c801f1dd200a429f901f0b963e6403b88d5127223f4458807300ce3f44283900700420a9c0a7827f129a3fbc1e5902f04160edc21d4079a05613c4189405d80ce3f4402c9007003e3ba4014901300e61b34010804300be017409c8fdd015635ac99c820b1f3240ac278842080ef01cc00f8ee90052404c29f901f0a0e016480386f70042288c6ad8f991ea204e46b5407380ce3f4400f8ee9202601648038073126245a46ad8f5100ba0b0c7ee40738542019c7e886cd0052141c02c91db200d019e014801f1dd20084033902f0b6e4f241de92c5215a02a40c940678052141c02c90070dee007c774853f203e019c7cc8a2311aa24e4809894d128a0a84185902680cf1bb400f8ee90052141c02c90070dee00840218e0d1c22) (ReplayFast.packedGroup 6 0x3ba4012800520461b2c6dd87fd1ea23e642b2902b0de61e3c39289dd12663c9c87d8057203e4c24787405780523ba40029023003e3fec2f28f571fba31ec64281ef1ee901160028045204500a60148067175d00a603380052046015c80386f700523f7400f8ffb057a0b1c7e88fef00e654147ac8f3c80e73e6402d80052046007c81f8ffa80cf015c80380291fba0014811801f1ff601cc7e882b11fde4ce4663902b1e4e01dc80f92fb00cd01de0148fdd000a408c0398fd105623fbc6de8f75267240ac02b90070dee007c7fd88e511ce45a451192651f323d44102914280e7015c80380291fba00dc0029023003e3fec99c8cc712be40ac79380679ea2404c3c78d6480af00a47ee8f570b8a1c5ca608063003e3fec00290230d960b0c663930521f235ec7a883cb2726015c80f80671eea2394478884700e600dc7e8915f1fde4c2c7cc8053240901ce0318729003607241c593b880cf00d42e1801b029a17ca02bccc7058635ec9c98337063e43e41e58717260a3d447ab85c500c6001481189230bca3dd47cc814100a6015c7f7886703ca0e2c0da801b10ee00dc88f915f1fa1015e6638f270172007c7fd802b247e048c41e4029800a408c00f8ffb0df200a47e8803700ae0a841558fef016a365c817902700ce401c03280b120260844367901e80cf007c7fd80291fa2001481180571b2e409c0338f271b36239c8b482a1006e0aac7f78fc11f321be4511901f25f634a2033c0291fa20014811805705563fbc150801f1ff6019c3d6813b200e079c80f405780ae409c01480599b2e3f4202bc0291fa2001481186f9003e3fec36580570e4624cc87d8d9b1e4e016480382cf00cf04ec3da4059803e3fec00290230df21b2c7cf8057800a0c348114029800a408c1538067126600a2026d0fb063500a600f8f2b1ff5008600f8ffb000a408c1538f2c800b007c7fd80211fba00147748057005201cc7e8804d1eea01641058077254a02cc032813b200e3c9c8cf923121d501de0108fdd00e63f440028ee90052007c7fd853b11d2401a02cc04d1eea01cc7e88029000a3ba40108fdd003e3fec7f782a300ee407c02c853b200e254c3a08f9880b301cc7e880211fba3fbc151804d1eea00a402b80051dd2170c02c407780e63f440108fdd1fde0a8c0028ee9009a3dd401a802900ae150c9068059a0ea3e62026c0211fba01cc7e8802900ae0014774801f1ff601347f782a312a23e8c44d901f22d2150c02c805c809b00847ee80731fa200a40028ee9003e3fec026901f12da239c8b480770a76017203bc057113d013602b80051dd2007c2a1804c80e700a402b80051dd2007c7fd86e1006e3f3c8038073203e150c03b8f7500f2084405a80b10e6a40bc02f870510ca3d44043c4c3205501e60028ee900e6407c8248f990a8600a40108fdd1fde10041e88c7c80ef00147748073203e41247cc8543209a00a402b80211fba44dc1068fef080202cc1e88a4b172e106c1b08c7680e7001477480571f9e401c826802900423f7400f8ffb0bf601e47ba9137258a01cc81785c50bea1b542ca919b00c205246b588f5271243ec03b4079800a3ba402b8fcf200e00a40108fdd003e3fec321919e80ef134c79340739fde00847ee80051dd2015c7e790070e06413416b847d0052007c7fd8e11258a40bc2ca8d211f32353488093191aa500a602b801f1ff600a480f851d2025015e00282dd1dd100a628380291fa21b8402b8fcd200d015e00f8fa88053015c7f78507003e3fec0148059803e3fec01880211fba0a8c0028ee900ca1c248ff92a724123e647ba902f03ca05042cd8f3680af141c0028ee9003e0b7c026c7370f5a1e8c2ad40299f12401a002c01f1ff63eb40148fef00423f7400f8ffb009a001402b8f7500b23f4437082d502cd016602786d9054a0b4a02bc005009a00a47f780211fba44dc7e882db0f3e016402b813f204d016616d86dd02cd015e152801f1ff61b642fd804f004a3834708902f0b2a44642928f9d11ce23c40f081eb05ea0bec8628859108e3e6479386eb04ce052401d81230726063c0ca8373046e08e418f833d066a16e414384670b0a0f2c99d4005a0560014813873d003e3fec36880211fba1bf402680291fde013c0128e0b1c1e015c89b8fd1054a01648178595223214947ce88e711e207ac8628929108e0a2414587af04ce0c8ca5488c307bd01660108fdd00523fbc02b91371fa240ac00290270e7a007c7fd86d10dfa01643d5892911ce1f948094059876e552a02bc0211fba013400f8ffb000a409c3688f752612013c16982a51fa25204793802503e223c442c8562800b01342fd80291fde00847ee804f003e3fec012805705420a947e8913704b61e8ca7983111eea3c9c1c983b50b2e07c481785bf10ca23b4478887310b2001404280c9024628bc218837880af01340148fef00423f74027801f1ff6015c7e891371eea0b4c36a902f076a53ca02bd02b202600847ee804f003e3fec3d180291fde0b6c37e80250fba41a47938f51062e04dc02c946506e501360148fef00423f7400f8ffb203e01347e882db2026015c815807320ce362c8034073803e3fec36c86db204e1f943c6873d11d624fc3a54057a03e00a47f780211fba01347e8901305b6007c7fd879f0e6e1f9429b85eb11cd01360148fef203e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc46ca44f189c6139468f83a30ad90e66333839887e71a241f944e18cd60894341864b12ca195c083810b0b16006a26ac687044a192c32b89650b164742269cf2504a113362c1864b2ae631ec8a844c391b2557a259c50108c70364075801a88b314041824451895a353a223c17d02da4e9c8fd81c7011e0852222c81108431d8ca844239822a08e21fec48126e90fde6ac8809011a4bfc9fc861709ae13ea1f9c81b103e1dcc41943e781e6192a1f0c58b039a05d47a243259ab2395411582291bde042c19243df822239521e8c1111ea90f3e0dd81c523f50f3661b810982124c3a1dec8e32abd0ed624f94be8767412c83643af8952044c1284287874e12943348251039647ec14383a0874f04249f243a3a246161c8e8439b87364aba1d0c18924f50e6e084839a873f019490585f6873b01f4440439b8206062473d43999f4a160c1158229067a071c2809376867b443400d84e50b750c96272801a864700fc86443198b9e3ab216fc80d07960b7a189c7f700090c360b78ba285f7057c44042f788223822179c665090242ac63d84ba85cb197c0ae88872a510b7e3fb87df00090b761c2842724490b5e062915085ab223464442d3910a54a2166c0f3049a225c4ba942b2a110b2ea84881323e10b26052813c858f029410c42c589ea357a161c67911b107f603d841903f90afe23b9196857b1a24a6442bb891a2004171846d1ab90ae68478f110552421a152c4eb23110a7e46b8e0085370a6c2068411188d0a6e521840914c10a667f283d51f210a260359276850f47ec52680c284fb1b2468542638d023c948a2414f8062053a127c6710ce62dc211cc68b0cd6474411b845908a2451485f84ba846f089486f865683ff181c72841f1a16642dc3bb94a516c6513cac78ead01e6066c3ec95870ad63d54a60906d268507be2368e3483cf120412041e38272524a0eac67d0acd06c62bb93de833b06740d88a0102ca299a0d8c15b02be2bba0cecac914760574626418f874646641334167826a54420a7cd630db23e820a3c5392255049e332929e81fb11ac71a40cf892e4302066c91b1c0102de0508dbe816b11fc6d740a7a29a42e4851408b88d63902043c4570ca22072041c0e50cd61a2c0878c3a80f30394a3540779dea420c82a82a51e0d01ce7e99025054e3f7a034c2a3210d019e8479083054e4152031d0e11736410c156907880bb125c7184059a16645d2027c47d017501368c58656808b189c8b040418e8e157201ed0b72166563c9bf8eac80533e0402085be804309c4a24401f8282014c41a401180a602e441e4005800a408c00f8ffb0022147c8094011803e3fec002902300423ba40128067008a3fbc002801f004200a42a490131ff63ba40128011204636ec3fe8f511f3201340278fdd0e2e0ce4a42803d128640aa026c005003e008477480451fde3fec81187fd1f32009400890131b763d4404486b103de3c82022c005003e00847fd8ee9004a408c0268005003e01147fd80111e76408a02bcdcd228900f6025905a8043004400f8ffb000a408c3658021204e404c3c8803d0e4637c460989331262007401780311e4e43ec8628f751fa204ec18784cd27920b3c7ae902f1ad60ecc2ca8f991fde407c0a7820d1e7e3f7201ec00520461be437983991fb900866cb8fd1007a40ac99c8fdd0042001481186f9003e3fec01880110052015c8178c1d203e14e402e40578f36007c7fd80110dc6252417a8998807b007c7fd8d971fa200c4008800520461b2c379904f000a359c811401180520014811803d204e015c81580111dd2359c031401180b23f7415080052046383470882b505663fbc0088fd080c700f481380591fba00a415080052046007c7fd806300d23f441588fef0ed614e410890072026257479390eb1aca239c7a8916906724b34689805b1f3101a601e8d97204d016600280592045015e002902300ae3f7402cc2ad054e01647744057854200148118e0d1c2201a400893391fa20acc774403d854200a400f8ffb000a408c365803d1fba0ab415382ab1dd23f447f7876b006e02d41088539129e40bc80390131ea21e446ad8d6511ea3c9c87d830f23ca13541d98f74807b00a400f8ffb000a408c3658069007a01147e882b31dd21dac0319339042225748158f2720261e2c4ee403d805201a4150801f1ff6001481186cb1c1a015c969902b0de61e2c732803d1e4e15ec6cd4069800a408c7f784f10e99015e15080052046007c7fd8e0d1c220054007806900c601c47a88ee9200e0ad47f7905d00ae0c3c1818f27115a021c6cd4057a0ba09dc13d83a70d6e1ae4887829905e62aa2014c0291dd2015c039901280231b9c18893a504f2004400783af074e47e488786bd05e62aa414b4073800a408c1598fd1055a3f7415080730f1e1e4481590270106003c9d2407380e6401c0029023003e3fec0128c87126643ec8b14073800a408c15a8fef008a0acc7e882ad1fba0a8400f8ffb0d963834708807120d6020c18c902b0e323c9a02bc01f1ff6001481186cb00ae01cc8038077128e1c9203bc01f1ff600a47748025000a408c026c04d126501ce00f8ffb00523ba4002829b2045015e0148ee9000a408c00f8ffb00e6015c14d900680e7007c7fd80291dd20094002902300cf01344294057a0263fbc00f8ffb0052) (ReplayFast.packedGroup 6 0x3ffc806850d0a363fd401c8ee0849342dc8598201a89e1d449d5401d803a06f68b8818e833b1864341808d0731063e70a8116824b023408bce131ab1007600e89f481b7264cacb89c4805f00bc06d850d1ced036e80185271dbd00be7f98ff90a363b7200ec02f003a187c3478833202a15cc2bb8cd0803b00bc34190ad0b8a45c406d801d0be2162c8109009022e54243258089067e0dda08bd1710fa242b48188cb7003a408406d86830be2162c7a5802f022e065c0c782151eee085c02f80930b3217e421b914f19dd045e32380ed0636156200ed1710fa2036c01790ad09ea13fc280801d2062045c092818f832e1e2c10b821505b2524a092d02109ea02342808683079209242a890151ffa15cc2bb92f2822f40c4810831b1ffa165408b86bb0e5e40942918cc0822f03b43af855a803b13d42809171005e42b4a4d801d037a350c3ec81170fce06742b99014822f140400e81bd1a861a0c01784ff22e2045c2b2915321961fd208bd2af1cc21fd200ec02f2936089c27a808d09fe036c8b88683215a03b408b87d90bd2049435d87ab0fce1fac3979103003a36240ce857321321efc849401d803a1f442ad92730072010c031819d0ae6426484e8f871f8a427c30286d3031d06767a58cdb040225ac6eb89772be2238c86b84b8824b03b427f875f033a0492124cf2929663d4c00c901502560f4c775420199b619c44b5880e837b47443c54125a93604948aa419d8ebe03b42b2855b1d16139c36141258892115418e826b06ed045e07686830ffa17cc2c4875f0ab9036e85691711e9600bc2e2819b039206f40e381c320421f44818819d0cb2402410087330f16036c08b8f29024a02241bb42018fa240c481080ed1e5213b4092c19b033a0fac7f8820504023bac7bb8125025616641248b5c8cb313d466b419d8ae60672276c4db013e151a1e4c2292ac10c6e01c8043042902a62b38e791a3d022628381e1054202a4775805109de23f442c8089259200740cb8f76833b181463f865916d9016e62b8af902ca3312017d0ad0d1e064c41a802f109e20c47bb402f833a13d42838835215a064c34785c50e9a17ec41888531eee40241e593ed00b623d447c90fb079200bc775805124d6192c07990151e961bbc2bb8b78805f141c29f85431ffa4094017831a80b7171427684ef0dfe016c41e474d833a13d441a868f10aa4fb4a848763106240843c195ef0e9a529a0cec68f0c6642b441a81930d1e20bc8108f77033a18143058a7490ab20d4347885388720a6ca61478b8f16036c00d48358d1e20d2428c8130ad5213e48a8991130a056c4e04847a4e64e0418e44d58cd6135241dc43905363f9241ac833229e20ec14dc835053631e2420ca370c0e30aa3a0c92711c62cec2448741097120d614d8834907b00142f38f9a9077453cae8483594a6105c61e48179922104454547e586861f92401c98d0c0e27a23a6c19b0e991ff632390388fc718cc81043ff8fc62792160c40505820ffa3f2c38508091d7e3af87570d851e2e3c5801a8fc7181c4c447dd8cb6279a3eac48d23791ba637482b88fa7355c34d47bf8a46426a3dbc00129dd1ebe24b8c168f5b35648a8808c8f47138ca2c478ba34a030a2fcd073060a17e42fd87d91a451cee235873a8e67071c39940e9abe213d43a640d781ae03a23c1ca8d0ed7181c677474f838e17c403282148e9b17d43ec921301e6534a3a5c4170c0e392a3a0c46b169505a630f81688e7b4dec97292528e6706f400d47298c3e006c68693c08e4f4f9c22981c3263e5472392c5771c59005e00b800f03291c8e01a8c828db329fc3038ce2831b55142ab403180621b640c64721882e056c3a7471f89ae18842a346c78d8e29ea38dc0170a09088e111837f0575166e65e859a8de322d4235848905c6568ca5440e981d2006a130c25f04c21bc2212c6252ae506d60da8291879200320fcc15f03f107ee03d841903f502ee113842504d20e1405d92470522538ca3f4057837205bc02b471988e608d238bc62727191c2e3118d928dfb20aca7046fb8902574a278c8070d1a3b1427846f988c643d237bc0d70c8e2e8c98b81508de7208c9df46f19082233a376c4ab1d4d15ee34595c70cd608e47b1857b18750fbe26383ef1c451bae8c193ea8dd30ad477f46cf9bb21b3ca9346e78cce1c34113868d100e1de48b986dd89c6155a368c673109e34ca367c6e12a191b2e0be82168d9302cc3b646c7882e3192362c4d90aad1af640491348d7312342458b768b4f169c27442638902098a358c5a322451abe8e6938121f91ab60ad815d18b119a604692b68c9f129c410948e8c87184c2c381188c1f11fc13145eb89023522089c1132b01172e272855882ef43d4481817701b23c941d745c99e4622722e3d5172875170e32e8b088b7f1044a0045b99c7e498a2dbd581003516d689691c71d2116ce45f8eac84c719947d884bb007602f62528263017a4b9a2d5cce52299169e009858e8b3718b48104597891a42c4927457b81b24c5a2b1c489229503be077915087b312644008221216e42cc1ec88cc805309dc9af80288ac30e142128ea88a9f129c3f883f28a77089c6ac45338fe244b2163c625058d14be9d59557289d14ae3bc8e528083031402045258d16043c2b6451d8b063af228cc5890f7d145e30c83988a17)) (q (ReplayFast.packedGroup 6 0x3bac108820b00d22dfc8f380f718290c7615681290b9a1d32092c01906c61eac028868f215a0c74092808d1e9618cc81087390a950c7600c849f044e014423c808d1ab2373c264868f0c6600641b187ab0e6e01443ad93ed276502b605685f4840b10ac21884bf040a0c723dac61f015514ae250852a8d7b126c35e43918c0e33b218ec3910379008606180210639014600c834900a11bbe34186ee8e831fc47484645861244b22f3c60718fd152eaf786d1108114465148607176509fe322855684d71a14a6540ab8a96151c36f916e80a300641b187f500a2017c3d5826b00321a3c263827f01563b0430f91b5105213d434182cb0c8e13be2c480a88157017c27781670156572c01c84df2b92542213fc019098e1fd402880750f5613bc079826b09ea1a0c28385c50ace1d047ff8fd70fa63f8c13f9271079648b400240518f561fd4277868300321a3c26384c100a21b3c41444ef8d061e52028c0190982131c3fa826b0f561a3c3a08fe31052141c2e28ee109ea3ffc02884ef11fa22c428887b51fae2e643819047000a179c7c747f58c9609aa3dac4f50d06152ca5d950b24dd1e566bd83430acd14461a185108eab53f476080b28e9b2e2c3688b1a84d700641b1868f10521eac3a68019098e0d8c260826b29fa1a0c39b808d0f2a393c3aa86cf1aea35623cacfe3201a3b8414bc2b5177d09ae341873700323b04a8a9145039a4fb405982972a4e393c832900b0bca09ac5d7474d8d061eac00c808d2a6e1ed405987950e991fae99c95328f2b1a0c00c83630e6e15dc2b98e4f16c2309428b856901ee2f0c6bd8f468e9b00643d58363098e1cdc3ca8d7b0e9a2efa3dfcb8f0da22c823dac4c706c61ed22e6c5cd0da22e3a3dac7370ba60c3c3d7d1e9177d1eae1ad8018815b16243fa40358b0600d403080ac8b770ba40614035807200d42dd406180c201949bb47a98d06145a3d1c4f522551e563418568839b1a0c8a281cd23a11e2e15c8e4e8edf2f0c6f28e4f20291ba6502860715f915062a0805f236a156a26fc4df05470a8c15594e485473f241518fda860b1d7c97f406986060c3c3da9273006e157c06187330609019e033806905560ac482142b985721ba478382ad210501a603490788eb702cc711902520423bac1568a208eab393c5e191e88e9b40347f182ab1fad04c67a58f1902621d062bb8bbc83bb07747668edb03e63b8a39cc0b30aee15cc7278a6900f634647718d590733181c65f41978d060e647aa8569238a48ac03285f70e7e065c05746c3a7e217d234ad10327664dec9e846598ce61a5469946538bca44aa2f6d3f70f0d162e5c686d1163d0e46329839108cd12bea84808c837b187c69740e988e62baa00cc0190d86063a00cc1bd13aa1ce41a687390d8606f400c90ad1e96196480a85730b162d6c0748697123642cc64d95090ec632ec9d590c3092e2cda074c0190d861ce42c58e13037a11f42fd95f12af22d5c074864b038e53740e491b5095e1d6c79185ec8b171d74341835f2962162a32cd0ad0d863d2c39c875d037a00649f68dbf0e8215cc64d95090cb21d8cabc8cb90f5e430a3a0c6c3202903a60748cb88e7306f44ea86c3037a40542bb8cb28dff11f486d46c38d1e1b0c41646ef87920462361c0190d1e0284419465982da11f49f393e908aa436c8e845f98bc6159a0dec1bd13e917ce32580f3149d17b63418755253613fc2b3459d830a55d2266c7130e0e152a0dec019099a16740de417982f255ca2f4c7cb0f45167634794c71ab216744168e128b3b1a0c23e877301423a9c6cc94cb06be206422987e70eaa09cc3e583c70782061421e41bd837a13322cac68f1ce5162e3b980a10ace156c93087a8899b162c26685b916fd162e2c5834d0b2a13342ce93ed08de306c25c459da7da133446d8885214e054c32e8a91018a16542c58687003211f43ae855d06be156c2ce9273255a0c7421e936108aa070c1e394ad0e721ff22cec64b09b604548e894c527e24ee22cac58b016e00622c5c58b099a34042bb846f0cba38d4683458b8d1e4abc08a858b01da4fc491e458ba55e48f408a93f1095a20cc1f991530fda1f9c68f875f2b7d14ee2bb87948a47542419f864a8a1711142a844cda15a2c4a1e9c6850a150c6e32e8aea857b197432d8ae283c713940cbc0ed0ab503f66558c4b2b2e2bb200ecc9715c2565c6204019803a0064044c6170b061334697401d803a1a3c0468019105a045a00ec089003200741a6875d0b39022600c808d0a75006600e90ad0eba03f40f195090ee61ddc32580f31e9632dc00c8a4f17061d0473e40198fa21a3c4169031196e192c2428019032e3ddc27a90090b8a17ec2918599295e02248da855b1f06479c62e41e381fa007485681e30d1e20b480a831b13e9078e3ae86830ee6535ca9d85670a0245641a694b1090a00642ad8197108e11241af81e3057a10dc2f185ed04260f4a07ec01d0eba1a0c347822701fa13d4a8487730ede1dc441684e70386187c73685f50c8e194c362917281fb27d4856858b196e31c47a58d0719ae15cc07e458baa7e00722a8caff0c0a2bda291c5fb09ea57bc3c1867309160b346af44ed93ca565c4c944e7a7da10e414d8ff087d71dcca8443d38fa2064c21c829b10763dac7f696090b3229d218dc573193a2d942dc8af684d7) (q (ReplayFast.packedGroup 6 0x15622fbc5f7027922b69c3889d913a04f236ec66b1159138633584e08897199c087868b0bba15b43cd86dd25350546225815091d7004c00781de91d31e6c3d2915285b70b6c21f41d780de075a048c09b0122006a472cd7b0ed9235602a8f7e919f085c10980a50c51216e00f885a9193026498b438b8426028c97c4173871605cc48448c7a6c62e4a462d5492b2d230e455855c917f0294312821c917b108c1c2906f0e6250dc3838e90916f1e2c4b748af827a028c1b844d3894a134a456c4e11d3d0bf6087868b05f90bfe087868b0aba0bf62b680ab0ad1073e0868e610d1609642b681cf039615a445593332726156426d8eae80830bfc02082fc915323640e646f1910a486c11786390de106d60ac81b4914f1a24088958289c31a0c072822509c236da452c2e3039a22dc17f48a38bfe539a44fc8d90c7e5812430c227255e12b46e39153278e218244ec10b0035223e70b8d7908aa06e40df931727124e1a439c46f10e5223685f821a8d3b10cc34e481f811e006a388c385199d129e253913120fe1c4440f4839907250a2443d0b7287d146669f851885d30ba49c348798c3e55ea1c1c7df14a500361c1800c871f0e3c999912a90ef0a242b6407f94da01fc515440f881e294a439d597082a4b6a0dec48908120df497e81bc90db35ec0798d7290cf10241be82ba881b15343848546831310340c4920e8baf180c33884930fbe175c31b8dd690cb21fc0fd45d79d46069c2eb43a791c61f521d0c67122910a1e23b8ea48313056caac4103874e0a1c0818eb50742062422580dd23f63c9448447e58cde355223cc47904d2108c4ed46ad88f209a42118c228b371a3c2cd45d989d61762181c6ad159a057c57d42738606491a134c269100e11f46a982e9094e0e14113949504e609c49a78f2526d21f946ce48618e1a172242fc2ed0fe9217625a91bc90af11b460841e781c61204a8981e704760e9c3248175234a354a42ad1b72b5a06522f5c4a50bd5175e3ef85d690a71d8c1c7484f9fb231e2315c62b2041211e24c8d7c908312546be483d8ae21a6a41dd14f07a620ca0f6c48b0b7d0796237865d0ce6122c0f686971c9607940c848358a3a236240ec88504a5206e838869a83f310340fc42f795762f9c5ff848705ed20660b0815700211fd625191968fa3122c56a84b88c2312345c041ed88de1f443089405110607b469347d1a14e11bc30881f328091efeacf8ab28f6f11b454947b5891638223d5c43f1fe210665ca841923c11e5e33987968de71a1437947a387ba264a3cbc607111d1e560d089d28f17125c40095dc8edf25d422243ef87de220a3add52b16291d56518860717f51d3627a86ca8e7f285c3058b668e7b2d8c3058a128e231c44a4243998d1e2a0430583988e732a243038cea8d971a0c9be420bac12082a2d6c5ad204107960f28dda817711f405d430d82f60c32308c65d1d3902ae91580aa8beb0ee43db44f1844e13c22f7c4310d9517b62fe8d46857f126c15f42df8b8a0b7a024c023009117764048ec481d311ac07440458cca01122e6c01919f10e7e29a839e82cf017c0b3458b894621b2190c4090641152e2458d908a8b19ec2ee454185624d12297c7650c0e4d1a295c46f0b2d145e07980ce806f52ac01b870d1a1112fe244848b167512d6244848d09162cfa1f7d0b308890c7632e846f1c950c3e20b846b1c95094e4b788910a5d082e9598a6a840b181c57f41cd8912557a0dec46d0969061e34383e1030e0374068810927e2094a0c3c68707c2061c1e693f1021204920cbd5df16ad061e23f8187047504c600c8374824b42f422a80c28157471439f40958eca430a00cc01913e901ce0cd853280d31d9472340678ae245b2031c9f113424ebc4fc403789ea184427a868329561e8c83985ec803300641a4803680a3542427a87b4806f1eac03195090c960d0c07984f500320d8c0288479006e3b04856861f0f6a01d48c3809528b646d4102915100d2151426c852b245604c403383110aba191c0de894b23e101a609f8540806f1eac03195090c960d0c07984f500320d8c028806900ea551c07684db006e156c09f85450bf61f4c2bb8073177501a63d580632a12192c1a184f500320d8c02880ab0bf6185c03490150aee2eec7758ff105523f7a034c36305ea12fc71190ad1dd6559480a90091e960c3c18b80ed0aee1c0c7e98e39205207345138b1f0da6507468740638d061eac00c80690eaa018c99c8d7b0add018e1058069024a00641b187ab0e6e01442e28063041a081c8128ff11fbe3ddc7cd82ab0bdd018e00c87ab00d21d54092808d00c60d8c0cb420b80321eac0348755024a023403183630422065a034c019024a42b40288683011a145c76083630f5601a418e879504150c7600c80510f560494341808d0a2e0d8c39b842b0d2a1dba034d0ad0d06023428b8f4b1d820d8c23c806904163be434a420b9e961cdc3c582b90f7d01a67608737085640947a98eeb0d2a0c7471140638032049485680510d06201c28b8f4b094220743b1914f0f561cf476083630e6e082c03487551786018a034c0510032128423c80690991082e727874d176a162c2e686050f2e4fd434d40698032049485680510d06201c28b8f4b0942206c3f3881d0efe1d7c8a78ec106c61eac39b843107de40947a987d1063a) (ReplayFast.packedGroup 6 0x31c20eed3e317b50256345847b120608e4a9b4021812a12b470b8020816f4abc34684ad278e0d0425e93688043077404a80b7004212b49579483299e10c41ad836308fa1a341da8efb04e2522c13983bf04da1f2ca86827109be2efa136d2070dc61bfa010c021196d09a648e85ec816f02540ee868d095a02dc23b843129064ed495794cf10460dcc1da8efb04da027472f93cb05c208741c4950b2afa44a431287cc816f02540ee8021016e0c1495780f304d10c163478e8d15d21a34256847f21961e6a05bc0b7012909a64ea8bed093e32ca0eec0952bbe0254182836f151627d42e68603255e0454256835b0d1a545491e801905ea02dc23b8807044e1a3ca1d81dd084609a423c86ad0396129c45e913d1ad616a48c88cdf2a4e3b8c7e394231fed077691e92af0d1a12b4403868f1d0e3afcae68667217e18b40ee84c70b3516a62d4912286df27d404a8305016e12b41f4836f16264abc07985ad981a243424fc57710d10dbe2568477100e5282137c26f06dd0c1604a8857003202dc34682270d1e20cc8a982f70b361dfc2ee8304818332bc3008c9a812b025401080c1196d0f8616f89d0876317f457f40c1893e4ed434788290f4a0ed41d880c0812b008404a83e107ba02d457443e1812a00841f0445585be3242202cef708090f8622a8ae90d1e20b42d6801907c116b6977859a8ab701746594455893e171c589445183ce159a225c69b086b15dc58743fda2ea2c321f4d39d06e50bfe4428cf1227e3042164c22708950256010809507ba32da04ac2c9012a341c24b865d05fe430c3b28d0085ff33e4301898b0cba01745434095844e0bac04a41ff8aee39449f54095803208b404a89f91a0a2a3c4958cf10aee07fa04ac0190cba025402e82ff1811025624b89f107fe025217fc4970cba4fac02e8883110a2a1c859891d12110bae6ac808901190b2601082c905d60bfc608836319750bfe67c84970d1619744998e6921864f5448d87d912160bfc3b1856709d633b465b85ad126a108c0cd87ba85ff1a2c11381e70ada30343ae92ff03c60bfa1e6c6030bfa29da17fc08d07450bae67c89330cde4f8c4fa42c99a0e089c345829f0032303433889f5151633b430393e2853f35640f384ae806b15cc9ef4021804200d460a40439cf6114402188e9296d09162fe8c5c8287385c22a8d791c3e4e1c4644035806a06fc0a141f38d1a043ca9c41438286577c01a41438286008401a808315a5050e010803502861224087868b0ada1d8c1228c7508de19740f990c3147a17f451f42458d16043c2b4856d0e1e11bc11388ef10c1050e343846f045a12240108035024612c412282270d1e043c2b4864b27da15b427f9085011a1d8c6ac814317b6039c1b2882f05fa47142ad86b306ba38f421a8a1b07d20ae2010c0211865079e3b885dd25364fe4271953482ab031c0aa4021806a577c01041878c1620f2084d5e719e5033e3b180ce804300d40df82c9021200848568b1480430b24244803501ce11f42588227021e1a2c2b685690e1e23bc1b282fd05fe4714915878706ba156c32482eb1c7a354c37f815309d213e4010843d26c90426164803511aa0a7c0f3818707fa038ca898175079a0424a6f813c853f12245048671044e043c345856d0ad21d8c3878e0511de25d414f8b0091ab00d4164867108de165c244846f0ce2043c34595e10ada1d8c1b2835d036e07cca2f8a50859300d446a81bf821e1a2caf38d79037206fc2b488ab0ada0b2499948d5806a02d401a88d5021e54c455b87630912073446c90b31c0a2c520a1c65d09120b8c0e68e3d11b2236c45c8143110a476454880b9004e055246acad510c31224091810f11aa303c518886103e521360468e5483e7197433890c3036e38140f9884c91ab1974244824505c6073471e88d911b622e44428a91004e031c0a1815510c31d8ca984155865223541964143843e050c0aa88cd10022a3a01acc33006a31c23cdc3f3106655dc430403593ea00d4799879b0b9a122449c866f162633b42fe8914927319bc2448b13122a24b43008d01126f1d7497f8cd68f5b33bc58a8ea1181d1e6e2448ad5097212ce46d81d1910a02ee60693eb162500d601a84b303a217342588d070f3602dc05d83768967074424484b319f219bc25892ef197a1eb442bc0b706e91eb642b91cb19e11e6e6838a8b102e02dc301901b1a0112ce25883e1a7b20f8425945ad9516175c64844b3a3a20dd47aa879b09650746258868f101a20b497781d10b3500d601a8b1285ef1a3c1f88631204100d601a82f70b9a19bc237865d091224cc8a442f788de197424484b92152236c470888511ae2a4417b8cf9262639a217bc0c50962089c9f682f7095a1a1c113868f016e1eb41f988330eaa16b217bca350f5a0bda01ac46f0cba1224258868f101a19c44988e35105a452425c8e3d11b6054c4428a9102563bac01a85cd1267180c54540358bf61d5498985830d0e55cc333803492631974246888a925b1974237925492572c5c60893eb13f124a64f48ea3139d248e56a8f4b229124662b88e1a922b1974755490991fa19c44088e010ec6542465f48ff8ec647620e8c3e127b250ec0e8951c91fb182c6c244b38cd61a1c8e8855d096615a219ec667067923e64898173115523beaf185dd0ebd23b63339133237e)))) (q (q (ReplayFast.packedGroup 6 0x286124891a810f33e4039c08701420db40508073186617e4043954304023ccc00c80d101ba094c4428c0d27d627d206ec0190ce627dc80e8891110a1eb2068cf4b092a19cc4c9901d25b2225c2a88975088a1d6a050c08700e617e4619819d01421a3c06885830c320614414910b09ca39d2068c49506c2037421880d11e9612f414c836106ce11dc34788290e6e3be47f89015204a1a541668fdf075a14a41558ba885332c44324847881bb0d9c25e868f10521cdc80a90250f1e1e4481695b12051028621884a106c20b7434283672b2a034424a80a11e96037425e873705320b341f4cce7075b181466840dd886203440508f4b09420d8416e868506ce565424a84bd0e6e0a6416682ff17f60d8424a867301ba1a642b88cc285ff181466b42cd886205b4339940d0d2e03cc06e85c7115604f43f484df17110a6625e843101a202847a584a106c20d9c9da82dd02da19cc2a8940d0d2e0644079891b0336171c7aa90b71156204c09e84a7000a1fa410684df05322aaa06ec91d110a246c85b8475243608cc06285a881a305b40be93a701a203748fd8733011e084a0cecc330bf201cc79982ff033a00641668f4b075a27c4339901d112222149f58c06875b00643398131075a27dc4d995fd0eca0b8c28b864a875b04c403489f685ff30cc40387a91e96340409889f4859b3d2c067c99502622c3a039c0870bf201cc1b68c330d1e033c1f58495059a0b2e33987830596082a166d3950ce60b340798f551e961d8c34b8e47123a2c5c547836105fd0b3624a8673049a503444b865d0cb625d458193af15f9033e19284950ce6033c105864b01e6093485b891b0be633b2067d395064a3d2c24a8191033614cc1b08a8b0ce63d2c34b891d110a50746408be5227e2b72039c087186600840678072853f196c676426fa7f21572067c01918661254339952b0d06368414f80cf0fba0b3434b891b049227e2067c6830032368414f952b092a19cc80e80f7112a42dc45d891b019e1a6c4ac857317fa330c21091d880e701cc34783eb00e609bc32d859d075a1f72137c073092a19cc13782cd0d2e246c859806284df09bc96c43ada16a33c2166c67310062764165c2cd0c9509be24a8673203a04c444b83990ede1ce2067c0190ce60ffc10587830eaa03dca8482e3019d01ce03984a100320fa4263808905d6117497784a100320fa423b837304de0b2c13587f12b761de428c42cb86d2191c5898bdf01ee16b215fd575075a55a2039c4a100320fa415f84951e960b2c105864700e60642165c0190c96110c07982cb0bf6503215fc01906e61a1440382250cd643d48ee82bf0cae031458c85890caa082c323859d0e4a1f7232ac5012a12025c3bf87791a3e1cb47894647892a4b640c88795131517ce7008a8a89df026440f41ff96f6268459981ff1549110e40386470caa13ba182c5fb2bde0c1439e43eb9052063a192c685100e199c1928e5505d60f24265810b1156459a19ec35d177d021e0438cf884e7196c67040798cd601e40729382848315cc32c40a18d0a201c0b685830cce061430c910b0e9e0cf4461822b1b11021e2fc81171866008404386dd048209cc100844301410806341829f08ca1ea2050c683092a19cc2f983eb049a03cc32586ff040225dc47180a08dff33bc3028cd88be71254339892284e71a3c36e882d0ce6384c1758f4b04e6110c37f42738d1e384c17585f30fc509063398f3304e6089417594d504821bfe10587550f06192ca8482e301e6033a36ec4950ce654ec0798443049a0fae85b88d9014307346064087986617e424a81170d1e1a0c043882d0142384c14f40a1892a021c34186732032028434b95f10c9654240798763049a225c4ba93ab1971028648d90b72166080465c4087814254ec3b983eb01e6021c17590192be2503228cc7c90a311b1632e8aa488870d942e64273888601e440484af0eb24a6a120c6830cd611fc112868f298e090413986571b5620b42c4877120424a6c9fc86c50c651ace8a489150f6d1ab632e865b153d192657e860515e5167632d8ce889f7196c5b7444388fe1b72098c5770da1045e67c8c330bf204c405a84fb022e34020cec59d0339045e3478833092a19cc32485fb022e11bc75b84b90ae2236485b824d214a03cc0cd957b19ad045e3398443011a045c2a84443892a192ca8480f30ec6093444a90b7117623642214649892a19cc48a8b1289f732cc34788330c92063c2fd95792be205b427a80a50c96151c085810709f51926347883318661254574865d281a03cc3258c9d0ae24052306c65d0cb62bf22fcc02116fd014605280508a572a7c5b8824f0a55171e34193b689df1a1432584f50cae55042774131826233e22d4c153094d0f3e1c2847f02fa4e9c1e7838a89f7136c00d44bd814a10c425e864b0c3e0604083888c897b187c73544a7886211dc125824d033603cc109838b011e026422d80c3289105c633990b71d2e429412681711a5606a425341b588ea486c0638233004e06d2253c027002111e6763955728190e2611282ea857f089440382bf04d6183487a436f88da0d8e32d91e2868312fc25c43058cce135cab484fb0f924fe42ab42738d1202843b991eb0b3617e48104271957e4fac5e6426d84da30c2010c021186509b63fb8005186a1f7c60c40218042) (ReplayFast.packedGroup 6 0x5f47a58697124e238c02582b5055e40947d58fd280972e9cacf8b8680130d5c00440498456217a004c0250e220e1425186ed0bf6441c347882d1dd63fc400481850c3218941db821305e24de47fe819b2012143c6c18697123642dc1d482a9056a3f7c81282952afa1cd2004c6ed0d1e20b47f88eeb298e009438885fb220e0c7c7a580090336072417886290a0e01245d382a900960abc7ef90251fa60ce419d91ff286a3d4c81690091b463ca2024cf4b0d2e2474442891b216e4294491848d057d00267f88eeb1c260f2c2fd8393004a078434782131f360e0c23483bb077240c47e986d700460abc02482670a0e226c450862910ea232c2e2800923c610720efd1e92a4e01b40ef829d002640da1dbc5af07890ea658d90a5173d0e0e1c283f523e90cde05d89f4860b33e434787452c220ec42fe848d0cba27b44458bfa85a3274c1d693df17c900960128393059a0d2c16842ef9066166a168c02507260b3434782d1298e0bbc86c8e1305ef45c4376882c85df00942e682ab07260b341c186ed055600942e6838307260bbc16642ab87260b3415586ed07260b3415582ef8d1e39cc168c02507260d2416642ab804a0e4c166834d004a11f41c982cd05ce1284347882906920aac16885cd0032531c2918e130fe90aae3478393059a12840128829069211f417382d10b9a531c70987f505550b461c982cd06960092165d2ef140d0ab65088601141d0a7e1e686d885271dd4333868521de1f9c3f693f905de34fc3e584e30b81009654584a1053e4bbc16882930c0600941c982cd05ee32f43aa8673091611b42df85e707a60b2a14fc2d105260ab40128ad50d1e128430586070c060e4c16682f70ce6079424585bf15b62c1c57f8af5053e0f4c41683b708363fc217bc30516e50a7e56d82f70ac22aba149c29305a207941c982cd16264bbc798829f03ca2c4ca0e8a4f01e65604a3e8673091606440cd8c91070a4e442038e4b08da303217bcadb162a0f4c58342d1855a32da15fcaa713464f3c59a42b38eee5422158c2eb19f10ab6012839306ae0b3214bc60b19ad0a4e2508b7e82f3053c53640918aee15c44f040858ae229b2038c66f19f1018685c959e8097384c15a82ad05663fc47ef8fd3066e0ea2012c297004a0bdc70a806107260b3402583df0415012e1c982cd052e009417b8e1500c21a3c1ef87e2804b0a5c1c982cd00c2030c01285fb009602440bc82b080970a5c0309015004a1a441c982cd06a20d542508eeb009603cc09b83391fbe4544af795790a220aa44bd404b852e3bac01285fb00c20e4c16685070186048c7a9813d00960384158859109ae05e47fe854d0a8e006c656948100e238e2012c29700c2141c0918393059a0c7c8108025027604e42a185391e523d4c812927f2011009614b902100c212841c982cd057e164426b86171ffa009409b9150804b3bac0128507099e23c442c88e722d20d441aa81231ea604f402580e1195a02141688293204a520429b8e3920120cec932902c85a310f40ec8ff103d23e6a15fc29700c20e4c16682b1829e166a149c3511c260ac415682b31fe23f7c7e982931cc905e62c38178820b10342a687310db64bfa061c2ed020a0354061429780c20e4c16688a711a509ee3c087ed24a5053e088864a80c301841c982cd220a0b42030c393059a0b44255829725de1a3c23085fb07c6160c34284430bd220cc1a7827b2a1a131c03080b31561018623b85830bd2110c34284ab100e16441c98507057e55a426b87c90ef6494c3f68837283237a46ff8def1bba0184a36814e87c733e41f2931307c619bc301849f8aee4f7c50344618d1e20cc23082d1052e12841c982cd08ee0d3c2638387093e1a243c28e711cae328c08c856c893f12ac34786890f0a4af47389577283654343b092ff0c6202cc7a494f1134e3b8a230c393059a0b4414b92ef0d1e20cc1a78655098e11846fd82ea88c31a14255868f0c2e02cc39b82eb0f0a4af42308de91a32562c6fe8e3701e636cc0f4849e876f55a41db957485a30a5c469859109420e4c166831f031e0bdc28384d71ffa1724251828706f20a84147814f1fbe3f4c16782d109e5172667c81d9070635047cd452383b23ae41c1429787260b34323910507260b3414b864919790a5e3478393059a0a5c1a78832852f0e4c1668647257a1e14344868f09560de423b84c7052e148c316856d0ace37ec19987130b910a5e347863301661cdc7f28ee3052e405a32ac26b06761d02324c5230415191e34786470c5a32f446990208c8f0e4c166868f0a4618cc1058829204117ce0f48a1c8b6f0ce414985b68b6316149fc43c59f0216c41e245f1ab2624721d4c33107510ac615882b51fa63bac09d87e88b53428484b85d11f7514ce036913a8a5301b414e43838b8a1fdc00282b987062a3203bc2b91f5601da279d0251dd613cc8728d768a3311d432e8232893f127c4fe4517a43626d225ec205140d02b605685f0893f289c4be849f1431129e3d689f689430e4c88382cc8887160cac644218cba2822166c2cd1515041e333810b020e22ac2e5801a859b021c619802105990fae40386890cad0b365bf88410cba0b349778b12875b32342bb89d2859b0a7c42042ab969e175c5c04299a48a0c9a0cec0e722a1037664e85711969034665294d91955)) (q (ReplayFast.packedGroup 6 0x15dc4d941c7924e238c3e88009038e15840ef81d11975071e48d90b7004a00242198673003e06140c5849125d20a54125418b85a22b7203bc48716a1007e012801f00ee027e0be8e7a80ef441c04f84fb0316009400f817d08fe002421981c7169e121c03b8b310432434458e8cf880ef441c00f809f0316002410e80771661087601284330bf6024a03bc487043213ec73e8077170108661de8926809310cc23f838527a60124a9194b90035062e04f910703160d545ab418b813e441c004834f16ad05b610e82130bf6062a049c16d02fa11fc9ec866b0486036423187330125071e1c283090b15027e0e3809f038e00240efc34f03bd071e00f9107004a0cbc0e3821906f2109c1e74379855233e210cc379220e002467c85610551071e19785fb004a007c0be847f02da111c00484330cd6090c23181c70127024c10c43798bf6009400f817d0dfe1d14223869d00110cbe012801f181a074465b9497065d0ce632d8bfc849f18145b5824f0ae2452a198cb0b10f22be20b8c65d0b72122c0b840ff8b72197424586732abe38f446c88db216e2214852824d2436014c0a080cb018e05ac07f886310e10b7623a944280ef12c40ef401f981a007c16e80771e96441c4d0835516b20bdc4538b8285ef19c424686b2801b19cc34b891b04420644a0688cd00a6003200fc2dd1e9619cc34b892711c601dc00f899506aa567c575401f85ba3d2c3398697124e238c03b82f72b3e275c1a7801e85ef19cc34b892711c60d5417b959f19510bde1aa86730d2e2474442921b019646c448d90b7063e0564197809f05ed0cbe3398697060b249c471959e85ef0afc65d42dd80ee0b72176c68304a615a427a8c9e85bb27d467685fd0c0a33e40a78cd683a30d541a78008835317f467c409f86aa077a03bc12303a201dc091809f05ba0d3c0d442dd8246027c1a982f70246027c1768f4b069e0b7217bc4ab1d4e048c04f868f069e39ca176c0770ce60bb49ef85770dda3402176c0770b72048c04f82ed069e5842176cf4b279e220c03b85b90246027c1a795f10e9a32e216ecb0f162e2bac2bb81ee857f563c008944e856b0ec458342af8ce64fac9ef88830aee42dc67992e9191507fe0ff8c00850f584467c85b9076106a655b85b917d902ee34d86970aee1832004c9f5013e4bbc012809f030a0a1c0048077196e11dc21881a925f2117c15780bb2bd23242159c65d1571027e00f8009004a33b42fe860519f2027c66b427faa56339a0ffc5fd17f506a601280090d1e09fc70a83571721027e0b6809f0232192a00fc29303fe0a1c0049107072600940f08ef1056616440c289a10ce61a5c48e888513ae11dc21892f9070a26d44ca89d30a2e146424880c701960644a0681a9003e3bf2159c1ff1de20a1c004831f004a275423b8431056619cc4c98697123a221428b89b513ce1464065815902a64be41c289d309220644008940c8567441c4cf81ff83fe4bbc03b8673181a4f8c58942af8f5233e214accf9033653e20ffc29303a307fc3398f4b0d2e074448e427f886211dc1c2827f25f107fe1498287220e0a5467c8aa503fe2ccc5ac93e30de64d2a14ad10709f619bc34b891d110a2dbc5528ea116650a1e14382939e660092143c9f500ee09d62dc8b1280ef441c5bf4009804a3ccc03b8025001210c413a80250d1e531c3d4427585260a1c03b8025001210c420382752be20acc1bc42758ce617ec56a848b04ea152c46c88db033642dc4428215049a054c07990a72af61542149c025001210c4203910705290a1e0128f3300ee009400484310d1e0a1c30c82f720410a1e143867300ee009400484270862101c7a58697124e238c13a89cb092250340798e4d06f10a1e03b8025001210c41498f33050d0a4e012868f030a1864810882d052620ca143c025001210c48838407050e19c415781df16b50abe88386c50882236c44281df057d0a56551865d05290a1e3568697124e238c220828680ef0094004843119f2109c203910703be01dc5bf42959546267c5ab8a0d16610a1e5958753133501de03b818198f253dc65c40778882236485b92e91921012e0d7854a80131a3c02582af177e0094004821d02fa0604866821b009640847758ff100ee0a1c15a8294850f128c0e4828706090abeac4882c85531d1486885fd29ee31fa13fc3852a4601249d4404b804a002410e8181219a086c25581df08ee012c3c292bd2c160fe41a2845b05da1ccca0d827ba1fe51520efc68f0dda39ca025c025070a548c403804927520c2495e40098552002488380250096061430c862504261cdc0ef8bbe80971a3c004804b08ee12742648829172200941549107177e09fc342827b0c3e1b3c14e87370662071c8f482132a0217d213fc02505ba0604157924b1f56376419d9437124a506c13f90ee855f47a4a93944d07560ceca0d82ae85bb084c0ef88eb1db1012e15480090bf6441c3478833220a012a154c025070a548c25180090d1e0de423b88bd09922e44414804905ba4ea410983c313b6554c7c082a90c4a1f249bc877b005e2ebca9383f9055f443c32890ee85530e1423b955309460c249b29131065e1b0435e833b0ca21ee2004c5fb220e1bb41ab800900970094347882d1dd63fc4591804b04262efc15482b51fbe0a562999024809719cc01281850302) (q (ReplayFast.packedGroup 6 0x10da049c57b181a024c68381dd27d6220c8598ea32a5a32420eecd072a5a17140a383128127024c0df89b28307543c0c184e52b5226720e8c9d7030a274a049c1bf13ee024c0df899303a2087c0df8ea312de1e2c88389bc83a354b44e841b98aee19742378e3483570024568417d891224520a8c60119a1044e2cb8bf881c33a8c6484057ab8e015c0dc8113262d015e25483af228a05bc02b864d02a1027e2bd809f02fa03847608ca681c306fc070809f02fa279467c8aff17f619bc9f181b104fe58420bed107013e06fc4f28bfb15fe19748548c2a81b751cc63f409f813e3b0465b80db08de441c0109597110a236c7af8c3281b7027c7608ae9037e027c76080e1220e00844c9868f0a9e05f42598440813f002406d809f19f219bc2fe85ed27c62474442959717b1027e07084ad0d1a06fc0d59145217a33e40cd80f30bda246c4858dd30fb2027c6e341ab95d2036c0048cf90cde17f42f6891d110a06acacb81dc835733e42f6892711c6247444280db035600842358f5f04e106ae67c85ed124e238c0d5844128e605f20d5ccf90bda249c47180091566557c24394731589036e0df89eb0bda2474442800901b503860d581d10cba03847609107004211cc0ef81ff0ce208745f48c1f27d64f7c24b88830ae642cc2228c96843b19c432e848d12622f247af88d9243e42cc2b9844517e507fe0ff8caa81c307440d580e1043a33e4a96822d05be2f82116d3eb110642cc7518c7e843b338c5ff866f0e8a4f8a070d1070042074410f81ab037e26ec4f580e1135d07fe5ff90a91859077e0d581bf13c9074657f81ab837e06ac0e881df0ce2024cacb8883110a42cc48e85ed12b2441c67c8ec103fe111424b8c2083ff3b04af841df8012071c442891d0bda33e47608cb883a306ac883802102ca07442468e3c83a30084acb888511b611bc7af8c34838f565c4e48ea117b906aea9681ab038e3b0457441c78cb62c5433882b50d2e246c8598cf91d462b6a0d5c68b2196441c01081ab0c7e19043388abb15be06f456141aba20e00840d7846b037e12e446d888511b242cc0e38cf90cb606ac28584a6838f196c33785fd035506be244848d158506ae2359148830b3a8c857873a82fb102456d416d828e2c52070d52d13d2273c45b89288137038404d813c828f1f7c56d409f962616b44fa4093a20e0082030c2290b0e0faa00fc8151e45003624a81910356503407c8801001a4f52004c01f072600242fc401f80c2007c724802480c30e4c0048087028e01846198025003e06146068093084e024c3008cd71626027c163891322a1024e65b80931921051e012801f1c920da400f80251c920e4c00480870cde1a5c49388e3123a22146198495032206aca0680fb01f2018400f8591004a07840a381cd15d246c4717921a828f0e4c01281e1156e3b2c1198e2f046901861c9800918661254012801f030a021c2e28021047e11dc21880610bf60da40a3816d042e028c04783871e9a4be20a3c01f072600940048087186608fc6068b13013f07444fa4061804a007c11f8369004a10c423b801f001230cc24a81850322066c03088bf02da0e2c0468099011e114c22d845d1ade580a030c00918664b644fa401f872600940048021003e01847998aa280c3018400f8025013e2c4a030c06107260024043866f186605f40e3814682fb0ce480c8e3b0fb9051e1c980091866021c030866f0d2e4b6449389d511c607344d94061803e0e4c00480870b8a0094218814700c217ec15a86010bfa05f47358cc080c3051c1c9802503fe00246198495003e021c2e2868f281a0644079819b035e01840be8adb0d1e11dc77c912d1cae0d9c1b68d7b10a220a20a3c393004a07fc00f8009010e077c0a341ffa92e3d2a0efc5c51e660ad20a3c393004a10c40048c33092a007c04385c50d1e503496c819101e6264c0cd817d21a617bc0b681470c51007e1c9800900422dfc1c98009010e007c0e3c5fd19d9007e6068393001230cc24a801f0cba021c2e280250d1e39a40c8891d033622148d8815300c239a449388e3039a32da006c7db0019024e97490b90399018621888ce803f0e4c00480870cde1714010806121a2007c0e340618cba0e4c00480870b8a00846198025092a01841c2842701260744afd8e6903222474493819b110a238c8d881cd02a6275423b864483a31bac9a040938cba0742030c4950cba1714030809303be57ec0c881af13a1077e2e281df03fd024e2e2809283ff1974116828725b1077e32e85c525b254ac15441d18b8a07fc96c89b2838f0e4c00480211661024e04982af13a1024e32e85c50d1e06bc0c882af13d9018624a85c503fe4b640c881af13590026883800916fd007e9f1899e80130e4c012801f1c920c7c0048c0d0b22078407f8b12801300241aa8cb680930184125400980120d4c0048025003e06140e3804903a230340498cf91922018497441d1804a08fc65b4093804a10cc30c8092809311fc21980490002276a0e3c393004a002421982a10ce6007c0f0868f038e07442588833298e34747f881df0f5233e410e83cb070a128c147858b07f63f7c95a915b201107460e3867303a108761b486730d320eb49748891110a27d49f5843483a3002400f80250d1e074418d94c71a3a1a5c10cc7a90181077e1598699180e) (ReplayFast.packedGroup 6 0x20e4051842d1db502e6006808b003a05ac05bc48b0b2202e432e80bf08d602dc25c869b11b215c485b90b3214a066c07e81c10ae21a242b68d83014a135c3128171a5fe575c2a640fda75e2afa05fc591017219740d5401d8116003400e8093017e11ac07e892702e2238c7af8b2681fb024c10a82f71cd203f44038e5516e905c6049892711c6058e0e68b3a811700340b1817101161974586408b82e2197455b81710cba06ac245955f060a236434d90b70ae242940cd808b114e0702045c48b2abe236485b90a5033615c485980c31baa4eac3ec87630ada3d54309856b0116070e31281de81172bc404581c283bf55cc27c910c838753048368ad683830cc457c808b014a135c312915115be151c0dac4f911f105c62c880b882d7077c0048acf05ba2f5a05cc6730d2e249c471891d110a122c0c88a4f03c2077c02980090f7e429c5488027028205ac05c92a882c7024c362809305ee055645380fd81262e0a02dc2d71521007632e8214801b003407e801d1b4e328402d864b192d016e28395f0803b03f4006801d01ba18142fe805b00120554acb88852a760bb46574155836a310207ec00d1952003406e8673057a03f206ec09316ad007600680931952055430285fd02c605c433982bd00120074442891d0d3232bc32580dc803b0074acb81b58c9631120b8cb530c962d520b1cae10c962b920aac2bd16ae329c33980fd8d2e2474442800915d2565c62340fba16e42cc038c3192b1d016e574800d80e200346068b1300b651140aa80fd06b230ac063c16308de19742458673039a552446c8e3d046a42dc859816102ae031c852824d101e173c07d82912571058e110886702b31cec0b888d881fb0554a9d8cee80b72c4c0048c5d0f12122c3398123288a181402d81cd11b23adc71e857d216e05640b18901214a0934029926880b70d64619404b8812012a006c071001a03f402d81b502aa2ff20dac07101fa06d4237865d2b3e236c4428235018a229c45741b580e203f4006805b02aa11bc24586730442048c0da8ceb1002070410e8c28838311bc32e848b0ce60c7cacf88d911b642dc44290a5049a08cc40c8234836b01c407e800d00b60554237865d091619cc091959f11b2236c71e90b7110a05840ab90a5049a08d4008859719e1055624581651c79016e0aa800900b62f4c2fe860517aa192c5e8405b82aa19743398009060a1a6402d81b518b615c4626864b048a31620dac12303c217f430281c10bfa11bc32e848b0ce60884acf818311b2236c46f88e31c7a0b8c85b88b9110a212c2cc815902c6164c852824d00a603e4344856d0ec60ca40da884507b60a141eb87b3107e201435a8749114a1b343c9405b88de19cc0f0800900b6318462d859701fd016e339815508de122c09180090bfa18140e181831c7a165c02d864b18d1070e30285fd00120706628864b18c5060e237865d091619ccacf88d911b638f485b888502b2058c852824d002208d20aac46f0cba122c339831d03221a5c203819b123a2214981823281fb01c458080fd0bfa181457b864b161103f604981ff038101c6049800900e20554a9d80fd043e11bc10b8b81100219c42468183165e070c59c821d839a0b8c46c88db1c7a233485988b5072e204442980408387561c34190d08307123433895970bfa220c85988110ec63d545b94155812654ec10e818280e3048c0498071045a11ac12180fd043e093c344856d0ec6070c5978b39039a0b8c24488d911b638f445c86f102c2055c0aa424f896a38f40b28b6b0a562ce2121c093045a11ac35688a701fa090c5b8848d049e2d7432590d08487024cacb85fd0c0a221446d9489091a1ae43258b6681fb2a7c2fe860501f908b60048217968a17f43028b470c962d0a038c093017e01c410a82171cd21a6c0e18b6b16d215c43258b5c8387059471e8489167903f654e864b154101c604988a70d5a070c03882f716e101c6acb8885123a34ec5c0400d801a0af42fd809316ae19cc34b891d110a01c41168009189101c6574800d8bf603f40ff800d01fa54ec04986ad0bf6085410b8e690d2e1a6c12180711661090e5b58b690ae2187c5ae4071ab2e221446d873b039a01c45a795ab167503f62fd80fd091619cc0498915038103f604980bf80122d22006c5fb0126002405f82bd16b61a5c48d891d110a03f40068ae9045b565c654400da16642dc15e812300122d046218ac7179e4eaca27958f0a32486c23a87630282058c0088f5505c631141ec800c817f17ec05f81ff043902de49388e3016d087604986ad042a2e0473e8217923a2214acb8b6c842b024c55141ff9e96077e23591e283870bdc55340bf8bf6024c0e0865d08de478c00480be838300245658ab306de2a5a0c1c0090d5a02fe17b8b4c816f11ac31e409f818a1c62023c04726aa00ba049c0bf0126089c346809f0bba561478a84ad100e0024a41866707d61d0c05b84c508cd02fe04f857b044e0bac04f8667012612b43468807037e089c004868f2b0a13c41f585dd0b0e120c0ef83f3038620cc8a9877f0dce15643fc80bf0382473c0c141c3900e54ec0e185570fde4fe20efc6672b0a1894665837483bb157c88541c3aaee1fec77640938126070c7608cf88387027c0498cf90c32160c0e1845900124fa408a910d27da085410b8727013a))))) (q (q (q (ReplayFast.packedGroup 6 0x31c4038c6731e962c4c67693e12b2d003665b8c0d016e19cc24580792b3e236485b824d01e611b46c7800d0d1e54ec7398c32801b02dc0068225001201e403882eb0012003405b807900e219cc245959f11b242dc12680f311c2235c859846d1b1e022caaa8e048117022c32586fe811747244ac8ceb1c9a30b2038c6730916567c46c90b7049a03cc47088d7216611b46c78cf9011605fc68380711c0a472434d87630ae6184c2128c2703e23342045d59f11c2235c2f688d9216e4ba4339848b049a03cc852819b11be22cc859846d1b1e022c0388dd51c0a472434d8c5d1856339c63f87d90ec604a41a9906d17660a0412e8415056d022e2f68cee80f327d400680119b5e113473d816f2b8e03947379387115a343403c400d996e02dc00886730116003205bc09316fd022e079848b049a014e85b88d91d8501060dd81728023003407982150ce6122c12690b711b2567c55b400d802200345f6403792de224448e80710d2d00360498011008254ec5ad80370cba2d5c00693cf27c64f7c44188850ae642dc85982ed19f201c465c400d801a00444ea404180222fb401b8011001a010433989d5036232ca020c01101b900de5748011806e00442dc809300120104a9d8053166a12342dc8009165211bc32e8e351c7a12e42b9816511b62cb4597888500b5014e2dc865d1116283449884b5169a0d4c20a8b248083024c02085b9166101062dc865d01924f3c4458a0d11122214243840710d624745bc81b10aee472433781330bf633e403a821b03922d3a008c041006e003402989b52a7611bc32e8009011600444fc408baa76272424591e30972236485b90b3049242946ea86830b9e27aa029c00d006e010402986890ada1e141ba40538012014c4db89ab136219cc23785970916197471e84b902c2055c46c88db00b23d92029c1e10012014c0458011891619cc237865d23c638f425c80c70021022e245865d13e6567c46d8eb71c7a22142b881651522278c16b89e880a719cc23789c91386165c0c180fe8083024c006899e806f2adc10a80370966567a01bc993001b003465b401d81f21da43b3838104c1003600e953b003a003401b80530082022c05284d70c4a454497f872b0a8e03549fc85850385022e100846f0cba30cc04591e306d602dc06580c71805032e0048c66816f19cc30080b70196031c20a8b848197002462a408b840219cc67d817d0c023362020c01d001a00dc0298201012612d43338b15157e2c1c0048ab7100219cc110846d05c6073446c88db216e42cc46688b5214a09349d58dd5028a1ec402081ad01f21da43b3826115a1014e0498037096a00740068215011608041788b731676014c5b1408b814a135c312840d1c7a054c97f85b12ae5014e300817c806f0d6400ec0370116007400680530d120c942b681130181014e2fd8163011a086201bc08b006e007409180530282032c65a41418ce6197434b891d110a00245e78bc50e324f6c24a8027281a064407c885a819700dc33980530cba1a5c48e8885001a199c90d80c50196157473c88f30ec1032e091803700a6032c00e8cb8819719cc32e869700d2032a089c0a509ae189497f87990a99022e0458037003a003445385fb0d1e20bc0c78cb10c02060464e80a509ae151c0da91508117229c04540cb923642dcac7891d110a197428c921b0196044a045c01d006e014c32e86730d2e2474442891b063e048c004814101162f3a0a0c91d110a246c85b865d063e048c28c921b004e32e4ac7811382820162045c71927b605840ab8bf100b342dc15f4053803a2ba201bc09316ae007601b8c07001a0074029808b006e2c340048059100e11bc1108009022639546178c63039a236c37880c522a202fa089c5fb0d1215b4089815080b317ec333815902e206f402c84d701aa15620dec159109a05c66178c63018e33da0acc5fb0c0231ac0ac8163814a135c8a892ff0a8e0354055861303bd056666a80c7184900de0458053003a003458981590bf600dc0b1816b02e2300c40385830d0a0164115912282e30c945fa4163806e17ec30086890ada2fdc089c0a509ae05c201bc46f0ce617ec0b18113006e30142cb8bca822711bc339811302d715c475b416388de19cc2fd86010226029426b854722a213e406a88ab0b0e077a089c113178d0566006805316261974acf88db110a2a440628eb70ae205568a88cd681fb0d445dd40b788de02da05fc15119e502e60048c6a816f152c2e788c681170c7c029801d001a0784347808b016e229c417818f180607842fd80b7001218045ed8c1102b22fdc05284d722a2151c0da8be4816f197424586730b22048c07f959f1c7a004646c88db02c2055c85b8885214a09340088a908117014c00e800d156e17ecacf88d9216e42cc85288a7162e14746ea85cf1611016605284d72aea151c27e910c80a70034049805316f2024c10a8b310cba0164344856d11da0314548888511b6058a02cc4b52abe236459e80591705014e0498b79001a024c10a808b00a612340aa408b81262cc2029c65d2abe236c4428a91018a229c5c181ef22a215c45b2401d801a048c0f080090cce022c00e82210ce6122c05b80b90c72197455e8ab5159e0b8c0de846d2abe322c46c88db216e233445a90a5049a0dfc02980f90082097c12e8395177e) (ReplayFast.packedGroup 6 0x59467c92bd0f0a56ac3ec950902d21cf47d38aa282d319cc2d5818a82cb0494030866f1d62180c34d891b216e242c55281a3243a03cc34492bd0f0a1f642ec856e82ab0d240304125824a054685680d6824b01841a48151142a054409286731312127c518415180c2044e1a4800c80c305440f080b918e201840a8815502260f749d88885123a056c239865d16fe19cc0638e01052e33b40448cf880c305447588155272a2b041ee86030cde2a9424a8841034638ac31b8f4b11261a240308849020e1754275856882ab05440aa809513ea0084a95816519f22c4c9d88885123a34042bb869b052e181c0448cec82cb05440aa809500423ac458941638c060ac20aac1512a5634044fa857716fe30cc33986d11c5a396c32d80c500fa055467641179d62045a0a8ca8b18660544a9580d70042520c1ad94cf02c605642bb9015177e3244263948682c7322c5dd94870506388a0a8ca8b01ae42b461980d702b2000c00c8cf902a215dca958163019f2a940678d331c5a3d2c85b80c522a2246c6c38af682c719740988b7e82b3000c4fa4151aa563402092d52b1509035e0068a8a802b05440b7830d024a005406b41518df652fc229848104761bdc25d41258d1605ec0b7830d23a204920a1c8850e3105068f29359047904160828cb8826732d474d8c6c825f03e4010846b082e04bc7588603017e19bc0d791bd1c96238432d88d71c3615c429282fd0ec606dc58192ff15f104beaef80bf01f200847588b111d32578464540f9800600d40108a450696002201ad5df07260f7405f85c5000600d205fc0bf01f204a60698c70822f2a8c4208abe82133ac408b86030cde1a5c49388e31d62211c3ea8a9a81f30db465b80bf01f204a40218108825303e405f81291d622a9474d952b15d504a60f980f8822f2bb474d8aa681f302fc75880f902274e5458940f9872602fc347882d01f1042674d8b7e81f3000c1b587aa81c7180c3378697124e0e9c57440dfa2a229b205fc003151501ce3d0852480b717f4034403d88d6165a01ac68f2bc220c421c829b05724242013d0b7216600f4a27886d2755000e006834b001a0d8465b80351866125433980e30cba000c091846f097238f446c88db216e2214852824d152203e4013885a806b00341b0800d006a019c59d80e316ae122402d8393010e01cc3378915033a434202dc00d006a019c59d8b570912038c237865d017e0d0471e88db02ca221402d8b6c80cf223c06f8142806b335c006834b001a0d8465b80e3006a04bc0b58d00806b04bc071800d00ce0e4c08b8035025219bc5ab84bf1229019e0338197025e019c071865d08de577c5bc8b3b169212fc2b885631c7a19bc0b28b73064a2db205fc0351691019e66b8113001a0d8409780e300ce32e468185711d6e06fc5c04067825e038c32e8109017e30840338cb2817f19c4046865d08de04cc619859723c602fc3d483e882672de45ab859716750426338812f01c6003401a8473026657840a08597191606140844141abce09b2099c67101c619746108cb30d26579c060412f86ca0032094c601010e2d22071cb13001a038c240823b02de1bec9c780b71139044e1a5800c820b171442740478d16011a07fc65f29d503661058a8280c3199c03040738b8a01ca06ac10b0b8d000e17a800281a7078415540b987260b32043c393010d02de06982e881531a240544047844e0e8a01ac34b004100a631284d727b61c640a980c5006a4eb437181dc801b3034001c0b701b211d432e805100060034004802925fe1d6401a8153018e08cc441952b040233e407d8d06806b18949d695730b0a1f3a014c029016e03643398d01036227d2014c00d00a2000c1b680a50c4a0d9c26b8104800702dc3398051001a023400180d90052277c0d893eb27c6220c01a952b19b203ec06a40358f5202fa014c0b70ce6036401a89f5000700341b6800d06ce011c66880470e6e00340288009017200a45dd808d04ba000c7e94029a3ca4d6401440478e6e036466b80b70cba19cc02880090ae21a6448e888524361464062815318e203fc014cf1704ee09e47ae8029008e003c35b942681b30034028823f1625000e26391e90f52000a06ac20119f102b64cb81b11529024e5c08671133e06c4551405180a2303203cc47300f101460288cec80e315dc6734051801a01c408980d500a211ec30f866b2b8e43d425d80d902de3434399813308c610ac27e8169099a54ac34180ac80a30144038811301aa00340498b7f066e220ca95874d1a0d0356089800d012633e406a85fd0cb62dfc96c8128822702dc089807101aa0504680800d0ce6196c2bb8699124221ac87a80c507ce04ba0a0cd010012003408980b701aa33e42fe865b25b231c40a08145869e30ca0a0c00d08f60024aec857727e62efa099d5c721ea03643944113816e19cc06a8b1303623402038ccd701aa0034038865b0c0a02dc120811302530d5c6194113801a11ec0048c71186634041a795d90e6e03fe5df80dd84ba1c747e440d580a227d2038c2ff19ae035432d85731036085403881aa81ab01440498009132611d44cf89c500f3196c0b280c680a300341b68ced01aa01e4006860500a2335a06ac079035233b2028c36700a1032e0048c70818f19cc2f88696811757941094079801a4e54049800916fe)) (q (ReplayFast.packedGroup 6 0x33c1758c68819f014407282250086217447088d705d6010c67b9151030e3332056c051000602e402180ad014e31d4339804310ba238446b8e0119e1029e001817080c703949ca80030086018c05680cf148e31bc053857122a2315a067c4950006010c74d846b151212e48a888e114de235c300883c815b4e540434063808602b40678c6100c6291a067c043079a3a6c235836314ed02b60218a651956018e32d884080a32dfc61980cf015a018c3398051092a34cc44b897502fa20443b1818f19f20fdc7aa9503045601ac090418f831e033c69990b71236067469e8a8a833b02b4589417d9a662244442804302fa1734495417d9a6642dc48d8d871a662244442804302fa24aa067c9bd015a063c05c80cf1de2262c4ca89c7108206469d8881d19f1063e61989f5001a173403180511a6642dc48d8d87126e00320bec04319b61d7497f40378ce600da056cc33044a018c05682b082e3010c54640ada15a00244fa8c711a660564a7b90b71236361c449884910fe225445d800d01ee12543398a8b0c0621040d186370baa07ec0568c0c82b3010c68340ad85c60a62043c0431971018e619806302b23d2c69992d91122225c4ba8ced110a125433985fd010e173467c800d012617f42e6800d0086071c7e5406398660564067849900c6003405640639e96018c2e6415982b230ca050ce010d0602820acc15902fa33b40b88d33112e25d485b891b093219cc2f68959012633e20becc33008634cc85b891b02e233bc33980430f0625620acc051019e05c424c94d5015b02b44f584990fba0ffc23c40ad801a1f746be898a812711141054063892a53dc33989d11aa2035c4c981911bae27140cd87d9225a24544ea405180a22de40c7867102fa1734031805102b2024c0568b268127010c02e865d01262a4a0acc17d031605620c7c17d0b9a00340ac806300a2010c5bb8b35071215dc0218aa70cba206c044873e82fb05640318051031e05f459d85c50aee45d429d89750e8e235c34d860325fe0ab20bec18f02b2018c028817d16761b1402e418f80a202420acc06300a2024427d805d186504c62358f5e8123010c5c04063933e014668080511866021c4fa8d33216a04c42bb90b70cba196c48d809080a330cc031805102ab42d468040ef84560482028c0631a6642dc48d8891116a010c0aa8c6f00a2197432d8b1119d605f454488fd19aa03bc97f915118161d1c0628471060101466998891110a010c96c86d10ae63354028808922a233dc06286030e322a240be8b1080a3010c675873900a217f42e6415580c634cc85b891b026215dc32e865b0d3602442e6800d02aa05640c5c225056105660218a0b161623f40448af882ab010c3c140918d36010c3018091151e010c0be8b148123010c53b81711605018e4de89c5019e018c4f58155012227ba0aacef107121f72048c673092a493c4ba8897049a03cc2e689eb008601a40488f5505d656c47a740918bf603cc2e6800d13d60b144ec4063819e010c4f880630eca25bc4ba94a7110a235c0d185ed1316279c00691111de226548b6871905ae0242067c04313ed0186235925480870184021818f0012033c1a68020819f2dfc067818f001242b413a8154819f063c0ac8024814f122c8ce4061814e01842ca40a78086033c00180b900422d24021818b019e000c05c819700c21a3c41981e50ce6010c0538ad101ca19ac73c8e59187d065e0018a44819f033c069818f808631c2067c04300422dfc0218c33031600840c790ad019e27bc2dc8b0e819f17344fa85b90aee033a0c7c673001200345168e3b12fd062e02180610316000c05c8c468317010c010806116ae062c32e8c3300c2063c0988cb2831f01844ea418b80c22ba402180610526311a0c1c5fd00f105fe55289a1125a2dea0bed111001905ce2708e7a802b00540064171a15a00320b2c08915e9035e4f284ed01972214134404382e22dfc06580d702ca018465b846b082e05c45bf8043091212dc46e887f02e60e6c91e93ed19da066c648860703f105ce0308cb708d6035c20b8489096e238446b816502e22dfc021880713ea23f426a8cd68087010c065d5851865010e0308cb719f2180c0f0804313ea406c680866f100e12247af8e4b11c2196c46b8ced1b0e032c66b417181ae018465b846b0d1e19cc74d81ed19f2153c6484077891601da021c0610d1e0e6c02182ee82d72fec57f8a0d13c9059606b80610d1e05541b48b131d62378467c8489090e30cc41d8c9081af035c5458003003233e40aa816513ea05a4a258c3282d311ac7af88e111ae17b46c38ced19ae44442358f5f11b622141c9836900522c4a0b2c15508d6000c00c8cf90cde27d45bf85b91626059432d911119d905966c78c33091649541a68d0082ab018465b4125a032444418d40cb92ca011ca9d406180c2229c0aa80cb024a441c030412582aa05a467c812502ca2dfc112880702d632443cb8d5919d905aead5806082d305a44fa8577024a180c34d891f10fe2dfc092860300c2068c0fd834f177d05a60b2812500c254ac4f7816919f22de433992bd2b561f642d58c8a82d319ac11280612a5605a43f288fd0b3a334c8a8878507d603ac3214169aa562de40d1860300c2247c43f834f03f62eea0b2d52b02ca34042bb89f482cb04940f080612a56) (q (ReplayFast.packedGroup 6 0x238c40887d50ec602142ee8083014315b42b3805b27f213dc046804701d6172a02dc55725fe139402d408582b219c424b891b216620443b1801d0042005449388e30faa1a2c0f082270d1e0214a6a856d023602b467c8a5d014102b62b3866b095e0f2427f865708c6162413740a182b219c424b891b216620443b18015003a1a2c2b384eb0ada03cc010892711c61f543b38769101e247c43f891d120a242c45c80691d321f6c80c8ca917de057c49a85a105c607f40d287c3064e1ad4043c8b1051502160ac891b216600740108015124e238c3ea8083a2ea32d2034c01d00d20f744fa406980d200540ac84970ce200740108083010a149416487631c0a25bc4ba8977110a235c47193b11c021f545714085810600540ac84970ce2007401082271de2021c67c82eb13ae02146f08204810f3ac44ca4083803a020c4fa408593ae1f741874069802a056424b801d004201a432e93b11bc2220c859917519660f744f74069803a01a404a87a280d30074113806905d602145838069010a00740218993025e2ba2042c015003a089c17581590042020c67c8e9906ea007404185eb13a101a6021868f106200540f08159092e0074010839300d2021427380d0810b00540ac801d0042010c4c980e3025e0af2034c01502b2125c338801d0042020c020c9e50cb603344ea401595160104006801d1d8201a400a81592a5a0ed404281230b9a010c16f87f7000a051c32e805d191603b4acc4085803a0104006952d00d2048c2e68ec1002a0564010804305be1fdc002814700a231fa034c041003a0f744c48041003a0f740ac800d2a5a0f842e64041808201a4042801d004204c446d888502b219c400a84971412197490f87192b2e15cc06280df14e90216531806980820054091800d0b9a00740108169024600342e6801d0d1605640108227010a1d74575805100d232a2042c00d024a156a020c0150082056424b8671003a0084531846b0b2e262c01a85250ec638140db896f081222140428a090592565c539408594f24fb4528406983ce4bfc0f1953100b70234023404182b2000c00685cd003a1a2c3388021044e01a4235859713de016c3ae81e303a2079c02094e880d3000c4ea405b8006003406b85cc802b007400a8a8a80a3032cacb401d803a2cec00e8051000602e45a48051003a016c04281330d8a00745b9805b022e01a202dc051000602e400e8b49010a016c00e80510266021c05f8b74810f19c4043846b0b2e2de2043d39516b10216034805b003a014400180b9010a2a945a586712762221448e8e0116dd0216034805b003a014400180b916964e5424b867109f62d640668b6e80d30144001801d1425016e048801d803a30ca01bc04319dd007602880030172007404380ad006e016c04280bf014201a463340a1817e0642042c0bf000629f4034d1f305d60234114810680b7014400e8087015a00dc00180b900b6000c05f867300d2319c0508c5e80d3197423993b102b6031c44282531979016e05f8003030500de02d8069006e197400180b9010a483c6338c6d23e645b42b88c54810b220c44290b304a64ebc67a4069806e19740018a7d150e47cc042916c806f197442080030172290c32e8037110a17140018719018a45441f8865d108201a4542405b8cba000c05c805b030604841298885241e317c0678c6c830729f453a8a452b6e094a090c65d0606048462c80cf18c5048632e84732762031c441860721664ebc66e405b8cba000c42081211482016c51e41218cba2104001818314e502b604380510cba000c05c8043015a04845478c7519fa11cc0ad80c701124b0a090c0030172010c0538c7519e2181c03c40ad8cba000c02188411519021e00e8051010e02b405f817d000602fc50486731602028458440ad810e00740288121015a05f6584813385d608a42328107820e3952056c0ad2736225c4ba83fc824302b45808f4b019e2c3a068cb050a5e2bea056c0031411021e00e806380862c5200ec051000602e40318087015a08940728121272a02fc068866b092a19cc11094d50aba0bac6018f710e8e319c45284170a9606dcab682230576067c00e4121817e000c1fb8a7c81a30fdc65840ad80a2018c04380ad000602e409080d10cd6039411286730aba0bac8a88747026611ac2cb8cf48267318c62785711b9502b611280ad05d64e5465840ad815a03469ca80030172068ca53876502650336235874a810f19cc24a806300a2021c00180b9019a03440be804329aa1a0c12488d9039a21745ed417d80a202fc00180b929aa3dc467082730e96319a068c003010e033405f8a7d29aa1a0c51982491151033605f9395015a32c43398683195209240664087a72a19cc00180b9010e0344090817d030e31b400180b922ea25d446b8e0118bd061e24a867308d6105c0db95572ad905f60be8c5918c6196c067417d8ce611ac20b85971e3e380466e41218ce6000c543803d032d03469ca80ad196a32a480c80cf8c0e01a2056d3950006298a043c003010e02b44238e9b0346196ca53876518b502b600180ad08d62912056c6730b2e29c432d903c810f1714021868f14ba021c423939b0cb6225c4ba80d0810f297c52c865b00d1018e02882250086018c05f80ad07ee33f2031c051272a089400180b90086018c0568087014e) (ReplayFast.packedGroup 6 0x246c48e88850e324f6c0b0815700b24ec40018a13006a411452d86c7228d0146038808300a1024e0018017002a27ec01a91bb1405020e1aa801480a3020c028813300e10146049803d002e170c0288ae48127024c03880830cce00f400a80170142073c00b80430d8a0422050ce9b0636211a049c03d00e2000c00b84210125020e01e867100e2000c00b8f4b00a2020c34b409b893211e203cc003008100f6038801500d2197401e86670136029a01ec06908e619740388003002a010c01e807902b6031c048904519f9026e9d88885123a1a5c0998043039e0bc203cc003008629dc53f8079208a285a038c09b015a02ec33880710cba1a5c48e8885276202fc05080b9131102fe338865d0d2e247444293b114c6295420491468177026c05680690cba00540218a8f192a0624a0e819b04b22e0a056c021015a39a448d90b301c2003400a8349015a0084734892711c6010c649873b197102b60348021002e0b7c56e409b813602b403840b9a7c628c2056c65d002a02b43388697123a22149d88a8a815b11cc32e8043151e3ac40ad8cf9018e074c5c140a18692005204dc03702b201c43388cb7091a2452049c05113fd021600b8ae88107005c05089fe80e3005c5894069802e018a028c48d08d60e82020c017140d00f60218eb100a229da01bc1130029005e00b812902a1005e00a8017006e2dfa00bd4a5044a005c175806902a201043ea88e111ae005402184b1082e005c01e868f105e01c4072803722a22dec5ba891916c9010600a804302a201a42588417002e00f4347882f00e20894175804080e3040c73d8ff106a24ffa020c151007a039400b803700d2105c0218b7d16ee110447088d71c3615c48a88b66807b005c11282eb19f234040a8860300d2105c80d89f4802f01a42358151082e005401e80410ce206dc3b183d100d201043388151082e11ac0db8763007a12c4069804303c20054347882f00e212a408682511b5e39ec7f88149089a005c1f681da80e30544020867100d21f5447088d71c0200dc5b74041807a00dc0218015008246ec5c14041808633c4021815103c20a7c01e803700d211ac20b84b10cb633f45c1866f0106392c2438c94807b00dc034846b02a2105c00a803d0ce21f540db88e10ec6235c700804116de1a1ca4e404182a200f433880690faa238446b8e01091a12c467c8e1b00e2010201ec06902a2010c4fc80430ed6105c021901b1a0900de0348151002a00dc74d803d19f100de01b815100d23a6c0c5403782a219cc034841708d6501446c90b3091655b4079854b033612c40698043002a1a3c4188037036e243c3b187d903c21eac7f895a1087100de03481510ce6105c235940511c2235c700803680d332dc00a835700d100f6112803c80d30544112808502c602140ac8151044a026c0348c8b0bae0ac2034c085044a0bac00a808502a232dc034809b0126056467c8b7921e20d3c0d1889310ca2eea04dc09b010a0894175815902a233e474c8c908137021411282eb002a02140a88cb700d2024c2bb815919f2468c5bf4085810a0e440a84085802a441c5bf8093196e05640a8809b19f219c40a880ad1236380404240ad8d0619ac3a686cb011a14041e486f88137005442391a321e2068c32d8577112621fc1a781fb1761024e65b939513e9020e0a886030b8a010c0f080150d1e030c08684d3105e026c315403d8eee00f2034c47b02ed0186246929880bb0d3400a405b826629f201ec6831eaa04740564021801a000c2e64015802a30ca00ec671091a018200ac069002a007401082270d1600f404a805d0126177433382eb03ce33e42b685671d62180c079805b27f213dc0414093807a005400e809502b2078424b8671004202e43018cf9040a4ec444190b3012502e601e8015003a02547a581590ce2008434b891d110a4ec4589408395ee15cc03e87d280bb005400e822700ba0bac041860319f1020e0348083003a00f404a81590ce21a5c34d865d0869017600e8015007a025403481590042020c7a586710176180c70088fd03c2125c02e86e9197e33741f793b08107007400a803d012a0564010891b123a42cc442917527622c3201ec01d0d1601a400a8159092e19c40108227007a02e42ee866705d633e475886030106079c971856d01d2016c3a3875d27f22ae427b8aeb22922bdc20b88a50c760e741cb82ba8107020c22540b9802a07840348123007a0564338801d00423d2c0508e010d2e1f942e69579082e05aa050c91d124e221447193b10faa2baa041c91b123a249c859888511c645d49d887d515cd00f600e868b044e19ac01e85dd0106079c0504083803a00f400a808300d2089c1758cf90c061a6c2bb8d00807b00540ac86710106078424b801d004200f405c86970fca33e405f87631c0a25dc47187d52af102fe345822725c6140405640b9802a007401e94d502b219c40418e0100d223f43458497004218ec19c901919860b8c23881cd10ce105c4b288d9190206dc15d90b3117212943b1837b101e15b4a7487d901e6072c202403d808600540f08159003a008405c85fb0c0633e401e84d52a12192c4b284f510161e1c38681150d8500f63388a57007a0e6205cc01502b219c40418e0100d20216038869a81070054335801d0d16056424b86710042089c48d89272166)))) (q (q (ReplayFast.packedGroup 6 0x2641ae87370122011c1a5809a814357dc38995f9041d027e1b2800d0c4e0d84028882b26ba1874010808d0d421a7c1ae87370122011c1a580e7027a027c050834309b9028631392730d42390c00fc47d239a02a40ea8307003d027e9398d7b00d6390c28292b71cf21afc2d3409b9dca403428a852120063fe46bd92731bc90266006862719ad024604880938c460032048c089011f19840064089a2c20032023c00d027204ec9c7836506c2022441586a90c3a084410682070c4616ec047847d008d023e0108cb681130d8465b8361001a0d940449385040e083410893730cfe1c2c9c7802108fa02dc023c099011e13bca2480468113029409c800d0112026404786a122564b8405b881326661ccc3fe40898cfe029404786a90d4e18741c7408588de1c82041cc6b02be2bf203cc37124464f2a021c82b00861aa2038c7890df901be0d0873b113e0c82034c67d231202ac2b640678cc606348e6406381e24ccc8c440618cfa1f5c8d791332a6a02346fc405d8d6e559a02dc06b00b3089c0774057898e0146a70800c809737a468c8de30be636ca023d0812c0d000e0018a24808b20848a740438cf635e408786530d4d010668f882a807b186c7104037a63a1a0433282250af600dc046862f0d6216942ac84bb01d6011c12b40378af619944b2823926a6095c7bc806f262a12ea01ac2372716112448191d080533efc76d8fe3000603cc38180231bd6379c28a919f22fe25e492288f511ee04ac247911f11a23c742a98fe90da6099413382e305f20df4437878d0af1009e01388d88043003400ec01d004219fc5898c71273200a417a8d0106a21c5c8e18737177e037466b40298e1630cc67695b5039900760df8021162600a49b7801d1a0d00a65a48c73091619e42614021801a00840338c0c804300846388b13181a341c5bf867f09161c2c67688730679009607391cc804333e40108c71181a19d42358597069630ca010cc0d06ca340200ec46b118a33b200cc00d0cca0056004937319f100267998c7100320054006834f003a34dc9cf8b7f177e32440048d06803b006400a800d069e19941a4814108f63be4215801516be05bc0bd8153273e0d3c24e8d370b8a2dfc5df8d07003a1be42db95232bb6116c1c687f325a21c1c1a2805f1cc500761a78bbf0692303412e847108561be4a9195db06f61f642d983a48033003400a80191c3200840128029006a441c00e403580ae2e02014c46b0cee012c64840258042003400c80151c3204142e283128043003400c8cb726d6005470c85c516fe341c33b848b069a3034acf88d9216e42cc99e824b1022243c079819b0ec61f6402283b2803b06145a74019801a1bf40068dad0029005e0018bb8802b00349de8c7118660054006801726d600640c28c90803300646834017801a006400a936b0b8a1fdc69b8016803300540068019247a4abc17980f303364dac64884890e76236445c88c111f61f649b488ff1819006669b8cb6802f0414002401598662dfc00a89f508d642ea00accb7002a4db4006401598662dfc4fa8155196e00349cf8d06801b000c67f40098816258a001c015220e00340048015069a00640068009004a00541a48017000600843378029003a2d445ac849302fd00760068009004a00541a480030052007400c8021008653dc64581810372274a014c015001a0024173834908fa010c347882f1c2638543fa401d803a003402e8008803b005c5528019001a002401280150692005c3478021008653dc417949915b90066034800d004a000c00480150692010c4fc8b830b7232ea006cc71003a003401a80190c06181c3058029026633e2014c003002a32f40a78cc28033000c014801914da180402d4019800600a402d865d0052000c0218a8f00c2006450a40298006005465e8a750c0a05e200ec00d006a000c038401981f601648a8400d806a003400c81591266173467c801d1516022414b401d802a1a3c1ff80d90eaa4fac34184f50c96220c9be811f2bdd006600b84bd00a2010467c400d806e00d4021868f105a01e40068e1312660ac2006c015001a0d340068019003a01e40ac89f51a020084337865d006a06e42bb80c10d3243dc014401d8d1e010c4168035002e007403180510b9a33e4273803c803b02140218017002a00344c98369162a00741a68b0c80f300d40218079010655e41ff8783197a24c400c8754810700d403c80150086003401080190bfa3544b0887450b72061406d8b6c80f3005c25e83b1004101c600b84bd02fa01463018a068083014402040618c0603e202cc883013d00f601a8017010a12f401e80518c16059201ec5fb13f620d4030403580e200541aa80510cba00d43388697123a22149d8892711c600f4038800300b21cec53040598006292414d914680a301c401e803500a2024c0218015002e01642eb8b0723762a8a02cca992376016456c403580a201c400a80690cba00d49d88885123a1a5c3368dc3012100d60388051000600540218a17006a46ec53f405982da0c4a028c0710246014403c8673002a0c7c32e8473018e1a5c0b081571236247402c814280f301c4028803d00f2005c0418b07013604cc7a540839d322b6a028c0710006005c031865d08e6031c0ad8170807b01c400a8355002a0c7c0388123007a19c4028865d0d2e) (q (ReplayFast.packedGroup 6 0x17da02acbb1155a1ed458f404197d62e946528ae7015a11d405b401d8266009c00e801100e60034020807100ee12fc02a807906d620840938bb70d4a01ba03cc0411a0101de0398b2106d62de2038c35901f901560208055004e0034161844080df2ecc7048aae80ab340c1b58bc0808301c44038041004e0044039800300a601545988b8717c6122c1a881a1179a01bc5ec80b515aa2adca028e0911b22fec85b824701e6395202ac053100e11b40208027002201cc5df8c9116fe01dc1a894051866236403782e3017e31c407980b500222c4c72a8e0919d9014e00e8cf88083007467c8041079601c43f8826b0ec6000c60680711866009c22088d91172203403984bf003a0b8c194832d00aa00143f08701010e2582020c351177d009e00e801103c201cc07d8003080e04cc01383510082030c5908b87176e128c1c2959f11b24d5c5e087f104d60cec8984027802204cc20b8c71004e007467c840701f602e4006867b0006198c06a80210c36185404683c9115643f42ae86af24464002022cff901b6037a013c0fb06d62e9c00880fb06d607840208359001a101c00e807300062c845c38b8f176e01140138bc0803b01cc5bf80fb196e004496390b711b200742458011237a000cacf8ab7016a2f6200ec01100a64b1a008c00d002200749cc8d00803b003433e812b026100460398b7f151600443c480fb00e204bc001813315aa2a2c0068071003a10cc05183510042014434f87890c46189c07d8079018a04dc2b685690efe3f9c10981531626527c11740798d5e01e48e6413381f632da00eca8b001a008407d801d196d01c607d8071001904c607d80ef81de0032097c8a7017104ae006867d29c21e943d091cd026e15b2094d3a3001904863fb80051bca0482092c41b016d01ceaef807306d604940064073801a1a0449780fb220e01cc05c412581f61a040774121821e2eda08ec0d71dc1046e06f8ee0822f174c19f8484819b033408b8ff90196400a08bc0d901a23fca066cfff1fea033480641158cfa198c2b480690a62155a089c119012207542c6877c8013002467c40dfa01a037c7fa410ba5ee042a087cb9d0fbe2f02086c4551a0d042e7ab8400820f11ac17d40fb86ce2efc00680fb29c1041604c827a81f700343318825098e0db41b383550006041c082813702764b848c480fb1c062392083c107001904267f58ee703d23e5a083c36d06ce46bc0ea92df001a0d9c1aa800325c204e40ea8d7b01f61db2082d5b10ab9040e76d8fe503d63e2a07dcf810aaa096c87e40f9977e10a464840b7816e020443e40ef905624ba076c8d90c79009e01381cc81d71c3c77740e9a85a54a2073c677034642dc485921d0baa03cc152401d8c3a0072072c8211c89038e28384d081c31c7466b40df8a4e335a06ec57519ad036e2908cd681b3147c66b40d78a36335a069c51519ad03462898cd6819f143c66b40cd8a1a335a065c50919ad031e2968cd68063144c01840c383c21062060c123003102fe247888680630a9c01840bb80b2095205cc37100060dda05bc60919ad01f603e8cd68163339c0ae8b0c815b005c5dd40438dca45e2020c0430082103c5304043808628a2040c08119ad00be2a4802f19ad019e33e8785257a07542b6811d1cfd00d6046803480c7019c2ae806325c100d698e867d0cca08940568035006d02b62a280368157069c20888a2815337b400640a7a7da00da052c8271c8902866a082b88137340c9b38c8a81331aec94240918cc63702041cc6b02b6020a027c6ab23d9012e15086c8808f0084014c61d001900962378e5d1ebd005e20d8cb2800f14f439b4003801a000c07386631cf1000e1ae800d00420d9400187370a7a3b42001c00d1da20d841a5835d06ca001c0108003002e0034023804b087e5384012802910561d5c6bd8ba10f7900a60ea918906863e0c21f876d172a3f540148fe0809710fc09c87eb231214e497b8065080202c42f28ca2808f00340128021001a0144350867d002e0f2c003836506ba0d8417a8317060e0c447688e790eae20ac04c8091009e4d3c3de813d1a3237746ff800523ee1bd43668d0f1bc5010e0238ba68083106c2098c78802f010c00b835d0006001c1b080e700420d941a5867d29c243f48e68663060e0c543ab80990082136c8d68531115a4fbc0548567122e06ca020c13d0216473487e86e529c210f4331867d29a2023404d801323fa13940258657013e159c31785890081027e91c960e8137023487e867d0d5e22b411486b0813304e429f8039130202c2021c35d069653440738021000e0d84021800c812314f49984043a9c243f48e6843d0622376426f853f2661000e01080910086000a048c10f0d16039c2b4856d027a019429c9332808f106c2088b9c8007001c1b0835d2bc210f4aef83650006530a021d5df06ca0d84021401786ba005a011c1f51f21001e0038021a35e003200fc6630019001e1b08cb706ca0034003835d1776027c768400781320d74003871d177d001e006836126ba1874010847d07260d94313809900a220ac350869f06ba1cdc048804703c20bd4091809b014a49cc073813d000e008c0ea801f282234e2011c56500d6028428240079f8a3d047858023000d02961b2800d0c4e02641ae8737008e3b9480685211ff1026e00683650c4e) (ReplayFast.packedGroup 6 0x1e9c3cf804e81a3032c047c0bb01ee027c806811d2211014e046809b00a6004c0288df71a32031c6ff922f011d014e0228051004f014c0474017802e009a065c05100a603da04fc12301a6031c8014013803e04a46c493810026003c04f406d81d601b2047c09b10ee03da01dc03b011d02ce0328003011f541c05a4087a38a03da041cf8d1f2603447c74081844e0764227845d077e36cc6c68ddd0ffe37a2026c0cb009a4224063908a809b035c069908c8097020c03f80810096000c9768209009a54b493991e91352045c07c404d811a012c0e2807f0102007c04d804c810701fc040806d01ed013601f84e928321aec026406da1ba480468880bf2316007c334404b81024bb402585e501b60204976807f00da131c714406da4e61eba025c01f0096020403f806d1d7e03d2036c209010202345df92ed00fe49cc692876d00da0a7435f86b7231613a432b808711d5012e001808125da01fc939801f007e0c8c27486bb0d6e462c046804b0106499c04381d904122efc294876c810701fc9769273044e50640ec806d04121db45df404b80fe49cc01485e108ba113c9199419078e01b421d804b177d02060019193005e179403f920123163d5c95a8d15011a024203fc0030126028c03f809b0126028c00180b301023b740418ee501b2046a041c0a3011e4cc404140419a323b7404980a701463b8400b80d91dca0a2405f804103cd0206051808d0b46024c00180b300fe3464048407f810201fc4c441239dca034476f40db8256048c06d80d31e2104ae84d909501ae3c3206dc0d102450206040807d1351032e7818f0101a23c1200bc01701b6032c76f41298046024401f84e90d761adc38d858e824f00e4a5180ba824b49cc370802e8247425c0638f08823f1c2400841158e0a0042089cca322c901661a3805882231c1407b402d805a150201ac03900ca14d4057400d806a003202ac05500190396072800c814b029400640e781ce0032087c11300190426131800c80cf019c006403d807a0032031c063001904162aa800c81230244006404f809e0032081c60f001901a6034800c80c3018400640fd8c9e003207dce1d001902f605e800c81f31abc00640f783aa0032071d38d00190386719800c81bf19e400640d59b260032067d29d0019031694f800c81874e6400640bfa5c2003205dd189001902e68f7800c816f1f5c00640b5a1fa0032056c69f0019029e30a800c8147188400640a18c36003204dc67d0019025e313800c812b208400640878d020032042c8250019020e353800c80f71a8c00640798d42003203ac665001900ee00686630ab204d48c44037801a19f4032839f287a1ac2018c00d0cfa15a419f81d480474734006401180221cba00ed0ad001a030454590f3018a4e7c5af80150246025400e8cf9004600dc0d18031028a01d401d87230c424e8a01dc03b1d9e05248db81d70e3d01d623d809525de16d41c28423020900de04a8b7e806303dc7699340804700343329161003a030404a8cf91516350404a800d003a4e7c3fb80230182076467c8b5f21e600ec00a803702463b5479f82cf0a8614fc29c8fb31f5e16a47da8fb900623eda01bc095001a00749cf8023069e03040ec812321e602a400a84c11d9e025c05d811480470074060809503b2048c67c800d15162d7c879803b273e02a400a822506e6127409486210fee008c2638d41006e00147678f8b021e3cfc2a187230bea0a8a01bc333066a4b82011c00d024602a41b9849d0cca01d49cb401d801a19947194015801a048c332801d002a2a2a00ec66500fa38cc01b807b273e008c3fb800519f2043c217801d18e101d626391ec80472d7c03e803703c202540ec80230c4243cc01d8075032a053403c407596be05d403e803703c202540ec80230c4202a467c939f00f2163c35d86c11ba21fdc0f081d900f601d4002809b021e02841a78f8f1f2a48ac3c6810880f34e7c01b81e1012a07643fb8cf9044a00140508db5012100de03e807b03c243cc5af8665273e11ec04a822509364e8c310861b006e132434f8079070a05d42da8099274243fc1e080010cad01e601d819510aa46dc0a6814b07f61c5432b403788522efa011c075020607a401140358cc600d4719803680ef16042ff82e480e7492c109404989160122037c00d094a4b9c037811f186501be006936b151602a40378b13181a032465b8489010a31c2037c0a7001900ae2ff865f02ba160433a81a3093243c4a078199120e224444987db110a241443f88490462167c0fb85d50daa00ac06780e310861f1202ac6271515014e4e6801180220032013c0271fe901062ef9336804f3b840678ffe803b03e46838e9919f1005e76e80d31fe5004636f86db0aa9000e029800d0cf64e34037801101f604ac0018017004d000e095806f001a185430d801100e603ec0018077016a0074020805515aa2c340928ce680ef003430d808d02e604ac037800d0c2a186c00881e101f6064c04180771ed60b6c16c807080ef00440f080fb087e3daa022c11b008a3b7406c8ee4808b031c02240719ede3dcc0638ecc80df03ec3c4806f01720076150801c80df1e24006861b06a21cdc00e80e1204a1a843c4800d0c360d4439b801d01c20044040808d0c2a19ec0378137027634e49e6406f801a04442b490fd1cf2))) (q (ReplayFast.packedGroup 6 0x1ac69a8d30802b00140018374801b026c0018005044a0034011808d224642b401080510b4a0404415806706e9003600a80e1011a0894006802124724e2c00c8043020243d451c803a802b003c0608cf9002a42b4006802116da00fc33b8a7317f600bc00e8ca6802b022400a800d16fd005667c85fb008e068c33b858101ce21ec00a804909d617544888899258e32da024c09b0bf6068c073887b002a01242b44015801e0054aae81008093001400180f7215a566a023c00f01822a2a00dc033002d00460028011003500d607b8115238a011a00cc003007e004c00f801924724e2c03394fb0069010e04d800501dd010601e808d003e17840104017800a005a019c013016500b623780aa8033007c1f540078026107a002c0a9196e026c00380b7000a03540538018800b026c00380d5014e33e4021800f006600140168a07215a3dc40068a1321760d4c51b402d800e001402182ca800f026c003802d009a007c0718041007d00b6016801f000e010604d80e100f64fb4020402d800e03f4024802d19f200cc6838b7f21e242dc46c955f06be3032024c043000e003c5898109020601ba021c00701fa010a020c0410136000c00280d10176159c3bb94fa8083007c04680330bb6178c2f291b308ba115c16040198136006401f8049011a003c03e8041006e34643584041803200fc024800501660102024c09b1be61142021c03306be026c00780050086341c2468c0d0192222caaf863511b2237c54590b310d601f440887510259010e04d804d016e0124677815d0cbe00940218c348093026c05b8ced01361234026800f0066057432f802511160d4c5e64007992202a400189f5196e001454580490172001c03a80e119da026c03e807500f617ec2088487020e42b46388c0d1e6211b40294007809200f400f809b00fa3b2402480b90796001403d85fb000d01261e58cf901860432023c08f22f20332021c353006500fe009862e8077008401ac0a101a100ce0008bbe80634b1c44882d319d900be0d18048800f2a2c40b800680130024545402785aa03fa00dc00300260334093808e8033006400184eb000a026c2b4805f294600e401d4019803213ac027401989d6023a005c0b11509001e676887d16250006150809b0002001c930801f001614c403d400b803202340008007008e026c00f807b054200d403f862f24e6390c91c40078002026c00f82a10ab2001c0328033001614e403d400b800602ba003c007008e0a840138de4800f0a8400f81050002026c38486db20c601ea000c2a101ee00640008105027e00ba000c01901ee02ec02880470542008400d80070002000c018830b1b721db2000c2a100a203dc010800700060002003c79d000d000615080bb0032008400d80f700a2011c00580010eda00c46dc400b803e157415080bb0032008400d8047001652443b6400b81ee0144005801f0aba00fc02180bb021e0a846dc4043854202ec00c8021003601fc07b8051008e007c26c81250c5e1db43778db8803701fc00f816700861572005c01f0176002c3a3855d045208ac082803f0036017c02382a11a3203442de84d91ef500be05d801f0ab2059c01740478542011a01ac0030069011e0238d7b013639c2023c0bb068603da022d107182900a6a1c9286804f041412d80b480330084009c0970026001408a811f01ed004e0138097011a00640498029011e011404d80131bee031c68c4027812e023400c8093005237fc047804b0089006610380030032014403c8097012600a4023802700ae00e41cf8043017603e4031949300be0d1c8da4027812e00a40134057812e033404b80290006011c02880652666017404e9419012e023403c80bf0ab202448da806700ad01760328097000602bc01980b480af0024002882a808f00240028051247a20aa004c05100ae008404b8093008e001404280ad011a01740368009040e0342004c005008e0084049809700ae0214056808d00ba01b40048071010e45e2038c005008e0084049809700ae0214056808d00ba01b4039808e80db49cc03692571eae0e7c00982e10f8e048202ec021015a000c0048097008e001400b82071e72017420180b50e1e36aa02ec021012e015606580cc802f005c08f80448097026c0094009808e012c1aa800880970144001801f00e2008404b8093008e00141a78349098e00c4025806300ba488c02a840301161412038c31f0042025c00281450e6d015600f849d0042024c023847708624ed41a4834f2a9a02b4740401182220042029c1531101013602a80e28047028c0444005800a03940118005014a32da011c00f01823b246838023091612e406f88d88047008c5bf402d89161842011c005012e03ea007c00313e90016010800f01260014016804d0086008a026c04f011d00b602780cc801f00b405a8005801e032c002400f800a00840498047000649dc004800f01e240ec0694005800a0084023802d008a084410392f7021602540868cf8805b024c023839f00a500160108093008e0784066801f007e43242749273018a0264002804d200a3ffc8018fc3013e0844103820d1fc2020c7b683d50059013601080cd003e03140238093007e13a404c8005219233e42e880830412081c101804d013e01c4806901104fa3b8204ac09523d5034e3ae8104809f) (q (ReplayFast.packedGroup 4 0x2a2a003c46f0cbe441c0108013146e03a403b802d2b8a009c20384cb183201143e080b51e3602f2002c021002617ec0028a0715fe2ba455185811d92039c076400595162dfc0188cb68003026c0078003007a33e405b8001001a00240678007000a002c58a8aaf154642d41a78abe8017002467c8b7f1a0e00ac6764005800a2de46738b0d0056340a003c0051a02441c6198f3903360a341138d0701e600f467c80210bf6000433a82df29b21d944b88973109222ec19595cf0baa15fc0488e070aca37d2001c005004200340468007007e000c1139107008248e491e80348007000c010803f011a004c00592392716034406594fb0dde00e4066400b800a003c0018df701ba2a14005807d1b1a00a468c4007800a003c0018021002602e467c800700c2089c6fb80dd150a2de403e81a31a32044c6d94007813602340108007044e1ac400a4007801e026c00180b9011a008400980510022002403e801509ca001c3588d19098e3cfc6cb81130f8e020200ac021002e00cc02a4011817202340108011002a006c04d800f09ca1ac401b8553045204646984015800a026c00180210022023400a801b00d2016c35840158006026c010801100fe023400a80190efe140c2b68dab00b21ac405a40198136003c3a380b90ebe100c28285dd002e) (ReplayFast.packedGroup 1 0xf809b001a000c01e80b700022c4c6768cf9000a32dc32f8cf90042004c003802502ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37136 : (runProg 6 (evenMask 217) (s37136,get4 s37136 0) p37136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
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
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h80 h88 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s37136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3121 29) 45),(R (R Z7454 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z594,Z4911,Z594,Z594⟩,⟨Z1410,(R (R Z5496 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2247,(R (R Z6328 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z161,Z3437,Z7582,Z161⟩,⟨Z936,Z5047,Z936,Z936⟩,⟨(R u93 Z1534 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z6564,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3690,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1119 u24 24),(R (R Z5176 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1809 103),(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2590 49),Z6830,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z4739,Z499,Z499⟩,⟨(R u29 Z1261 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2084 45),Z6144,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z7208,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3298,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4945,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1439 u60 60),(R (R Z5539 u60 60) u124 124),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2279,Z6364,Z2279,Z2279⟩⟩,⟨⟨Z183,Z3493,(R Z7842 u64 64),Z183⟩,⟨Z989,Z5067,Z989,Z989⟩,⟨(R u93 Z1583 93),Z5732,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2473,(R (R Z6628 u64 64) u104 104),Z2473,Z2473⟩⟩,⟨⟨Z347,Z3761,Z347,Z347⟩,⟨Z1160,(R (R Z5205 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1831,Z5978,Z1831,Z1831⟩,⟨(R Z2650 u60 60),(R (R Z6939 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z518,(R (R Z4782 u62 62) u126 126),Z518,Z518⟩,⟨Z1325,Z5367,Z1325,Z1325⟩,⟨Z2159,Z6210,Z2159,Z2159⟩,⟨(R u88 Z2875 88),Z7310,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,Z7499,(R u65 Z69 65)⟩,⟨(R Z721 u80 80),Z4987,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1468 29),Z5598,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2305 45),Z6424,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3572,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1020 88),(R (R Z5113 u62 62) u126 126),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u88 Z1641 88),(R (R Z5771 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1190,Z5236,Z1190,Z1190⟩,⟨Z1860,Z6018,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z7010 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z544,Z4831,Z544,Z544⟩,⟨Z1355,(R (R Z5416 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2187,Z6256,Z2187,Z2187⟩,⟨Z2946,(R (R Z7401 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,Z7528,(R u65 Z116 65)⟩,⟨Z901,(R (R Z5009 u60 60) u124 124),Z901,Z901⟩,⟨(R u93 Z1496 93),Z5637,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3618,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1039,Z5138,Z1039,Z1039⟩,⟨Z1754,(R (R Z5841 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z476,Z3857,Z476,Z476⟩,⟨(R u88 Z1241 88),Z5273,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u103 Z2020 103),Z6074,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2782 u126 126),Z7092,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z565,(R (R Z4866 u62 62) u126 126),Z565,Z565⟩,⟨Z1388,Z5447,Z1388,Z1388⟩,⟨Z2222,(R (R Z6296 u16 16) u80 80),Z2222,Z2222⟩,⟨(R Z3022 u60 60),(R (R Z7435 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3150 93) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z9 1)⟩,⟨Z601,(R (R Z4919 u62 62) u126 126),Z601,Z601⟩,⟨Z1414,(R (R Z5504 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2257,(R (R Z6340 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z165,Z3455,(R Z7697 u104 104),Z165⟩,⟨(R Z959 u17 17),Z5053,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1555 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6578,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z331,Z3715,Z331,Z331⟩,⟨Z1127,(R (R Z5181 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1819,Z5938,Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R Z6855 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z503,(R (R Z4748 u60 60) u124 124),Z503,Z503⟩,⟨(R u93 Z1287 93),(R (R Z5325 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6170,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R (R Z7293 u16 16) u80 80),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3311 u124 124) u126 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4949 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1444,Z5568,Z1444,Z1444⟩,⟨(R Z2289 u124 124),Z6376,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z187,Z3500,Z187,Z187⟩,⟨Z997,Z5075,Z997,Z997⟩,⟨(R u93 Z1593 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6638,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z360,Z3765,Z360,Z360⟩,⟨(R Z1170 u24 24),Z5209,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1835,Z5990,Z1835,Z1835⟩,⟨(R Z2654 u60 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z524,(R (R Z4796 u60 60) u124 124),Z524,Z524⟩,⟨Z1336,Z5375,Z1336,Z1336⟩,⟨Z2172,Z6220,Z2172,Z2172⟩,⟨(R Z2887 u104 104),Z7316,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨Z88,Z3333,Z7515,Z88⟩,⟨(R Z746 u16 16),Z4991,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6434,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z261,Z3582,Z261,Z261⟩,⟨Z1024,Z5117,Z1024,Z1024⟩,⟨(R Z1655 u80 80),Z5775,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3826,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1229 88),(R (R Z5244 u60 60) u124 124),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1867 u104 104),(R Z6028 u64 64),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2747,(R (R Z7069 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z548,Z4837,Z548,Z548⟩,⟨Z1359,Z5424,Z1359,Z1359⟩,⟨Z2193,Z6268,Z2193,Z2193⟩,⟨Z2982,(R (R Z7405 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,Z7533,(R u65 Z126 65)⟩,⟨Z920,Z5017,Z920,Z920⟩,⟨Z1500,Z5642,Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6534,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z290,Z3633,Z290,Z290⟩,⟨(R u93 Z1076 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1762 u97 97),(R (R Z5848 u62 62) u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2556 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z482,Z3875,Z482,Z482⟩,⟨(R u88 Z1245 88),Z5292,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6090,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2805,(R (R Z7188 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z573,Z4888,Z573,Z573⟩,⟨Z1392,Z5457,Z1392,Z1392⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3038,(R (R Z7439 u16 16) u80 80),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨Z611,Z4931,Z611,Z611⟩,⟨Z1419,(R (R Z5508 u62 62) u126 126),Z1419,Z1419⟩,⟨(R Z2267 u60 60),(R (R Z6344 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z174,Z3462,(R Z7732 u64 64),Z174⟩,⟨Z970,Z5057,Z970,Z970⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2440,Z6592,Z2440,Z2440⟩⟩,⟨⟨(R u103 Z336 103),Z3724,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1134 88),Z5189,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1823,Z5962,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R Z6873 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z4761,Z507,Z507⟩,⟨(R Z1304 u81 81),Z5339,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z2852,(R (R Z7300 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3315 u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨(R Z693 u16 16),(R (R Z4963 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1451,(R (R Z5574 u60 60) u124 124),Z1451,Z1451⟩,⟨(R Z2293 u124 124),Z6388,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z191,Z3506,Z191,Z191⟩,⟨Z1004,Z5087,Z1004,Z1004⟩,⟨Z1606,(R (R Z5741 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6648,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3793,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u88 Z1175 88),(R (R Z5219 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1846,(R Z5998 u104 104),Z1846,Z1846⟩,⟨(R Z2676 u124 124),Z6950,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z533,Z4809,Z533,Z533⟩,⟨Z1345,Z5399,Z1345,Z1345⟩,⟨Z2177,Z6228,Z2177,Z2177⟩,⟨(R u49 Z2908 49),Z7323,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3351,Z7519,(R u1 Z92 1)⟩,⟨(R Z771 u80 80),Z4998,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1488 93),Z5613,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R Z6448 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z275,Z3593,Z275,Z275⟩,⟨(R u88 Z1028 88),(R (R Z5124 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1735 u33 33) u38 38),(R (R Z5783 u60 60) u124 124),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u49 Z2528 49),Z6766,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨(R u88 Z1233 88),(R (R Z5256 u62 62) u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u102 Z1968 102),Z6046,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2760 u38 38) u62 62),(R (R Z7080 u16 16) u80 80),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z556,(R (R Z4846 u60 60) u124 124),Z556,Z556⟩,⟨Z1368,Z5433,Z1368,Z1368⟩,⟨Z2209,Z6280,Z2209,Z2209⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7409 u16 16) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,Z7547,(R u65 Z130 65)⟩,⟨Z926,Z5038,Z926,Z926⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6544,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z294,Z3641,Z294,Z294⟩,⟨(R u93 Z1088 93),Z5151,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z5852 u62 62) u126 126),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2575,Z6799,Z2575,Z2575⟩⟩,⟨⟨Z488,Z3883,Z488,Z488⟩,⟨(R u88 Z1249 88),Z5297,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2047,Z6102,Z2047,Z2047⟩,⟨(R u103 Z2819 103),(R (R Z7195 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z580,(R (R Z4899 u62 62) u126 126),Z580,Z580⟩,⟨Z1396,Z5463,Z1396,Z1396⟩,⟨Z2237,(R (R Z6312 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3044,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3044,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3258,(R (R Z7469 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z615,Z4937,Z615,Z615⟩,⟨Z1427,(R (R Z5529 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2272,Z6352,Z2272,Z2272⟩⟩,⟨⟨Z178,Z3467,(R (R Z7802 u64 64) u104 104),Z178⟩,⟨(R Z984 u81 81),Z5061,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u29 Z1569 29),Z5711,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6608 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨Z1138,Z5193,Z1138,Z1138⟩,⟨Z1827,(R (R Z5970 u16 16) u80 80),Z1827,Z1827⟩,⟨Z2626,(R (R Z6932 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z511,Z4772,Z511,Z511⟩,⟨Z1316,Z5357,Z1316,Z1316⟩,⟨Z2152,Z6200,Z2152,Z2152⟩,⟨Z2867,(R (R Z7305 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,Z7492,(R u65 Z65 65)⟩,⟨Z715,Z4979,Z715,Z715⟩,⟨(R Z1462 u124 124),Z5592,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2300 45),Z6408,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1016 88),(R (R Z5100 u62 62) u126 126),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5751 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6676,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3799,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1180 88),Z5228,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨(R Z2680 u124 124),Z6955,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z539,Z4814,Z539,Z539⟩,⟨Z1350,(R (R Z5409 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2183,Z6240,Z2183,Z2183⟩,⟨(R u113 Z2933 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3359,Z7524,(R u1 Z102 1)⟩,⟨Z776,Z5005,Z776,Z776⟩,⟨(R u93 Z1492 93),Z5632,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6508,Z2329,Z2329⟩⟩,⟨⟨(R u102 Z282 102),Z3614,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1032 88),Z5132,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u102 Z1750 102),(R (R Z5787 u60 60) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2532 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z466,Z3849,Z466,Z466⟩,⟨(R u88 Z1237 88),(R (R Z5266 u62 62) u126 126),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6062,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u102 Z2772 102),Z7085,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z561,Z4861,Z561,Z561⟩,⟨Z1376,(R (R Z5440 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2214,Z6288,Z2214,Z2214⟩,⟨Z2999,(R (R Z7416 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z148,Z3427,(R Z7556 u64 64),Z148⟩,⟨(R Z931 u81 81),Z5043,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1528 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2398 45),Z6554,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z314,Z3647,Z314,Z314⟩,⟨Z1113,Z5156,Z1113,Z1113⟩,⟨(R u103 Z1798 103),(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z6809,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z4733,Z495,Z495⟩,⟨(R u88 Z1253 88),(R (R Z5307 u60 60) u124 124),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R (R Z2051 u38 38) u39 39),Z6136,(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u103 Z2827 103),Z7202,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4903 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,Z5472,Z1406,Z1406⟩,⟨Z2241,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2241,Z2241⟩,⟨(R Z3049 u124 124),(R (R Z7447 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7455 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z595,Z4915,Z595,Z595⟩,⟨Z1411,(R (R Z5497 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2249,(R (R Z6330 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z162,Z3451,(R Z7587 u64 64),Z162⟩,⟨Z941,(R (R Z5048 u60 60) u124 124),Z941,Z941⟩,⟨(R Z1552 u126 126),Z5694,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6572 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z328,Z3691,Z328,Z328⟩,⟨(R u88 Z1122 88),Z5177,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u103 Z1810 103),(R (R Z5870 u60 60) u124 124),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),(R Z6831 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨(R Z1278 u17 17),(R (R Z5312 u62 62) u126 126),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2110 109),Z6146,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u103 Z2832 103),Z7209,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3299,(R (R Z7477 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4946,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1440,Z5545,Z1440,Z1440⟩,⟨Z2281,Z6366,Z2281,Z2281⟩⟩,⟨⟨Z184,Z3495,Z184,Z184⟩,⟨Z991,(R (R Z5070 u60 60) u124 124),Z991,Z991⟩,⟨(R u93 Z1590 93),Z5733,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6630,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨Z1166,(R (R Z5206 u62 62) u126 126),Z1166,Z1166⟩,⟨Z1832,Z5980,Z1832,Z1832⟩,⟨Z2651,(R (R Z6940 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z519,Z4783,Z519,Z519⟩,⟨Z1327,Z5368,Z1327,Z1327⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,⟨(R u88 Z2879 88),Z7311,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R Z7500 u64 64),(R u65 Z70 65)⟩,⟨Z722,(R (R Z4988 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1470 29),Z5601,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z244 u101 101),Z3574,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u88 Z1021 88),Z5114,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1645,(R (R Z5772 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6696,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3818,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1193,Z5237,Z1193,Z1193⟩,⟨Z1864,Z6020,Z1864,Z1864⟩,⟨(R u113 Z2720 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z545,Z4834,Z545,Z545⟩,⟨Z1356,(R (R Z5417 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2188,Z6260,Z2188,Z2188⟩,⟨Z2966,(R (R Z7402 u16 16) u80 80),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,Z7529,(R u65 Z117 65)⟩,⟨(R Z904 u17 17),(R (R Z5010 u62 62) u126 126),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1497 93),Z5639,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6520,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z287,Z3619,Z287,Z287⟩,⟨(R u29 Z1044 29),Z5141,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1755 102),Z5842,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2553 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z477,Z3861,Z477,Z477⟩,⟨(R u88 Z1242 88),(R (R Z5274 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2021 103),Z6078,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,Z7093,Z2787,Z2787⟩⟩,⟨⟨Z567,Z4867,Z567,Z567⟩,⟨Z1389,(R (R Z5451 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2223,(R (R Z6298 u16 16) u80 80),Z2223,Z2223⟩,⟨(R Z3023 u60 60),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3151 93) 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z12 1)⟩,⟨Z605,Z4920,Z605,Z605⟩,⟨Z1415,Z5505,Z1415,Z1415⟩,⟨Z2260,(R (R Z6341 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z166,Z3456,Z7699,Z166⟩,⟨(R Z960 u17 17),(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1556 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6580,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z3716,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1131,Z5182,Z1131,Z1131⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6857 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z504,(R (R Z4749 u62 62) u126 126),Z504,Z504⟩,⟨(R u93 Z1292 93),Z5330,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6172,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R (R Z7296 u16 16) u80 80),Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3312 u124 124) u126 126),(R (R Z7484 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4950 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,(R (R Z5569 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2290,Z6378,Z2290,Z2290⟩⟩,⟨⟨Z188,Z3501,Z188,Z188⟩,⟨Z998,Z5076,Z998,Z998⟩,⟨(R u93 Z1594 93),Z5737,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6640,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z366,Z3767,Z366,Z366⟩,⟨(R Z1171 u24 24),Z5211,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1836,Z5992,Z1836,Z1836⟩,⟨Z2660,Z6946,Z2660,Z2660⟩⟩,⟨⟨Z525,Z4800,Z525,Z525⟩,⟨Z1341,Z5376,Z1341,Z1341⟩,⟨Z2173,Z6222,Z2173,Z2173⟩,⟨Z2893,Z7317,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3335,Z7516,(R u1 Z89 1)⟩,⟨(R Z747 u16 16),Z4992,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),Z5607,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6436,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z264,Z3585,Z264,Z264⟩,⟨Z1025,Z5120,Z1025,Z1025⟩,⟨Z1712,(R (R Z5776 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2525 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1230 88),(R (R Z5245 u62 62) u126 126),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z1869 u104 104),Z6030,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z550,Z4838,Z550,Z550⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨Z2197,Z6270,Z2197,Z2197⟩,⟨Z2992,(R (R Z7406 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,Z7534,(R u65 Z127 65)⟩,⟨Z921,(R (R Z5018 u60 60) u124 124),Z921,Z921⟩,⟨(R u29 Z1501 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6536,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u102 Z291 102),Z3635,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1077 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5849,Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z483,Z3880,Z483,Z483⟩,⟨(R u88 Z1246 88),Z5294,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6092,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7191 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z574,(R (R Z4891 u60 60) u124 124),Z574,Z574⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,⟨Z2230,(R (R Z6307 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3041,(R (R Z7440 u16 16) u80 80),Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3242,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),(R (R Z4934 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1421,Z5517,Z1421,Z1421⟩,⟨(R Z2268 u60 60),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z175,Z3463,(R (R Z7747 u64 64) u104 104),Z175⟩,⟨Z979,Z5058,Z979,Z979⟩,⟨(R u29 Z1566 29),(R (R Z5706 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u64 64),Z6596,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z340,Z3725,Z340,Z340⟩,⟨(R u88 Z1135 88),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,(R (R Z4765 u60 60) u124 124),Z508,Z508⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨Z2140,Z6184,Z2140,Z2140⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7301 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3316 u124 124) u126 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z62 65)⟩,⟨(R Z694 u16 16),(R (R Z4964 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1453,(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),Z1453,Z1453⟩,⟨(R Z2294 u124 124),Z6392,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z192,Z3512,Z192,Z192⟩,⟨Z1005,Z5089,Z1005,Z1005⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5747 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2496 49),Z6664,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3794,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1177 88),(R (R Z5220 u62 62) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1847,(R Z6000 u104 104),Z1847,Z1847⟩,⟨Z2677,Z6952,Z2677,Z2677⟩⟩,⟨⟨Z535,(R (R Z4810 u60 60) u124 124),Z535,Z535⟩,⟨Z1347,(R (R Z5400 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2178,(R (R Z6234 u16 16) u80 80),Z2178,Z2178⟩,⟨Z2916,(R Z7331 u64 64),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3352,Z7520,(R u1 Z99 1)⟩,⟨(R Z772 u80 80),(R (R Z4999 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5614 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z276,Z3594,Z276,Z276⟩,⟨Z1029,(R (R Z5125 u62 62) u126 126),Z1029,Z1029⟩,⟨(R Z1736 u33 33),(R (R Z5784 u62 62) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2529 49),Z6770,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3843,Z459,Z459⟩,⟨(R u88 Z1234 88),Z5258,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u102 Z1969 102),Z6048,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2763 102),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z557,(R (R Z4847 u62 62) u126 126),Z557,Z557⟩,⟨Z1369,Z5436,Z1369,Z1369⟩,⟨Z2210,Z6282,Z2210,Z2210⟩,⟨(R Z2996 u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z7548,Z139⟩,⟨Z927,(R (R Z5039 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1506 29),(R (R Z5651 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6546,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z300,Z3642,Z300,Z300⟩,⟨(R Z1091 u81 81),Z5153,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1789 u33 33),(R (R Z5857 u60 60) u124 124),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2576 49),Z6800,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z489,Z3884,Z489,Z489⟩,⟨(R u88 Z1250 88),(R (R Z5300 u60 60) u124 124),(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2048,(R (R Z6112 u16 16) u80 80),Z2048,Z2048⟩,⟨(R u103 Z2821 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z581,Z4900,Z581,Z581⟩,⟨Z1400,Z5466,Z1400,Z1400⟩,⟨Z2238,(R (R Z6314 u16 16) u80 80),Z2238,Z2238⟩,⟨(R Z3046 u124 124),(R (R Z7444 u16 16) u80 80),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3260,(R (R Z7470 u16 16) u80 80),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z616 u80 80),Z4939,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1430,Z5531,Z1430,Z1430⟩,⟨Z2273,Z6358,Z2273,Z2273⟩⟩,⟨⟨Z180,Z3488,(R (R Z7807 u64 64) u104 104),Z180⟩,⟨(R Z985 u81 81),Z5062,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1580 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6612 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z3758,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1140,Z5198,Z1140,Z1140⟩,⟨Z1828,(R (R Z5972 u16 16) u80 80),Z1828,Z1828⟩,⟨Z2628,(R (R Z6933 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨Z1321,Z5358,Z1321,Z1321⟩,⟨Z2156,(R Z6204 u104 104),Z2156,Z2156⟩,⟨(R u88 Z2870 88),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,Z7494,(R u65 Z66 65)⟩,⟨(R Z718 u80 80),Z4981,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1463 u124 124),Z5594,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2301 45),Z6412,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3540,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1017,Z5101,Z1017,Z1017⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5752 u62 62) u126 126),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z6680,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3800,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1181 88),(R (R Z5232 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨Z2681,Z6956,Z2681,Z2681⟩⟩,⟨⟨Z541,Z4819,Z541,Z541⟩,⟨Z1352,(R (R Z5412 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2184,Z6244,Z2184,Z2184⟩,⟨(R u113 Z2934 113),(R Z7387 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3372,Z7525,(R u1 Z103 1)⟩,⟨Z883,Z5006,Z883,Z883⟩,⟨(R u93 Z1493 93),Z5634,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6510,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u102 Z283 102),Z3615,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1033 88),(R (R Z5135 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u102 Z1751 102),(R (R Z5788 u62 62) u126 126),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2549 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z471,Z3850,Z471,Z471⟩,⟨(R u88 Z1238 88),Z5267,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6068,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨Z2773,Z7086,Z2773,Z2773⟩⟩,⟨⟨Z562,Z4862,Z562,Z562⟩,⟨Z1380,(R (R Z5441 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2217,(R (R Z6293 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3011,(R (R Z7417 u16 16) u80 80),Z3011,Z3011⟩⟩⟩,⟨⟨⟨Z158,Z3432,Z7557,Z158⟩,⟨(R Z932 u81 81),(R (R Z5044 u60 60) u124 124),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1529 93),Z5666,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),Z6556,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z317,Z3649,Z317,Z317⟩,⟨Z1114,Z5172,Z1114,Z1114⟩,⟨Z1799,(R (R Z5861 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u49 Z2587 49),Z6811,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z496,Z4734,Z496,Z496⟩,⟨Z1254,(R (R Z5308 u62 62) u126 126),Z1254,Z1254⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z6138 u104 104),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨Z2828,Z7204,Z2828,Z2828⟩⟩,⟨⟨(R Z590 u16 16),Z4904,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,(R (R Z5491 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2242,(R (R Z6322 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3050 u124 124),(R (R Z7451 u16 16) u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3125 29) 45),(R (R Z7458 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z599,Z4917,Z599,Z599⟩,⟨Z1412,Z5498,Z1412,Z1412⟩,⟨Z2253,(R (R Z6332 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z163,Z3452,Z7612,Z163⟩,⟨Z954,(R (R Z5051 u60 60) u124 124),Z954,Z954⟩,⟨Z1553,(R (R Z5695 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z6574,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z329,Z3708,Z329,Z329⟩,⟨(R u88 Z1124 88),Z5179,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1815 u97 97),(R (R Z5871 u62 62) u126 126),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2602 113),Z6833,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z501,Z4744,Z501,Z501⟩,⟨(R u93 Z1281 93),Z5317,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6158,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2833 103),Z7213,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3300,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4947,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1441,Z5547,Z1441,Z1441⟩,⟨Z2283,Z6368,Z2283,Z2283⟩⟩,⟨⟨Z185,Z3496,Z185,Z185⟩,⟨Z992,(R (R Z5071 u62 62) u126 126),Z992,Z992⟩,⟨(R u93 Z1591 93),Z5734,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2484 u80 80),Z6632,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨Z1167,Z5207,Z1167,Z1167⟩,⟨Z1833,Z5986,Z1833,Z1833⟩,⟨(R Z2652 u60 60),(R (R Z6941 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z521,Z4789,Z521,Z521⟩,⟨Z1328,Z5369,Z1328,Z1328⟩,⟨Z2166,Z6216,Z2166,Z2166⟩,⟨(R u88 Z2881 88),Z7313,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,Z7512,(R u65 Z71 65)⟩,⟨Z724,(R (R Z4989 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1474 29),Z5602,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6428,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z247,Z3575,Z247,Z247⟩,⟨(R u88 Z1022 88),Z5115,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u88 Z1647 88),Z5773,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2522,Z6704,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z420 1),Z3821,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1200,Z5240,Z1200,Z1200⟩,⟨(R Z1865 u104 104),Z6022,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2731 u101 101),Z7054,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z546,(R (R Z4835 u60 60) u124 124),Z546,Z546⟩,⟨Z1357,Z5420,Z1357,Z1357⟩,⟨Z2189,(R Z6264 u104 104),Z2189,Z2189⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3384,(R Z7530 u64 64),(R u65 Z118 65)⟩,⟨(R Z906 u17 17),Z5011,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1498 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z6524,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u102 Z288 102),Z3620,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u29 Z1057 29),Z5142,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u102 Z1756 102),(R (R Z5844 u60 60) u124 124),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2554 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,⟨(R u88 Z1243 88),(R (R Z5275 u62 62) u126 126),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u103 Z2022 103),Z6080,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,(R (R Z7173 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z568,(R (R Z4886 u60 60) u124 124),Z568,Z568⟩,⟨Z1390,(R (R Z5452 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2224,(R (R Z6300 u16 16) u80 80),Z2224,Z2224⟩,⟨(R Z3024 u60 60),(R (R Z7437 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3211,(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z606,Z4924,Z606,Z606⟩,⟨Z1416,(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),Z1416,Z1416⟩,⟨(R Z2263 u60 60),(R (R Z6342 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z167,Z3458,(R Z7706 u104 104),Z167⟩,⟨(R Z962 u17 17),(R (R Z5055 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u29 Z1557 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),Z6584,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,⟨(R u88 Z1132 88),(R (R Z5187 u60 60) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z505,Z4750,Z505,Z505⟩,⟨(R u93 Z1293 93),Z5336,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,(R (R Z7298 u16 16) u80 80),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3313 u124 124) u126 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z671,Z4953,Z671,Z671⟩,⟨Z1447,Z5571,Z1447,Z1447⟩,⟨(R Z2291 u124 124),Z6384,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z189,Z3503,Z189,Z189⟩,⟨Z999,Z5084,Z999,Z999⟩,⟨(R u93 Z1595 93),Z5738,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6642,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3773,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1172 u24 24),Z5212,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1837,Z5994,Z1837,Z1837⟩,⟨Z2670,Z6948,Z2670,Z2670⟩⟩,⟨⟨Z530,Z4801,Z530,Z530⟩,⟨Z1343,Z5378,Z1343,Z1343⟩,⟨Z2175,Z6224,Z2175,Z2175⟩,⟨(R u49 Z2895 49),Z7318,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3337,Z7517,(R u1 Z90 1)⟩,⟨(R Z748 u16 16),Z4996,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),Z5610,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6440,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z269 u38 38),Z3589,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1026 88),Z5121,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1733 u33 33) u38 38),Z5778,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,⟨(R u49 Z2526 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1231 88),Z5246,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z1870 u104 104),Z6034,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2757 u38 38),(R (R Z7075 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z551,Z4839,Z551,Z551⟩,⟨Z1362,(R (R Z5428 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7407 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,Z7536,(R u65 Z128 65)⟩,⟨Z923,(R (R Z5019 u62 62) u126 126),Z923,Z923⟩,⟨(R u29 Z1502 29),(R (R Z5648 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R Z6540 u104 104),Z2382,Z2382⟩⟩,⟨⟨(R u102 Z292 102),Z3637,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1082 93),Z5147,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2558 113),Z6793,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z485,Z3881,Z485,Z485⟩,⟨(R u88 Z1247 88),(R (R Z5295 u60 60) u124 124),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6094,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2815,(R (R Z7193 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z575,(R (R Z4895 u60 60) u124 124),Z575,Z575⟩,⟨Z1394,(R (R Z5461 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2235,(R (R Z6308 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3042,(R (R Z7441 u16 16) u80 80),Z3042,Z3042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3246,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z24 65)⟩,⟨(R Z613 u80 80),(R (R Z4935 u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,(R (R Z5518 u60 60) u124 124),Z1424,Z1424⟩,⟨Z2269,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z176,Z3464,(R (R Z7775 u64 64) u104 104),Z176⟩,⟨Z980,Z5059,Z980,Z980⟩,⟨(R u29 Z1567 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R Z6604 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3729,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1136 88),(R (R Z5191 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1825,Z5966,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6903,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,(R (R Z4766 u62 62) u126 126),Z509,Z509⟩,⟨Z1309,(R (R Z5349 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2150,Z6192,Z2150,Z2150⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7302 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,Z7490,(R u65 Z63 65)⟩,⟨(R Z695 u16 16),Z4965,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1460,(R (R Z5585 u60 60) u124 124),Z1460,Z1460⟩,⟨(R u45 Z2297 45),Z6396,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z193,Z3528,Z193,Z193⟩,⟨Z1009,Z5098,Z1009,Z1009⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5748 u62 62) u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6666,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z380,Z3795,Z380,Z380⟩,⟨(R u88 Z1178 88),Z5221,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1848,Z6002,Z1848,Z1848⟩,⟨(R Z2678 u124 124),Z6953,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z536,(R (R Z4811 u62 62) u126 126),Z536,Z536⟩,⟨Z1348,(R (R Z5401 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2180,(R (R Z6236 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z7361 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3355,(R Z7521 u64 64),(R u1 Z100 1)⟩,⟨(R Z773 u80 80),(R (R Z5000 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5615 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u102 Z277 102),Z3595,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1030,Z5127,Z1030,Z1030⟩,⟨(R (R Z1737 u33 33) u38 38),Z5785,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2530 49),(R Z6778 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z460,Z3847,Z460,Z460⟩,⟨(R u88 Z1235 88),Z5262,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u102 Z1970 102),Z6052,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2764,Z7082,Z2764,Z2764⟩⟩,⟨⟨Z559,(R (R Z4856 u60 60) u124 124),Z559,Z559⟩,⟨Z1370,Z5437,Z1370,Z1370⟩,⟨Z2211,Z6284,Z2211,Z2211⟩,⟨(R Z2997 u126 126),(R (R Z7412 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3422,Z7550,Z141⟩,⟨Z929,(R (R Z5040 u62 62) u126 126),Z929,Z929⟩,⟨(R u29 Z1508 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6548,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z303,Z3644,Z303,Z303⟩,⟨Z1095,(R (R Z5154 u60 60) u124 124),Z1095,Z1095⟩,⟨(R u103 Z1796 103),(R (R Z5858 u62 62) u126 126),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),(R Z6805 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,⟨(R u88 Z1251 88),(R (R Z5301 u62 62) u126 126),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2049,Z6114,Z2049,Z2049⟩,⟨Z2822,(R (R Z7200 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z585,(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),Z585,Z585⟩,⟨Z1401,Z5467,Z1401,Z1401⟩,⟨Z2239,(R (R Z6316 u16 16) u80 80),Z2239,Z2239⟩,⟨(R Z3047 u124 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3261,(R (R Z7471 u16 16) u80 80),Z35⟩,⟨(R Z617 u80 80),Z4940,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1434,Z5532,Z1434,Z1434⟩,⟨Z2275,Z6360,Z2275,Z2275⟩⟩,⟨⟨Z181,Z3489,(R (R Z7811 u64 64) u104 104),Z181⟩,⟨(R Z986 u81 81),Z5063,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u93 Z1581 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6616 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z3759,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1146,Z5202,Z1146,Z1146⟩,⟨Z1829,Z5974,Z1829,Z1829⟩,⟨Z2647,(R (R Z6935 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z515,Z4778,Z515,Z515⟩,⟨Z1322,(R (R Z5360 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2157,Z6206,Z2157,Z2157⟩,⟨Z2871,Z7307,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3321,Z7495,(R u65 Z67 65)⟩,⟨(R Z719 u80 80),Z4984,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5595 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2302 45),Z6416,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3559,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,Z5111,Z1018,Z1018⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5768,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z6690,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3811,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u88 Z1183 88),(R (R Z5233 u62 62) u126 126),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1858,Z6012,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6957,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z542,(R (R Z4823 u60 60) u124 124),Z542,Z542⟩,⟨Z1353,(R (R Z5413 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2185,Z6252,Z2185,Z2185⟩,⟨(R u113 Z2939 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3373,Z7526,(R u1 Z104 1)⟩,⟨Z894,Z5007,Z894,Z894⟩,⟨(R u93 Z1494 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6512,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z284,Z3616,Z284,Z284⟩,⟨(R u88 Z1034 88),(R (R Z5136 u62 62) u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1752,Z5839,Z1752,Z1752⟩,⟨(R u113 Z2550 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,⟨(R u88 Z1239 88),Z5270,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z6070 u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u102 Z2776 102),Z7088,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z563,Z4863,Z563,Z563⟩,⟨Z1381,Z5442,Z1381,Z1381⟩,⟨Z2219,(R (R Z6294 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3012,(R (R Z7421 u16 16) u80 80),Z3012,Z3012⟩⟩⟩,⟨⟨⟨Z159,Z3433,Z7559,Z159⟩,⟨(R Z933 u81 81),(R (R Z5045 u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1531 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6558,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3651,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1116 u24 24),Z5174,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1800,(R (R Z5862 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6812,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z497,Z4735,Z497,Z497⟩,⟨(R u29 Z1255 29),Z5309,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z6140 u104 104),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2829 103),Z7205,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z591 u16 16),Z4905,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1408,(R (R Z5492 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2243,(R (R Z6324 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3051,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3051,Z3051⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3147 93) 109),(R (R Z7459 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z600,(R (R Z4918 u60 60) u124 124),Z600,Z600⟩,⟨Z1413,(R (R Z5503 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2255,(R (R Z6336 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z164,Z3454,(R Z7622 u64 64),Z164⟩,⟨(R Z957 u17 17),(R (R Z5052 u62 62) u126 126),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u29 Z1554 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),Z6576,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3710,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1125 88),(R (R Z5180 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1818,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R Z6838 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z502,Z4745,Z502,Z502⟩,⟨(R u93 Z1286 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6164,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2835,(R (R Z7271 u64 64) u104 104),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3310,(R (R Z7481 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4948,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1442,(R (R Z5548 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2286,Z6374,Z2286,Z2286⟩⟩,⟨⟨Z186,Z3498,Z186,Z186⟩,⟨Z993,Z5072,Z993,Z993⟩,⟨(R u93 Z1592 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6636,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z357,Z3764,Z357,Z357⟩,⟨(R Z1169 u24 24),Z5208,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1834,Z5988,Z1834,Z1834⟩,⟨(R Z2653 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z522,Z4795,Z522,Z522⟩,⟨Z1335,(R (R Z5370 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2171,Z6218,Z2171,Z2171⟩,⟨(R u88 Z2884 88),Z7314,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩,⟨⟨⟨Z87,Z3328,Z7513,Z87⟩,⟨(R Z745 u16 16),Z4990,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6432,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z255,Z3581,Z255,Z255⟩,⟨Z1023,Z5116,Z1023,Z1023⟩,⟨(R u88 Z1650 88),Z5774,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),(R Z6712 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z429,Z3823,Z429,Z429⟩,⟨(R u88 Z1228 88),Z5241,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1866 u104 104),Z6024,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,(R (R Z7068 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z547,(R (R Z4836 u62 62) u126 126),Z547,Z547⟩,⟨Z1358,Z5421,Z1358,Z1358⟩,⟨Z2191,Z6266,Z2191,Z2191⟩,⟨(R Z2970 u60 60),(R (R Z7404 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3385,Z7532,(R u65 Z125 65)⟩,⟨(R Z907 u17 17),Z5014,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1499 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6528,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨(R u102 Z289 102),Z3632,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1070 93),Z5144,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1757 102),(R (R Z5847 u60 60) u124 124),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2555 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,⟨(R u88 Z1244 88),Z5276,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6084,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨Z2802,Z7174,Z2802,Z2802⟩⟩,⟨⟨Z569,(R (R Z4887 u62 62) u126 126),Z569,Z569⟩,⟨Z1391,Z5453,Z1391,Z1391⟩,⟨Z2225,(R (R Z6305 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3037,(R (R Z7438 u16 16) u80 80),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u64 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z607,Z4927,Z607,Z607⟩,⟨Z1418,(R (R Z5507 u60 60) u124 124),Z1418,Z1418⟩,⟨(R Z2266 u60 60),(R (R Z6343 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z172,Z3460,(R Z7722 u64 64),Z172⟩,⟨Z967,(R (R Z5056 u62 62) u126 126),Z967,Z967⟩,⟨(R u29 Z1564 29),Z5704,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6588,Z2435,Z2435⟩⟩,⟨⟨(R u103 Z335 103),Z3722,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1133 88),(R (R Z5188 u62 62) u126 126),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1822,Z5960,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6863,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,Z4755,Z506,Z506⟩,⟨(R u93 Z1299 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2133 u97 97),(R (R Z6176 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2846,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3314 u126 126),(R (R Z7486 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z692 u16 16),Z4959,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1450,Z5573,Z1450,Z1450⟩,⟨(R Z2292 u124 124),Z6386,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z190,Z3505,Z190,Z190⟩,⟨Z1003,(R (R Z5085 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1604,(R (R Z5740 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6644,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3774,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1173 u24 24),Z5215,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1838,Z5996,Z1838,Z1838⟩,⟨(R Z2675 u124 124),Z6949,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z531,Z4806,Z531,Z531⟩,⟨Z1344,(R (R Z5379 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2176,Z6226,Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z7319 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,Z7518,(R u1 Z91 1)⟩,⟨Z767,Z4997,Z767,Z767⟩,⟨(R u93 Z1487 93),Z5611,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6444,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z270 u38 38),Z3591,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1027 88),Z5123,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1734 u33 33) u38 38),(R (R Z5780 u60 60) u124 124),(R (R Z1734 u33 33) u38 38),(R (R Z1734 u33 33) u38 38)⟩,⟨(R u49 Z2527 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3841,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1232 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u102 Z1967 102),Z6036,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2758 u38 38) u62 62),(R (R Z7076 u16 16) u80 80),(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨Z555,Z4842,Z555,Z555⟩,⟨Z1365,Z5432,Z1365,Z1365⟩,⟨Z2199,Z6276,Z2199,Z2199⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7408 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3408,Z7546,(R u65 Z129 65)⟩,⟨Z924,Z5020,Z924,Z924⟩,⟨(R u29 Z1503 29),Z5649,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6542,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u102 Z293 102),Z3639,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1083 93),Z5150,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5851 u60 60) u124 124),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2574,Z6795,Z2574,Z2574⟩⟩,⟨⟨Z486,Z3882,Z486,Z486⟩,⟨(R u88 Z1248 88),(R (R Z5296 u62 62) u126 126),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6096,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2816 103),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z579,(R (R Z4898 u60 60) u124 124),Z579,Z579⟩,⟨Z1395,(R (R Z5462 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2236,(R (R Z6310 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3043,(R (R Z7442 u16 16) u80 80),Z3043,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,(R (R Z7468 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z614 u80 80),Z4936,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,Z5521,Z1425,Z1425⟩,⟨Z2270,Z6350,Z2270,Z2270⟩⟩,⟨⟨Z177,Z3465,(R Z7786 u64 64),Z177⟩,⟨(R Z983 u81 81),Z5060,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u29 Z1568 29),Z5710,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6606 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3733,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1137 88),(R (R Z5192 u62 62) u126 126),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1826,Z5968,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z6918,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z4770,Z510,Z510⟩,⟨Z1315,Z5353,Z1315,Z1315⟩,⟨Z2151,Z6194,Z2151,Z2151⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7303 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,Z7491,(R u65 Z64 65)⟩,⟨Z714,(R (R Z4976 u60 60) u124 124),Z714,Z714⟩,⟨(R Z1461 u124 124),Z5588,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z194,Z3531,Z194,Z194⟩,⟨(R Z1010 u24 24),(R (R Z5099 u60 60) u124 124),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3797,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1179 88),Z5224,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1852,Z6004,Z1852,Z1852⟩,⟨(R Z2679 u124 124),Z6954,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z537,Z4812,Z537,Z537⟩,⟨Z1349,(R (R Z5405 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨(R u113 Z2927 113),(R Z7369 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3357,Z7522,(R u1 Z101 1)⟩,⟨(R Z774 u80 80),Z5002,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1491 93),Z5616,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6504 u104 104),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨Z281,Z3613,Z281,Z281⟩,⟨Z1031,Z5128,Z1031,Z1031⟩,⟨(R u102 Z1749 102),(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2531 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z465,Z3848,Z465,Z465⟩,⟨(R u88 Z1236 88),(R (R Z5265 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z6060,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R u102 Z2770 102),Z7084,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z560,(R (R Z4857 u62 62) u126 126),Z560,Z560⟩,⟨Z1374,Z5439,Z1374,Z1374⟩,⟨Z2212,Z6286,Z2212,Z2212⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z147,Z3424,Z7555,Z147⟩,⟨(R Z930 u81 81),Z5041,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1527 93),Z5653,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6552,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z308,Z3645,Z308,Z308⟩,⟨Z1102,(R (R Z5155 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u103 Z1797 103),Z5859,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z6807,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z492,Z3886,Z492,Z492⟩,⟨(R u88 Z1252 88),Z5302,(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨Z2050,Z6130,Z2050,Z2050⟩,⟨(R u103 Z2823 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4902 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(R (R Z5470 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2240,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨(R Z3048 u124 124),(R (R Z7446 u16 16) u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3263,(R (R Z7472 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4942,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1437 u60 60),Z5535,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2277,Z6362,Z2277,Z2277⟩⟩,⟨⟨Z182,Z3491,(R (R Z7816 u64 64) u104 104),Z182⟩,⟨(R Z988 u81 81),Z5066,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1582 93),Z5716,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2467,(R Z6620 u104 104),Z2467,Z2467⟩⟩,⟨⟨(R u103 Z346 103),Z3760,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1148,Z5204,Z1148,Z1148⟩,⟨Z1830,Z5976,Z1830,Z1830⟩,⟨(R Z2649 u60 60),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z517,(R (R Z4781 u60 60) u124 124),Z517,Z517⟩,⟨Z1323,Z5363,Z1323,Z1323⟩,⟨Z2158,Z6208,Z2158,Z2158⟩,⟨(R u88 Z2873 88),Z7309,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3323,Z7496,(R u65 Z68 65)⟩,⟨(R Z720 u80 80),Z4985,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5596 u62 62) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2304 45),(R Z6420 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3563,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1019,(R (R Z5112 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u88 Z1637 88),Z5770,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2512 113),Z6692,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3813,Z406,Z406⟩,⟨(R u88 Z1184 88),Z5234,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1859,Z6016,Z1859,Z1859⟩,⟨(R u113 Z2708 113),(R Z6958 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z543,Z4828,Z543,Z543⟩,⟨Z1354,(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),Z1354,Z1354⟩,⟨Z2186,Z6254,Z2186,Z2186⟩,⟨Z2942,(R (R Z7400 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,Z7527,(R u65 Z115 65)⟩,⟨Z900,Z5008,Z900,Z900⟩,⟨(R u93 Z1495 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6516,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z285,Z3617,Z285,Z285⟩,⟨Z1035,Z5137,Z1035,Z1035⟩,⟨Z1753,(R (R Z5840 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z475,Z3855,Z475,Z475⟩,⟨(R u88 Z1240 88),Z5271,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z6072 u104 104),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u102 Z2779 102),Z7089,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z564,(R (R Z4865 u60 60) u124 124),Z564,Z564⟩,⟨Z1383,Z5443,Z1383,Z1383⟩,⟨Z2220,(R (R Z6295 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3018,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3018,Z3018⟩⟩⟩,⟨⟨⟨Z160,Z3434,(R Z7560 u64 64),Z160⟩,⟨(R Z934 u81 81),Z5046,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1532 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z6562,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3689,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1117 u24 24),(R (R Z5175 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1808 103),(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2589 49),(R Z6817 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z498,Z4738,Z498,Z498⟩,⟨(R u29 Z1260 29),(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2083,Z6142,Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z7206,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z593,Z4910,Z593,Z593⟩,⟨Z1409,Z5493,Z1409,Z1409⟩,⟨Z2246,(R (R Z6326 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3105,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37136 ok37136)
