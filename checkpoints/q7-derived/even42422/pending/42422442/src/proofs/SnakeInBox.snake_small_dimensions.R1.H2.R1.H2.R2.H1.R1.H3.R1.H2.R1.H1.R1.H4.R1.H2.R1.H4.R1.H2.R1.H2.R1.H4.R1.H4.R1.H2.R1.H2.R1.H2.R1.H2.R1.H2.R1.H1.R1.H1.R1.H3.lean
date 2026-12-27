import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s38904 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 127556503011396) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 13087604776) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516157) (lf 7526983236581629083676) (lf 516157) (lf 516157)) (node (lf 778315) (lf 105565196386356) (lf 778315) (lf 778315))) (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774343) (lf 13087719478) (lf 127004935774343) (lf 127004935774343)) (node (lf 1614019) (lf 8855401011470265925660) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 8855446073854818779212) (lf 7047258181) (lf 7047258181))) (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (node (lf 130303739076749) (lf 6715326490739862650896) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124496039062568972) (lf 123155906297886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68727060930667) (lf 118756651761676) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12147990677) (lf 10939990040) (lf 12147990677) (lf 12147990677)) (node (lf 65424633258023) (lf 6715326495137909162008) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832836757) (lf 7379562415175108132908) (lf 14832836757) (lf 14832836757)) (node (lf 16309182643) (lf 107763145932836) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1089541) (lf 3375377) (lf 135255500439656) (lf 1089541)) (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 92369446043676) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 138550545711156) (lf 8389369885) (lf 8389369885))) (node (node (lf 110512261243017) (lf 3195205) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 963882483530252364) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 9297915704756752678942) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547813) (lf 76974940848136) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 11745222795) (lf 11745222795)) (node (lf 1071952929991475342) (lf 6715398548333900709904) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1663119) (lf 95668786282536) (lf 1663119) (lf 1663119)) (node (lf 130307900154029) (lf 90169483231246) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834835) (lf 864780749122306076) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 6420241640352802766872) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 8855401020266358947884) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980596) (lf 1949806) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 8560262135479863541828) (lf 11074117765)) (node (lf 1400995) (lf 1008913530592428078) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 8855220867485170778140) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 7527172407557188288576) (lf 15101321375) (lf 15101321375))) (node (node (lf 42332338626571) (lf 3490135) (lf 42332338626571) (lf 42332338626571)) (node (lf 828755251310133384) (lf 1135030262339436640) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259970569) (lf 8855220868584682405918) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 90169080578056) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724123619464) (lf 1135014318145765392) (lf 79724123619464) (lf 79724123619464)) (node (lf 29140480991253) (lf 7379562399781945344016) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679505) (lf 8265042157312772997160) (lf 1679505) (lf 1679505)) (node (lf 62129856929839) (lf 129751902421006) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7895918115861830975622) (lf 10469531676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558569) (lf 7084360455804573614104) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068487) (lf 7896026214343152943150) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986913337) (lf 127556637229126) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 10134560903) (lf 10134560903)) (node (lf 125905692565637) (lf 1008913530995081268) (lf 125905692565637) (lf 125905692565637)) (node (lf 864796144030826654) (lf 7527136358968959959068) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892581) (lf 131954281152576) (lf 1892581) (lf 1892581))) (node (node (lf 95117487743109) (lf 3178857) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 7895891089861657165840) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 8265006123018195828766) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108608430249) (lf 8560172030501967134728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10182836929063844724740) (lf 810731500307120152) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 9298239956233342550032) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069563076752) (lf 7527055302971760164908) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 132507192107241) (lf 127553416003606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 13087522846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288719541) (lf 9298077831044803428376) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287234073) (lf 9298077843139431333934) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711436585662906428) (lf 107763280150566) (lf 1711436585662906428) (lf 1711436585662906428))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 118760544075846) (lf 1335429)) (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 516139) (lf 9297870667660967264284) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 7896125296833490157620) (lf 1810643) (lf 1810643))) (node (node (lf 92918464454791) (lf 3359035) (lf 92918464454791) (lf 92918464454791)) (node (lf 6715398561535624495238) (lf 1008911880586788928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 138552156323916) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750407) (lf 3187075) (lf 25840603750407) (lf 25840603750407)) (node (lf 1062952877763674252) (lf 9297870661063897497616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 13758980293) (lf 6420241649148895789096) (lf 13758980293) (lf 13758980293)) (node (lf 62129722662989) (lf 135249326424076) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47830433718291) (lf 711654507528044572) (lf 47830433718291) (lf 47830433718291)) (node (lf 93696104730989123407855638) (lf 8264852997332330070040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443482309) (lf 8855301941074556616748) (lf 16443482309) (lf 16443482309)) (node (lf 7852679221) (lf 135250937036836) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 9076689898154307928120) (lf 4630585349)) (node (lf 1288081174635470862) (lf 13087637548) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 4094074909) (lf 7084324429206577840156) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 8855301946572114755638) (lf 1810637) (lf 1810637))) (node (node (lf 7379454317793297612932) (lf 3162439) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920724715757726105608) (lf 1135019264605519939) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430036103) (lf 6715389548831227346974) (lf 14430036103) (lf 14430036103)) (node (lf 7047274567) (lf 82472499068936) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 878296495001272336) (lf 11745353871) (lf 11745353871)) (node (lf 1466419) (lf 7895990169053459496976) (lf 1466419) (lf 1466419)) (node (lf 1958111) (lf 8264952085320225423400) (lf 1958111) (lf 1958111)) (node (lf 139104396091565) (lf 118756785979406) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171548823) (lf 918823944650850332) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968320663) (lf 8855211858086892765208) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 9298167914032467279916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 108863999754296) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 9076770970644182138950) (lf 13221798021)) (node (lf 55528894341157) (lf 11677319203) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592311) (lf 7527082315773431414812) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7896125303430559924288) (lf 1843297) (lf 1843297))) (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 1044936279962468488) (lf 1135039055815114819) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12101532535098123517960) (lf 7527082316872943042590) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15503777959) (lf 108860778528776) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 13087408144) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 105562780467216) (lf 64324987297813) (lf 64324987297813)) (node (lf 1974497) (lf 112161460944936) (lf 1974497) (lf 1974497)) (node (lf 132507192090799) (lf 1212436) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 9297969744653746339864) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 100067235512366) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 130856380121176) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11208351879) (lf 3326251) (lf 11208351879) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 12080021539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1441187619047702584) (lf 105563585773596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 9298077857433082495048) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964941) (lf 6198808649475800924176) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 7527172388865490616350) (lf 5167996939) (lf 5167996939)) (node (lf 1080992019110461640) (lf 8707754990291166740488) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268876947) (lf 900827138058944536) (lf 10268876947) (lf 10268876947)) (node (lf 134702322458773) (lf 6346382606463792283672) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728659) (lf 95669054717996) (lf 1728659) (lf 1728659)) (node (lf 1974511) (lf 7969741119849947774998) (lf 1974511) (lf 1974511))) (node (node (lf 10330573028832560971784) (lf 878297596123529256) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 117657945423896) (lf 106115288719513) (lf 106115288719513)) (node (lf 14564384969) (lf 117659421818926) (lf 14564384969) (lf 14564384969)) (node (lf 16980484285) (lf 135251071254566) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 134153707094086) (lf 1335431)) (node (lf 1279072875734867980) (lf 918828892922937388) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1548467) (lf 6715371533333206204444) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 112162266251316) (lf 1728715) (lf 1728715))) (node (node (lf 84122371432581) (lf 3375425) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 12886237248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953940561512599404548) (lf 138548935098396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 9298239994716249522262) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 92368640737296) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480325) (lf 7895981175048344272936) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 107761535320076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447000599) (lf 774708756574732316) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 6641584554839210524696) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679371776148) (lf 8265042159511796252716) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13724936101522781798452) (lf 127554489745446) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 2483200005) (lf 3277079) (lf 9076770962947600744504) (lf 2483200005)) (node (lf 122058542669966) (lf 900815587817930787) (lf 122058542669966) (lf 122058542669966)) (node (lf 8389107741) (lf 8264916049926136627228) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 8265060179407863906358) (lf 14832738461) (lf 14832738461))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 92919941079177) (lf 13691805772) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 8264916051025648255006) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927719) (lf 101164197019656) (lf 7449927719) (lf 7449927719))) (node (node (lf 1224988445433233416) (lf 864770297587589136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12282405043) (lf 7527082309176361648144) (lf 12282405043) (lf 12282405043)) (node (lf 13624729743) (lf 8855256902879259574312) (lf 13624729743) (lf 13624729743)) (node (lf 139104127393965) (lf 135249460641806) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615985488019) (lf 1008895937198424092) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 7379481339386699038744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 7084360467899201519662) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259798) (lf 134152767569976) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 9076843038133824847960) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 819754099167117364) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309023) (lf 98966515908636) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 112163071557696) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 7181017131) (lf 16912769148) (lf 7181017131) (lf 7181017131)) (node (lf 13490512009) (lf 98966650126366) (lf 13490512009) (lf 13490512009)) (node (lf 7047274537) (lf 130851011411976) (lf 7047274537) (lf 7047274537))) (node (node (lf 945853788350218387) (lf 711652308504789016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93091568025198314593222676) (lf 109960827043856) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174915785) (lf 9298167911833444024360) (lf 16174915785) (lf 16174915785)) (node (lf 16040943791) (lf 118757188632596) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346069) (lf 918841536971112478) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543157) (lf 100065759117336) (lf 4362543157) (lf 4362543157)) (node (lf 1777753) (lf 8265006131814288850990) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825560) (lf 135255500439656) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 56628540203047) (lf 864791188308672547) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575609) (lf 8855337961075482624028) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 117661166649416) (lf 1892515) (lf 1892515))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 7084252365015470014480) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980235) (lf 7896125284738862252062) (lf 13758980235) (lf 13758980235)) (node (lf 1080992018976014504) (lf 8707908112678497615880) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 86321931657349) (lf 963853888912908312) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 7895909108658213191704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564352197) (lf 8855247897879028072492) (lf 14564352197) (lf 14564352197)) (node (lf 1974505) (lf 7305739397988488773654) (lf 1974505) (lf 1974505))) (node (node (lf 119307280507017) (lf 900827139132686376) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 9298239960631389061144) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272265) (lf 131953073193006) (lf 15101272265) (lf 15101272265)) (node (lf 16980385985) (lf 107764488110136) (lf 16980385985) (lf 16980385985))))) (node (node (node (node (lf 1597579) (lf 3178761) (lf 130856380121176) (lf 1597579)) (node (lf 120956816359564) (lf 1008913530458210348) (lf 120956816359564) (lf 120956816359564)) (node (lf 1466539) (lf 7895963154052764991516) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 9298167918430513791028) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261111941) (lf 3506497) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 7527028273677414498334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 131956428636256) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671497359) (lf 3539325) (lf 10671497359) (lf 10671497359)) (node (lf 96218744414351) (lf 7379472327789397770256) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 7084333443002902364200) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 129751768203276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 47832447049751) (lf 810737553593761820) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505339063) (lf 7527028270378879615000) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269854576788) (lf 8265060173910305767468) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980549861) (lf 1622086) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 9076897063737167347768) (lf 10000343173)) (node (lf 352291) (lf 918829992434565166) (lf 352291) (lf 352291)) (node (lf 16980123837) (lf 7084333436405832597532) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 9298167919530025418806) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624270987) (lf 3457357) (lf 13624270987) (lf 13624270987)) (node (lf 101716168319113) (lf 14362001443) (lf 101716168319113) (lf 101716168319113)) (node (lf 48933166964745) (lf 6641611579735509680158) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040927463) (lf 127552476479496) (lf 16040927463) (lf 16040927463))) (node (node (lf 149534722326536) (lf 1008913528579162128) (lf 149534722326536) (lf 149534722326536)) (node (lf 16308953267) (lf 7084369458605781860368) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 7896071247040891846696) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007368015970476) (lf 101164599672846) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532423) (lf 1134992876326379548) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558581) (lf 8855220865286147522584) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415255) (lf 98967723868206) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 127556503011396) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 2617368583) (lf 2617368583)) (node (lf 99517145063557) (lf 918833290969448500) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 8264961085922410414108) (lf 12953575583) (lf 12953575583)) (node (lf 1843421) (lf 117660629778496) (lf 1843421) (lf 1843421))) (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234443) (lf 5829855753602429288464) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 8855256897381701435422) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 7969822176946659196936) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004465171) (lf 774702703288090648) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 112159850332176) (lf 99517816152213) (lf 99517816152213)) (node (lf 16175079625) (lf 6641611587432091074604) (lf 16175079625) (lf 16175079625)) (node (lf 1657386792662171752) (lf 101165136543766) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 31337759285257) (lf 1134996726899245086) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953443865) (lf 7527172385566955733016) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973401673) (lf 9298059828740921819182) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 118758262374436) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617059377319) (lf 1008906383028650038) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 8265060165114212745244) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 138551887888456) (lf 1990851) (lf 1990851))) (node (node (lf 7527046286980775231620) (lf 3178869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 85771570872336) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 8265105202209998159902) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1146892) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268876933) (lf 1080947480969371672) (lf 10268876933) (lf 10268876933)) (node (lf 31339772698647) (lf 6198817661073102192664) (lf 31339772698647) (lf 31339772698647)) (node (lf 14161584277) (lf 7527091331768779194412) (lf 14161584277) (lf 14161584277)) (node (lf 7986896947) (lf 9076770944255903072278) (lf 7986896947) (lf 7986896947))) (node (node (lf 119309428007061) (lf 1080956280485314600) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495992472) (lf 6346391615862070296604) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778333) (lf 100067638165556) (lf 778333) (lf 778333)) (node (lf 16913268928) (lf 134152767569976) (lf 16913268928) (lf 16913268928)))))) (node (node (node (node (node (lf 1106053) (lf 3187075) (lf 129755526299716) (lf 1106053)) (node (lf 7969822186296669536392) (lf 783720904101576748) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499763) (lf 7895918118056491204636) (lf 499763) (lf 499763)) (node (lf 680011) (lf 7527172400960118521908) (lf 680011) (lf 680011))) (node (node (lf 79790579942186610048679940) (lf 3408183) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 900825489529700416) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630403) (lf 9298122869240100470812) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 9298167931624653324364) (lf 7047258149) (lf 7047258149))) (node (node (lf 25839664226311) (lf 3449251) (lf 25839664226311) (lf 25839664226311)) (node (lf 846771849111306380) (lf 7084261372214724771856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153036) (lf 9298239963929923944478) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722712141) (lf 127552744914956) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12147925125) (lf 10201096216) (lf 12147925125) (lf 12147925125)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443449541) (lf 7527136367765052981292) (lf 16443449541) (lf 16443449541)) (node (lf 1108019665060905138) (lf 108862657576996) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 872488965) (lf 3408145) (lf 130857722298476) (lf 872488965)) (node (lf 1288063580368977934) (lf 11543085091) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362575901) (lf 6420241642551826022428) (lf 4362575901) (lf 4362575901)) (node (lf 1843421) (lf 7527136373262611120182) (lf 1843421) (lf 1843421))) (node (node (lf 6198790635083801870468) (lf 3260741) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57728185999397) (lf 1008918477656555596) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 92369580261406) (lf 14430052551) (lf 14430052551)) (node (lf 15369543845) (lf 8559919828922833928200) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938911367) (lf 756694357259911184) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 7084333429808762830864) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827015) (lf 6715425583125804515368) (lf 1827015) (lf 1827015)) (node (lf 139104396091621) (lf 1163278) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118207768879251) (lf 864776894858919964) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968418983) (lf 6641602569237720039448) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003799) (lf 9298122878036193493036) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 1998964) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 8707836088069808390212) (lf 13221601413)) (node (lf 1466531) (lf 1080971124630487086) (lf 1466531) (lf 1466531)) (node (lf 16980091053) (lf 9297942725255005323292) (lf 16980091053) (lf 16980091053)) (node (lf 1827031) (lf 8265042170506912530496) (lf 1827031) (lf 1827031))) (node (node (lf 24740957888523) (lf 3359067) (lf 24740957888523) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 15033172035) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745161) (lf 9297942726354516951070) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 9663963152) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 7527136352371890192400) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843401) (lf 109962437656616) (lf 1843401) (lf 1843401)) (node (lf 62129856897071) (lf 134149948997646) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551489900690) (lf 13087506460) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 7527082313574408159256) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 8264961095818015064110) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815065) (lf 129755660517446) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 11208302727) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 1080962877555081268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 7896071240443822080028) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 138551351017536) (lf 1925349) (lf 1925349))) (node (node (lf 95118293082253) (lf 3211625) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 9297843639466133225488) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 8855301933377975222302) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 8707745983091911983112) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182836931262867980292) (lf 819744752580083736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973625493) (lf 131951059927056) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 7895990184446622285868) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 134150485868566) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573011789929414664) (lf 774711505823563816) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107974313) (lf 112160387203096) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288921) (lf 112161863598126) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585126035516) (lf 108862791794726) (lf 1711436585126035516) (lf 1711436585126035516))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 127556637229126) (lf 1597573)) (node (lf 1279055281468375052) (lf 864785690750451747) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 417835) (lf 86871887822876) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 8265060178308352278580) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325703) (lf 3391803) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322024707362447522) (lf 1135012667535654947) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11953940561512800755778) (lf 123155772080156) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564549) (lf 8855446079352376918102) (lf 7852564549) (lf 7852564549))) (node (node (lf 87420906365067) (lf 3219847) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709974640019669132) (lf 86871082516496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 6641602578033813061672) (lf 13758980237) (lf 13758980237)) (node (lf 62129722662957) (lf 90169349013516) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 30238650343447) (lf 878288799225069596) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 9297870665461944008728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832672917) (lf 9298023798844391161900) (lf 14832672917) (lf 14832672917)) (node (lf 8389566565) (lf 1359910) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 8560262128882793775160) (lf 1409392645)) (node (lf 104464276177038) (lf 819750800632234030) (lf 104464276177038) (lf 104464276177038)) (node (lf 8389107765) (lf 7379472334386467536924) (lf 8389107765) (lf 8389107765)) (node (lf 2072797) (lf 9298023804341949300790) (lf 2072797) (lf 2072797))) (node (node (lf 7379454317793767399558) (lf 3211591) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920940896786378440712) (lf 1135019269370642508) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503777927) (lf 7084324430306089467934) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 90169080578056) (lf 7047274535) (lf 7047274535))) (node (node (lf 6420178585566483398790) (lf 810737552788455440) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 9297942718657935556624) (lf 3691421747) (lf 3691421747)) (node (lf 1826959) (lf 98967321215016) (lf 1826959) (lf 1826959)) (node (lf 132507057627309) (lf 127552879132686) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615582834823) (lf 918820090991370268) (lf 100615582834823) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 94568200896536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 123156845821996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 118759604551736) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 8707908146763358076998) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 11678277678) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592303) (lf 8264952078723155656732) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457348696) (lf 8265060184905422045248) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217707533) (lf 3375457) (lf 42334217707533) (lf 42334217707533)) (node (lf 1044936279962452104) (lf 1135039060579942512) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490512069) (lf 8264952079822667284510) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 118756383326216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 734172511369134104) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 7527172381168909221904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843345) (lf 8265105207707556298792) (lf 1843345) (lf 1843345)) (node (lf 16175194343) (lf 101165002326036) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 900809546275553310) (lf 1253401) (lf 1253401)) (node (lf 3825655833) (lf 98966247473176) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 7379562416274619760686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597305) (lf 134154915053656) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13355835527) (lf 3375405) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 12080930868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 7527172387765978988572) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 112163608428616) (lf 1925351) (lf 1925351))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403915789) (lf 6420169578360718196752) (lf 59926403915789) (lf 59926403915789)) (node (lf 12175328511995280900106) (lf 8855337962174994251806) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080992019110461608) (lf 8560262102494514708488) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516339626131) (lf 918823944382414872) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 6420169582758764707864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 101165136543766) (lf 16175177961) (lf 16175177961))) (node (node (lf 84122774184073) (lf 810740302842593320) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107875993) (lf 8855446045267516456984) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564384921) (lf 9298167915131978907694) (lf 14564384921) (lf 14564384921)) (node (lf 1139544861982818492) (lf 7969822193439333613606) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 135253218738246) (lf 1597575)) (node (lf 103914386137229) (lf 918841537910636588) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548459) (lf 7084306414808068325404) (lf 1548459) (lf 1548459)) (node (lf 122060556353738) (lf 8265105214304626065460) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 92918464454789) (lf 3408193) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384489) (lf 12885450816) (lf 1384489) (lf 1384489)) (node (lf 13758963909) (lf 6346436652957855711262) (lf 13758963909) (lf 13758963909)) (node (lf 16443580645) (lf 131955757547606) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387271) (lf 3441021) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810447) (lf 6420241635954756255760) (lf 61026049810447) (lf 61026049810447)) (node (lf 13758931085) (lf 8264916056523206393896) (lf 13758931085) (lf 13758931085)) (node (lf 68726792429645) (lf 108861046964236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 30238650327059) (lf 878296495806578716) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669491) (lf 6715371531134182948888) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691476) (lf 9298059827641410191404) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980549875) (lf 135251071254566) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 9003056044246666379320) (lf 4630683653)) (node (lf 999903581552427150) (lf 900815593925050414) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559221) (lf 8855211860285916020764) (lf 12953559221) (lf 12953559221)) (node (lf 16980353181) (lf 112162400469046) (lf 16980353181) (lf 16980353181))) (node (node (lf 11476770955) (lf 3539273) (lf 11476770955) (lf 11476770955)) (node (lf 101716168335497) (lf 1008923975214694486) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 8855211861385427648542) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 107761266884616) (lf 7986798663) (lf 7986798663))) (node (node (lf 1224988445433233416) (lf 864780748316999696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170899) (lf 8264952072126085890064) (lf 12148170899) (lf 12148170899)) (node (lf 16040681615) (lf 9297978760649094119464) (lf 16040681615) (lf 16040681615)) (node (lf 9298240007368016167116) (lf 90169483231246) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118208171532435) (lf 1080949679992627228) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 7527055291976643887128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610110881991) (lf 7527082325669036064814) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805928259766) (lf 135252279214136) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 9003074076237361938520) (lf 2617319431)) (node (lf 99517413531813) (lf 864790095440904244) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 7084369465202851627036) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 8265105220901695832128) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7181033515) (lf 16912449603) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 7527091324072197799966) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161893) (lf 134149546344456) (lf 7584161893) (lf 7584161893))) (node (node (lf 1220629) (lf 756694357796782104) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 8265060158517142978576) (lf 101716973740197) (lf 101716973740197)) (node (lf 13758963857) (lf 123156577386536) (lf 13758963857) (lf 13758963857)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759301641) (lf 963859941058854942) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339638497305) (lf 7379562404179991855128) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287348809) (lf 8855301942174068244526) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862825528) (lf 135255768875116) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 7305658333200028598407) (lf 3506477) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 864791194952532022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953559225) (lf 9298059818845317169180) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 123158724870216) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068532865973856059404) (lf 7379400270195359711248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1925323) (lf 8855355976573503766558) (lf 1925323) (lf 1925323)) (node (lf 7449976939) (lf 81373255860236) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449555) (lf 9297969755648862617644) (lf 16443449555) (lf 16443449555)) (node (lf 1990771) (lf 7969822184643240591382) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007063) (lf 918826693899681832) (lf 119309428007063) (lf 119309428007063)) (node (lf 106115288604825) (lf 131951596797976) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272217) (lf 138550143057966) (lf 15101272217) (lf 15101272217)) (node (lf 16175079617) (lf 118759604551736) (lf 16175079617) (lf 16175079617))))) (node (node (node (node (lf 1335443) (lf 3211529) (lf 134154915053656) (lf 1335443)) (node (lf 120958896808084) (lf 1080971124496269356) (lf 120958896808084) (lf 120958896808084)) (node (lf 104466222563498) (lf 8264898035527627112476) (lf 104466222563498) (lf 104466222563498)) (node (lf 6510321693) (lf 123157382692916) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001391241) (lf 3522881) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833174537) (lf 13423108168) (lf 31338833174537) (lf 31338833174537)) (node (lf 56630687899719) (lf 7895963155152276619294) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 138553498501216) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 105015105872015) (lf 9297933711458680799248) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 7379481348182792060968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 134149814779916) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84022336846697872777953286) (lf 878300893853155356) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 7895963151853741735960) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9298077842039919706156) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1769560) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074084997) (lf 3375389) (lf 7969885260326791331908) (lf 11074084997)) (node (lf 417827) (lf 963865988708352046) (lf 417827) (lf 417827)) (node (lf 12685058221) (lf 7379481341585722294300) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 123157516910646) (lf 6376054815) (lf 6376054815))) (node (node (lf 909820592747806859) (lf 3490125) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 128105521160357) (lf 14362632278) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259986953) (lf 7084333437505344225310) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 129751499767816) (lf 16577798375) (lf 16577798375))) (node (node (lf 79724190736521) (lf 1080943082922860560) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 8855256889685120040976) (lf 16308920467) (lf 16308920467)) (node (lf 1679561) (lf 8265006128515753967656) (lf 1679561) (lf 1679561)) (node (lf 9298226494919463764140) (lf 107761669537806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813353) (lf 9297942723055982067736) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164807) (lf 7084369475098456277038) (lf 135804116164807) (lf 135804116164807)) (node (lf 1112522164304265398) (lf 134153572876356) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 918841538447507508) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 9297978754052024352796) (lf 12819292335) (lf 12819292335)) (node (lf 1843417) (lf 9298167925027583557696) (lf 1843417) (lf 1843417))) (node (node (lf 112710479093899) (lf 3195235) (lf 112710479093899) (lf 112710479093899)) (node (lf 15772000427) (lf 6420151563962208682000) (lf 15772000427) (lf 15772000427)) (node (lf 15638143177) (lf 100066161770526) (lf 15638143177) (lf 15638143177)) (node (lf 7047028777) (lf 8560117987306438590472) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944596496389) (lf 878296495538143256) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322573477) (lf 117657408552976) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101141137) (lf 6715398563727063498796) (lf 15101141137) (lf 15101141137)) (node (lf 202317723713644) (lf 107762206408726) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 48929945329673) (lf 1135014319085289502) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543145) (lf 7896107267041817853976) (lf 4362543145) (lf 4362543145)) (node (lf 48934106505241) (lf 109962840309806) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 127554355527716) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 22541666230281) (lf 22541666230281)) (node (lf 96218610196615) (lf 1008913531129298998) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 9298077833243826683932) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 8265105227498765598796) (lf 1990819) (lf 1990819))) (node (node (lf 7527046286980976582788) (lf 3277173) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130303739125925) (lf 6346391609265000529936) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 8855401012569777553438) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 101164465455116) (lf 15906726059) (lf 15906726059))) (node (node (lf 12147957909) (lf 1134996726496591896) (lf 12147957909) (lf 12147957909)) (node (lf 65424767508519) (lf 6346391613663047041048) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400341) (lf 8264961094718503436332) (lf 16443400341) (lf 16443400341)) (node (lf 16577896691) (lf 91270471270436) (lf 16577896691) (lf 16577896691))) (node (node (lf 119309428007049) (lf 1134999476013858856) (lf 119309428007049) (lf 119309428007049)) (node (lf 833265998702641304) (lf 6641539521041959993372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 761939) (lf 7896071253637961613364) (lf 761939) (lf 761939)) (node (lf 138554573062336) (lf 135252279214136) (lf 138554573062336) (lf 138554573062336)))))) (node (node (node (node (node (lf 1138821) (lf 3227907) (lf 134153572876356) (lf 1138821)) (node (lf 972878684850667656) (lf 810742494416699427) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 8264852999531353325596) (lf 499755) (lf 499755)) (node (lf 1558297154291384394) (lf 9298059832039456702516) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 79791760605869319544422404) (lf 3424567) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 918839882200670272) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663171) (lf 117658213859356) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 123158993305676) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 3506553) (lf 25840603766799) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 7379409277394614468624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 131951999451166) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 129751768203276) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6641530511650192507012) (lf 13087473688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 7526983234382605828120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564237461) (lf 7896071249239915102252) (lf 14564237461) (lf 14564237461)) (node (lf 2007157) (lf 118758262374436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409359877) (lf 3457297) (lf 135256305746036) (lf 1409359877)) (node (lf 1288081172555022350) (lf 11544059948) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8389140541) (lf 6641602571436743295004) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 7896071254737473241142) (lf 16980386013) (lf 16980386013))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 1008918479804039244) (lf 57727112224777) (lf 57727112224777)) (node (lf 118210990497927) (lf 6420241643651337650206) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 78074452492296) (lf 1892455) (lf 1892455))) (node (node (lf 10671480967) (lf 878294295977984016) (lf 10671480967) (lf 10671480967)) (node (lf 1071961176664227982) (lf 7379481334988652527632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958087) (lf 7084360464600666636328) (lf 1958087) (lf 1958087)) (node (lf 132507057823917) (lf 101164599672846) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87421443301511) (lf 900809546141335580) (lf 87421443301511) (lf 87421443301511)) (node (lf 135801968418967) (lf 7895981166252251250712) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 117659287601196) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 2015350) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 8560262136579375169606) (lf 11074183301)) (node (lf 1351717) (lf 1135002774548742190) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 95667980976156) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 9298059838636526469184) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932939) (lf 3391835) (lf 42333143932939) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 15033983072) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532535098123534404) (lf 95668115193886) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577781959) (lf 101164197019656) (lf 16577781959) (lf 16577781959))) (node (node (lf 1543675923) (lf 10939924496) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 8855301925681393827856) (lf 64325255864357) (lf 64325255864357)) (node (lf 1974473) (lf 7896125290236420390952) (lf 1974473) (lf 1974473)) (node (lf 1648378493627318318) (lf 135249460641806) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 7896026202252887867526) (lf 774708756708950046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362543159) (lf 7896017195049270280216) (lf 4362543159) (lf 4362543159)) (node (lf 9076798002144061571270) (lf 8855256906177794457646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815033) (lf 135253218738246) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113757855906) (lf 1135006073083625524) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1441187619047702584) (lf 8265006121918684200988) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990885) (lf 7896125307828606435400) (lf 1990885) (lf 1990885))) (node (node (lf 112710479126669) (lf 3359083) (lf 112710479126669) (lf 112710479126669)) (node (lf 24741897609229) (lf 83572547584016) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9298023791147809767454) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 7969885227341442498568) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 86321931657363) (lf 864780748853870616) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025317) (lf 138548129792016) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761491) (lf 8855220876281263800364) (lf 1761491) (lf 1761491)) (node (lf 16175194345) (lf 135249997512726) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573028832560988180) (lf 878296496611885096) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 8265105198911463276568) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 8265105211006091182126) (lf 5973286937) (lf 5973286937)) (node (lf 16980549869) (lf 118758396592166) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 129755660517446) (lf 1138823)) (node (lf 1279072873654419468) (lf 864785697394393132) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1414164371881738282) (lf 6346436651858344083484) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1827027) (lf 8855355988668131672116) (lf 1827027) (lf 1827027))) (node (node (lf 110511187370119) (lf 3506491) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 1135012670153392192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 9298239962830412316700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9298167937122211463254) (lf 7852564517) (lf 7852564517))) (node (node (lf 96216999387275) (lf 3375485) (lf 96216999387275) (lf 96216999387275)) (node (lf 1062952877763625100) (lf 6346436645261274316816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 6715389554328785485864) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 91268860657676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 47830836387863) (lf 756694358065217564) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 86871619387416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443285653) (lf 105564659515436) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 101166210285606) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 8707836081472738623544) (lf 2483134469)) (node (lf 122056462221454) (lf 864786790262095907) (lf 122056462221454) (lf 122056462221454)) (node (lf 4094009373) (lf 7527046286976412385308) (lf 4094009373) (lf 4094009373)) (node (lf 1810589) (lf 105565330604086) (lf 1810589) (lf 1810589))) (node (node (lf 7379454317793767399556) (lf 3293511) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10920940896786378424328) (lf 13691543628) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8486466154191170060422) (lf 7527046288075924013086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 91268592222216) (lf 7986864231) (lf 7986864231))) (node (node (lf 1187857) (lf 878300893047848976) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 95667175669776) (lf 3691405331) (lf 3691405331)) (node (lf 1958031) (lf 7084369471799921393704) (lf 1958031) (lf 1958031)) (node (lf 139104127590605) (lf 129751902421006) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118207768879239) (lf 918841536836894748) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 6641611576436974796824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 131952938975276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805995245751) (lf 127555697705016) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1105927) (lf 3473695) (lf 8707908156658962727000) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 11677491246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592287) (lf 8855247889082935050268) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 8855355995265201438784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 16107044931) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8855247890182446678046) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 878287699444989976) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 7896107262643771342864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1974417) (lf 117659019165736) (lf 1974417) (lf 1974417)) (node (lf 132507192058031) (lf 118757188632596) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13745439023113) (lf 900827138461597726) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542185) (lf 7084369463003828371480) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061472918) (lf 7527136368864564609070) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852466233) (lf 135254426697816) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 12080144436) (lf 1368103) (lf 1368103)) (node (lf 175926223028280) (lf 7896107269240841109532) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990887) (lf 8265105225299742343240) (lf 1990887) (lf 1990887))) (node (node (lf 112711552835717) (lf 3342703) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316684945203691532) (lf 6641530507245635469328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1679563) (lf 9298059819944828796958) (lf 1679563) (lf 1679563)) (node (lf 1049465172316979368) (lf 8707836055084459556872) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10537312403) (lf 918817891968114712) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759972) (lf 7379400274593406222360) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 7527082324569524437036) (lf 14430134419) (lf 14430134419)) (node (lf 16175177961) (lf 118757322850326) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715094462613) (lf 878300894658461736) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 9298167903037351002136) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622509721) (lf 123156980039726) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980517089) (lf 7969885243834116915238) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 127557845188696) (lf 1204363)) (node (lf 121506572181645) (lf 963864889196724268) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 7379454319987958022172) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 8855401024664405458996) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3440961) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833174565) (lf 13087801408) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495621) (lf 6641584558137745408030) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 138552827412566) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731956871) (lf 3473789) (lf 9731956871) (lf 9731956871)) (node (lf 61026049777679) (lf 6641602564839673528336) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738445) (lf 94569274638376) (lf 14832738445) (lf 14832738445)) (node (lf 59930162339885) (lf 118756651761676) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 47830836371475) (lf 783715955829489692) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 7084306412609045069848) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098997070428668052) (lf 109962706092076) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139104664576181) (lf 1507384) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 9076843020541638803512) (lf 4630814725)) (node (lf 303139) (lf 900827139535339566) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 9297933718055750565916) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 8265105215404137693238) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3244363) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160359) (lf 1135024764781297750) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 9297933719155262193694) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 108860778528776) (lf 7986798631) (lf 7986798631))) (node (node (lf 149534722342924) (lf 900827137522073616) (lf 149534722342924) (lf 149534722342924)) (node (lf 16308936883) (lf 9297969740255699828752) (lf 16308936883) (lf 16308936883)) (node (lf 14966907023) (lf 100066832859176) (lf 14966907023) (lf 14966907023)) (node (lf 9298240007368016167084) (lf 91268994875406) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118209782145171) (lf 1080971123422527516) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 7895990173451506008088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 8264952088618760306734) (lf 122610110881943) (lf 122610110881943)) (node (lf 135805928128694) (lf 108864805060676) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 9076897081329353392216) (lf 4764803079)) (node (lf 95119098552453) (lf 900818892459933748) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 7527091322972686172188) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802136) (lf 8855401031261475225664) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 90068884478223274941366282) (lf 16913031292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638012101) (lf 7896026205547059920926) (lf 15638012101) (lf 15638012101)) (node (lf 7584161865) (lf 135249057988616) (lf 7584161865) (lf 7584161865))) (node (node (lf 15944596496403) (lf 878294296514854936) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973740181) (lf 8855355968876922372112) (lf 101716973740181) (lf 101716973740181)) (node (lf 16175079629) (lf 131952670539816) (lf 16175079629) (lf 16175079629)) (node (lf 1080995317913796782) (lf 9002893894868871446548) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945346057) (lf 963877533244899358) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639465) (lf 8265006119719660945432) (lf 3825639465) (lf 3825639465)) (node (lf 6510288983) (lf 9298023799943902789678) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 91270471270436) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1122313) (lf 3522861) (lf 1122313) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 900827140072210486) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115624304824) (lf 109961632350236) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 9298239987019668127816) (lf 1925315) (lf 1925315))) (node (node (lf 7527046280383705464964) (lf 3506545) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 8264843985735028801552) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 9298077834343338311710) (lf 1663115) (lf 1663115)) (node (lf 13355938164705535279146) (lf 90169349013516) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10537345173) (lf 1008895936929988632) (lf 10537345173) (lf 10537345173)) (node (lf 9002857885867424645268) (lf 9297861658262689251352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564352149) (lf 98967589650476) (lf 14564352149) (lf 14564352149)) (node (lf 7986913395) (lf 8560117995003019984918) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 918841537642201128) (lf 101715094446217) (lf 101715094446217)) (node (lf 7084382990303170461848) (lf 138548666662936) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 14564270233) (lf 7084369478396991160372) (lf 14564270233) (lf 14564270233)) (node (lf 16913400032) (lf 127555697705016) (lf 16913400032) (lf 16913400032))))) (node (node (node (node (lf 1597587) (lf 3293449) (lf 135254426697816) (lf 1597587)) (node (lf 120958896808076) (lf 1135001672419213347) (lf 120958896808076) (lf 120958896808076)) (node (lf 1548349) (lf 8855193845887406506012) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 9298239976024551850036) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187435657) (lf 3547567) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999399) (lf 13422362691) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 8264898036627138740254) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 138554572243056) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911371) (lf 112163272884259) (lf 96217938911371) (lf 96217938911371)) (node (lf 855780147877691534) (lf 94567664025616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663175) (lf 8264925063722461151272) (lf 1663175) (lf 1663175)) (node (lf 139104127639757) (lf 81373390077966) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84023517546404981246148614) (lf 819744752848519196) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 8264898033328603856920) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 112161729380396) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549813) (lf 1900648) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 13221568645) (lf 3391773) (lf 8560181070686570725444) (lf 13221568645)) (node (lf 1351843) (lf 963877534318641198) (lf 1351843) (lf 1351843)) (node (lf 12685058205) (lf 7527055294175667142684) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 131953610063926) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 128104447385737) (lf 14362001475) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 7895990176750040891422) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 134149546344456) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956873) (lf 1080971122617221136) (lf 9731956873) (lf 9731956873)) (node (lf 8929043885775664726162) (lf 9297978747454954586128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1843405) (lf 105564391079976) (lf 1843405) (lf 1843405)) (node (lf 9298240007367613317292) (lf 118756785979406) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145159) (lf 10469269532) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813337) (lf 95667712540696) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 7379517380278345973806) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913385) (lf 135253084520516) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 963869287243235380) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 100066027552796) (lf 12819292319) (lf 12819292319)) (node (lf 942183) (lf 123158187999296) (lf 942183) (lf 942183))) (node (node (lf 112711552835723) (lf 3309923) (lf 112711552835723) (lf 112711552835723)) (node (lf 11745452171) (lf 6641512492847125954576) (lf 11745452171) (lf 11745452171)) (node (lf 14564270217) (lf 7527136360068471586846) (lf 14564270217) (lf 14564270217)) (node (lf 108807456308923179341512744) (lf 7305793433487435923464) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 29139004497941) (lf 783715955561054232) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 9298167898639304491024) (lf 134702322573461) (lf 134702322573461)) (node (lf 16174882961) (lf 7084333445201925619756) (lf 16174882961) (lf 16174882961)) (node (lf 202317723713640) (lf 108861718052886) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 48932092846101) (lf 10940039198) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543129) (lf 109961363914776) (lf 4362543129) (lf 4362543129)) (node (lf 5973401625) (lf 7896125293534955274286) (lf 5973401625) (lf 5973401625)) (node (lf 1711436585663037532) (lf 134151425392676) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005338443943) (lf 12215148598) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 112160655638556) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 8855401037858544992332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 130303739125901) (lf 6420178585559972954128) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153092) (lf 117658348077086) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1071986469458493610) (lf 107761535320076) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516339626117) (lf 1134990677303123992) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508503) (lf 6420178589958019465240) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832836805) (lf 9297978762848117375020) (lf 14832836805) (lf 14832836805)) (node (lf 16443662515) (lf 1343524) (lf 16443662515) (lf 16443662515))) (node (node (lf 828746454143238280) (lf 1135014319756378152) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845495894168) (lf 7084261378811794538524) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 761931) (lf 8265006135112823734324) (lf 761931) (lf 761931)) (node (lf 16107962560) (lf 108864805060676) (lf 16107962560) (lf 16107962560)))))) (node (node (node (node (node (lf 1204357) (lf 3260675) (lf 135253084520516) (lf 1204357)) (node (lf 972878684850651272) (lf 810742501865848876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 516147) (lf 8855148809891132719132) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 109963242962996) (lf 1827037) (lf 1827037))) (node (node (lf 84122371432583) (lf 3473719) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005338427527) (lf 963875879145439267) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728707) (lf 8855446047466539712540) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 131955086458956) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750411) (lf 3539321) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062944631225090188) (lf 7526983229984559317008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601103884) (lf 138549069316126) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 59930564993069) (lf 134149814779916) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1237015) (lf 734173611149213724) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7895918115857467949080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443449493) (lf 8265006130714777223212) (lf 16443449493) (lf 16443449493)) (node (lf 8389566579) (lf 127554355527716) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 2483101701) (lf 3490065) (lf 7969885253729721565240) (lf 2483101701)) (node (lf 1288081174635470870) (lf 11543273516) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4094074925) (lf 6715389547731715719196) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 8265006136212335362102) (lf 15101304989) (lf 15101304989))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 1080976073842098252) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503909063) (lf 6641602572536254922782) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745222791) (lf 774708755769425936) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 7527055287578597376016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1630351) (lf 7527082322370501181480) (lf 1630351) (lf 1630351)) (node (lf 139104396091597) (lf 107761669537806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985504407) (lf 900827138327379996) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 8264916047727113371672) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 8855446056262632734764) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896951) (lf 107764488110136) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 8707836089169320017990) (lf 13221666949)) (node (lf 29140078370853) (lf 1135014320159031342) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 7379508363183486566428) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 109964048269376) (lf 1826975) (lf 1826975))) (node (node (lf 24740957921293) (lf 3539291) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118005452542083208) (lf 1135039058432458864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12101532535098123534344) (lf 7379508364282998194206) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 9664225296) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 9298023783451228373008) (lf 64325255864341) (lf 64325255864341)) (node (lf 1646737) (lf 8265060171711282511912) (lf 1646737) (lf 1646737)) (node (lf 16175194347) (lf 82473304375316) (lf 16175194347) (lf 16175194347))) (node (node (lf 7896026205551489900678) (lf 819744752982736926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772715033) (lf 8264952076524132401176) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 9297978763947629002798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986683961) (lf 127557845188696) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10134610055) (lf 3457321) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 1135006070465912884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441187619047702584) (lf 9298023790048298139676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 8855355999663247949896) (lf 1876163) (lf 1876163))) (node (node (lf 112711552868493) (lf 3162479) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964965) (lf 5829873768000938803216) (lf 59926403964965) (lf 59926403964965)) (node (lf 7181279307) (lf 105563719991326) (lf 7181279307) (lf 7181279307)) (node (lf 132506789159081) (lf 8560181037701221892104) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 99516071190675) (lf 900803493190197272) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 5829873772398985314328) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990867) (lf 9297942734051098345516) (lf 1990867) (lf 1990867)) (node (lf 16175194345) (lf 91269531746326) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573028832560988168) (lf 783718705078321192) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719529) (lf 9298122867041077215256) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272279) (lf 8855401021365870575662) (lf 15101272279) (lf 15101272279)) (node (lf 16980484317) (lf 127554489745446) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 130855172161606) (lf 1204359)) (node (lf 1279072875734867988) (lf 900827139401121836) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 1564861) (lf 6641584557038233780252) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 9298077846437966217268) (lf 1827019) (lf 1827019))) (node (node (lf 110512261111943) (lf 3350935) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 12885426211) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940559313576148996) (lf 131951865233436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778560549) (lf 123159664394326) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 1433647) (lf 7527028265980833103888) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 7527046293573482151976) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 101164465455116) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47830433718279) (lf 878294296783290396) (lf 47830433718279) (lf 47830433718279)) (node (lf 101717107957927) (lf 6420223625954293252120) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269854691524) (lf 7527172396562072010796) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852564533) (lf 118758396592166) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 4630618117) (lf 3162391) (lf 9002983986652628320312) (lf 4630618117)) (node (lf 122058542669974) (lf 864786796906020910) (lf 122058542669974) (lf 122058542669974)) (node (lf 8389107757) (lf 7895981168451274506268) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 109963377180726) (lf 16980353229) (lf 16980353229))) (node (node (lf 1006739467) (lf 3342663) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335525) (lf 13690830915) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 7895981169550786134046) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 1114120) (lf 7449927751) (lf 7449927751))) (node (node (lf 9346855575561) (lf 819734300642795536) (lf 9346855575561) (lf 9346855575561)) (node (lf 7717969971) (lf 7379508356586416799760) (lf 7717969971) (lf 7717969971)) (node (lf 16040681671) (lf 8264961092519480180776) (lf 16040681671) (lf 16040681671)) (node (lf 139104127590573) (lf 134149948997646) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 963859940924637212) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 7084333434206809341976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 138550008840236) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 129754720993336) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 9003056061838852423768) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 13087653934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309039) (lf 9297969746852769595420) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 9298077853035035983936) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143932933) (lf 3440993) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154485291) (lf 16107724912) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 9297969747952281223198) (lf 15638012103) (lf 15638012103)) (node (lf 7584161895) (lf 129751499767816) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161207443) (lf 734173610880778264) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 9298059812248247402512) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101173961) (lf 8855446054063609479208) (lf 15101173961) (lf 15101173961)) (node (lf 16175194287) (lf 127553281785876) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759301653) (lf 918823944785068062) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 8264961083723387158552) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 7896071250339426730030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 134155988795496) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 13355901063) (lf 3440941) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 13087703092) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223011896) (lf 8265042150715703230492) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892547) (lf 8855401035659521736776) (lf 1892547) (lf 1892547))) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532865973856059428) (lf 6715317483540607893520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 109961766567966) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110232232) (lf 9076770936559321677832) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12147925139) (lf 918841536568459288) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 7526974227183351070744) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 8264952087519248678956) (lf 16309182611) (lf 16309182611)) (node (lf 1974509) (lf 135249997512726) (lf 1974509) (lf 1974509))) (node (node (lf 101715094462601) (lf 864783498371137576) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 123155503644696) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 9298239972726016966702) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980517057) (lf 9076770953051996094502) (lf 16980517057) (lf 16980517057))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 129756868477016) (lf 1335435)) (node (lf 103364630315148) (lf 1008900885470511148) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564843) (lf 7527028272577902870556) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 117659824472116) (lf 6510321741) (lf 6510321741))) (node (node (lf 110511187370117) (lf 3473729) (lf 110511187370117) (lf 110511187370117)) (node (lf 22542605918217) (lf 1080973869248479299) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758931077) (lf 7379454321087469649950) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 9298240000213807661152) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938927759) (lf 3506557) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142112669538808283150) (lf 7084324422609508073488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906480269) (lf 6641611585233067819048) (lf 15906480269) (lf 15906480269)) (node (lf 68726792233005) (lf 127552744914956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47830836371463) (lf 878297595318222876) (lf 47830836371463) (lf 47830836371463)) (node (lf 105015777091735) (lf 7379454317788934766616) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269451923604) (lf 7896125292435443646508) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443662517) (lf 1605700) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9003074058645175894072) (lf 9463472261)) (node (lf 319523) (lf 918829986595848227) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 94568469331996) (lf 12953559197) (lf 12953559197)) (node (lf 6510338135) (lf 117659958689846) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 128104447402121) (lf 1135024766928781398) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 94568603549726) (lf 57730333745223) (lf 57730333745223)) (node (lf 6912794663) (lf 118756383326216) (lf 6912794663) (lf 6912794663))) (node (node (lf 149534722342920) (lf 918841536031588368) (lf 149534722342920) (lf 149534722342920)) (node (lf 12282388627) (lf 98965710602256) (lf 12282388627) (lf 12282388627)) (node (lf 16040648847) (lf 7527136365566029725736) (lf 16040648847) (lf 16040648847)) (node (lf 8855504637150434525356) (lf 7969741115451901263886) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488007) (lf 1134996726765027356) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515577) (lf 8264925054926368129048) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 9297969756748374245422) (lf 135804250415303) (lf 135804250415303)) (node (lf 1112522164304265398) (lf 118760409858116) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 9076897090125446414440) (lf 1543626759)) (node (lf 125905692598437) (lf 900827139937992756) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575599) (lf 7896026204447548293148) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 9298122889031309770816) (lf 1843423) (lf 1843423))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 5756068777307456864272) (lf 11745468587) (lf 11745468587)) (node (lf 13490495625) (lf 8264961087021922041886) (lf 13490495625) (lf 13490495625)) (node (lf 7584161833) (lf 7231952413996934955016) (lf 7584161833) (lf 7584161833))) (node (node (lf 29138736029715) (lf 774708756306296856) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702591025331) (lf 9298077826646756917264) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174915729) (lf 138549740404776) (lf 16174915729) (lf 16174915729)) (node (lf 1974385) (lf 1228822) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846103) (lf 1008895937332641822) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825639449) (lf 105563317338136) (lf 3825639449) (lf 3825639449)) (node (lf 53332287348761) (lf 105564793733166) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338057388088) (lf 101166076067876) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 13745036271623) (lf 3359023) (lf 13745036271623) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 918834384642424867) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1597507) (lf 7896125283639350624284) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 131954818023496) (lf 1925283) (lf 1925283))) (node (node (lf 7527046286980976582794) (lf 3539313) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532865973856010252) (lf 9297861653864642740240) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 91268860657676) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 85772107743256) (lf 1499191) (lf 1499191)) (node (lf 16443400389) (lf 7084369473998944649260) (lf 16443400389) (lf 16443400389)) (node (lf 7852679219) (lf 9076626829067826954262) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280490633) (lf 1008913530189774888) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992488) (lf 6198817663272125448220) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1008925627905540248) (lf 8264961099116549947444) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16913400000) (lf 129754720993336) (lf 16913400000) (lf 16913400000))))) (node (node (node (node (lf 7158066364012550996100) (lf 3178765) (lf 129757942218856) (lf 7158066364012550996100)) (node (lf 990895282651824268) (lf 1135001672419401772) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362575925) (lf 9297915703657241051164) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 131953475846196) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261177481) (lf 3178821) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727112241161) (lf 13423370312) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 8855193846986918133790) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480971) (lf 878285499884830736) (lf 10671480971) (lf 10671480971)) (node (lf 1071961176664260774) (lf 6641611572038928285712) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1958091) (lf 9297942731852075089960) (lf 1958091) (lf 1958091)) (node (lf 139104127639725) (lf 82472901722126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421443301523) (lf 819740898585133084) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669463) (lf 92369177608216) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 8265105209906579554348) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443547829) (lf 1933420) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 8707755023276515573828) (lf 10000375941)) (node (lf 1368227) (lf 1008901984982138926) (lf 1368227) (lf 1368227)) (node (lf 16980091061) (lf 7895990175650529263644) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 138550679928886) (lf 1843423) (lf 1843423))) (node (node (lf 15944059559947) (lf 3424599) (lf 15944059559947) (lf 15944059559947)) (node (lf 128105521160329) (lf 14362894422) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166948361) (lf 8264925058224903012382) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 135249057988616) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731940489) (lf 1134996725959720976) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 100065222246416) (lf 1482805) (lf 1482805)) (node (lf 1974477) (lf 7896107275837910876200) (lf 1974477) (lf 1974477)) (node (lf 1957999) (lf 127552879132686) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 10940022812) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 6715425574329711493144) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 7527091332868290822190) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913369) (lf 118760544075846) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 9597689991) (lf 9597689991)) (node (lf 125906229502117) (lf 1008905283517022260) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 7379562406379015110684) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 9298239982621621616704) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720901) (lf 3342691) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 7379382255796850196496) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 7896071241543333707806) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404841) (lf 7969876220142187741192) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004465157) (lf 810737553325326360) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 123154966773776) (lf 103916265447589) (lf 103916265447589)) (node (lf 16175079569) (lf 7379481350381815316524) (lf 16175079569) (lf 16175079569)) (node (lf 202317723697256) (lf 118757322850326) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 48932092846089) (lf 10603749406) (lf 48932092846089) (lf 48932092846089)) (node (lf 3825541145) (lf 7896125281440327368728) (lf 3825541145) (lf 3825541145)) (node (lf 6510288969) (lf 8265060175009817395246) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 101166210285606) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 40134926016521) (lf 3506485) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 12214362166) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 8265105201110486532124) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 117661435084876) (lf 1876069) (lf 1876069))) (node (node (lf 17043571204107) (lf 3375481) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812884133) (lf 6641539514444890226704) (lf 130304812884133) (lf 130304812884133)) (node (lf 12249052438445024641036) (lf 9298167906335885885470) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 108861046964236) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 10200834072) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 6641539518842936737816) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443482329) (lf 100067101294636) (lf 16443482329) (lf 16443482329)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 11275624488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864792845361676440) (lf 7379409283991684235292) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778323) (lf 9298023803242437673012) (lf 778323) (lf 778323)) (node (lf 138554573062336) (lf 118760409858116) (lf 138554573062336) (lf 138554573062336)))))))
set_option maxRecDepth 524288 in
private def p38904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457c47343a787460e9c20d4397872e106a46dc90b11b6197a147c23f051d133626686e8a3930e7414751c7907a21228e2c2df0835470e11b86b5070609d28e0c2370d6e09d2359c88f115e40e224fc47b0d66167424f51bf8aca173a2dac6c121aa19cc3aa45b18b6a16c430945cd88f21a2c24745cb8b9618342e651bd8bd644ca40ec8c910390ece362806509590ec61d88415076546ee01b813b0f7146e634986eca36f001c00181be91d7000c0e0483191d620c28dac2bf09c202aa1bac25903060dc61ba841106e146ce32184a30b8943e603890f8a36306a432285c89bff05d4316859283bf135434a86e883b307646ff842f1ad50766212841f084235ca0e3c1c71e96076c7d541c783b2077c7a641c3838e003c0e1473d879a1cf28d7d1af23623e1c1508faca3630a941538f7ea35f3ae475882a31d5546b611e804104c546ae22686390bf946a61e983bb079a2f3239ec3df07b62f0239cc1470309198e39e86630e71469e30e80cb228e1c5c17991a5922a21c6479887090eb2464853889d10e9468e351826aa34318b410c45798af2184a8cfc0b101e146763bd87a0a3371dec34f87a0a333103c8cbc6410461465608f801ea3270e641c9841aa323116c1d5518f828e07028c6c6612317198c3aa424d819631e2016c235005a0bac12651898c5a08728c3c18106dd4616058812aa307190c30947b9816203d23dac7b50cda1ee2858d0b10c2546060b69174a2ff08fc148c6c7052145f622b9106a2f7191c1174885920622128bcc7ab17a145de316858d043545d6316821aa2e70c1418682d901e543fe22f90fea2e31ecc3d883a90b8d45be22b8754a27702c40795139a27244ea8b6c24105b2007a8b5c45708e945a62b38782a0ab004433e50398d6e127623d849c8f9f1f3c3e587c920611f3e81c87cf20a9459e34682510f22215447dc8eb11f54596198841aa2c71f043df902aa2c308fc361867c8ae315c4309515f921220628aec2d70639456e35c86ea921f112c233480f921e203c8acc8cd0c9d455e2118468a2ab1eac480c9130faa20464088900a2a718643ee448d88f21232454c909115145467be8f9d05323e2a8a7c2350499453603080a48ae715cc30940fb847e1b0c33e8013051d02de16b80b7025503de07b800501f5422e22e908a8bfb17f4327514b88a2062c113512d889644b28a4c7990f2619f28a3c42f0e2e1f8a8a2c4250c3218dc8a1c6510bfb11ac283c8d311aa2262280c5010bfa141a841c61d0e1a420a056c5a9117e212a055c0ad000602aa8a0c5270b8d44fe05a850b01e944f62df8612906f240c41b513ba02a3fd43e39020a27344e47f987c5203944e63e787c31ff544de341824ca26b01540279100a26715942e445898aee16243094319816e0c6409551318672106a897c331075944b6212846aa257159430951298c52184a2dec51d0a4616f4309512790a6238a892c6a300921262452c8c91149214e4858852a1e70ee45c848598292106a406c80d10b1211e8798846a247095400f51218a4e14941914817909e194440b88d6a21f443c423511f8d3a1cda88ec6c7051d446e11f8290a23305340df5117828e06fa88ac62720d9444e0948322a2231104237510f9236232a886c17f02da007a885c16902f2007a884c6730f41441e16b832288df18b423751058c521642881d0f50ca1440679185271f3143fe3238129046143f611f86c9052143ee3988d94905b23ac41648a19216228287cc6c9051d22f648d88bca1ef20f4466486d922221b287ad07f119943ce48d890c9183235446048bf902222fa878c63121df10dc10e50ed914a232442b50eb8c5e146a874c435218941be318906ea1cf18cc222821ca1cb1e3421587e0a1c71b5c1238fdaa1c30b5c18f50df8d761ba286ec6610f651bc637887c90f963eaa378cfad0f9a3f1a377c6ef0cc21bc27d8cfb11f961f3c7e750db848e3dfa86cc843122d435e05e86ff2189435636087b291e301ec7574813902623c2852c42d2149434e83f90bea1a310d423a50bf885242fa867c3f308e943361f79074a197106419350c981d60872863c2410486106a862c2d70611430e22187310fd543063df87bd1f8d42fe310878d0fc142f62249092a177224c41ec911107942e684c8466904f226409a8815902a209a85bc3f91f2942d6129843b060542ce0918230a163053c11750af912621ee488887aa15b12142438612a1570d4c8505081a1021d7a854c1530f0a164a853c70f05e54296310870f0fc5428e19890a185ae10ec20d509f8c42083a84ec15303c9426e1e8878d08ce1f7c84cd07f1125425e21e8173043542561378f8aa1270cac1c4509187d60812847c6210fc142360bd8206a117069c117508990a2216e484885a91b30414791489b902e226a401c80311b2197a43cc8f310f121de48d8876a10f051c00f50858aca164a841c75b0fc64206477907f9222243a83ec89120f7246c4235079817a0c2283bc3ed20eb10cc23a507388760c12470c65f11c2242446c507188120bca837c0ef20db110410e506b889641a6211846b018e2264833c211108720544215065818e0844831c13520c320f44888822a0bf1114319846f82ea086a236c46f080211b282ec61b0846083a82dc639089a089a32ac0a1040d194e32a85f90ca541661e1844908d9) (ReplayFast.packedGroup 6 0x212a97cc69f09314bde361828aa5eb189c10d52ed88824bb2979c74f063d4bc619b91fca5df0a5c7f349079136241a976c62725414bae184830325d31a7413452e7869e21f448987e0a5cb1b5c3af52e387e6022c10252e18862188437f87e2a5bf05cc1b752dd84a64b6496dc7e506094b66129836ca5af15942e352d581c6439a969d0e5188d4b463c2836e870f09bc1c352cf82f60dba947c665251d4b3639592cb81ce0c22964c64121154ac622f92b0a58f175432952c582ba083a961d07f21c94b061b992bf88320c1295ec5650b1d4aee23a841706094ae63008502a56f060410d52b58c4e4812959c19107114aae95584fea563045c8cb52af8d7e0a2a956d29f03c14aae45b8840a553223c48b52a78d420992952c91310221f62951c915116e140a950c0e304394a7e41e8834a53b1a6c94dc30325330b6c39952978b264a562c79293808e459a948c6990f424a3e3398732a51b11541f09074a51701141315289830e1e8c1d7528784f20c72942c69704c94a0e31390eea503189c10e527f81960414114927d826a49ee412884ca4f3116c8f58326a34f00ec13344d389a6469a843c067210d09ce35b8272a4ef052419e52758d2e1baa450c029114149ce444886b05e549c602082668ecf1d9c0ef526f8c8a08c2936c00304d149ae3be833ca4d301b41cd828ea4cf11548665265805202122d9c51d0b5f16cc2d78612a4c71a5426a88c98086232229ac5310a6949861b18268a4bf1a4c374525d89de1bf292dc331075d49660a3822e91430214450881aa4af1b2414640a980c602a292ac801103e034a929c1f1229949462909244a49f1a84134524d8cc2099a925c43b218949260bd9084a48f068c0a852458aca460a453c8a7101a093a921c0350d1e22828fec56902a143b635c91fc891f1a3c8a790ed091d1a8e3518268a48310d423a8417061148fe01e84d7014d48f63518266a47701840f780a2a47300ec131523790a60efc12752358c861712919c853049d48c603284d3014d48be01e84d9014d48b60b9843d0c62086a441c883071148ae32487fc8aeb16042ba522987d211d2913c2fd244b1bec90b52238c9e21a4466522186620daa90fc6c70519487616f867ca43719ac39952198d8e476a90bc0b305c1485622c89088ec31ae434887610dd5484e41e905ca423104c10e520f87220712906c6230b21482e4549038a41305bc0a85207807a1a5424c5205886e086a901c4590455480622e822aa3ff0ccc0a851fd8eca1ba28fdc6bb23b53ec67d88fd6a3f318c410c51f589321a7c2c951d18c8208b28d3c06511f913c627880baa2e3191c11648e390122182340d1710d0200cc47188a19142123a5edc5d50bc62f6a8b8c6810db9429e8539038a2cf1a6c24c5163828e244289bc7830cf942f606a801ea167189c10c50a7915e218c13950658eca1bba7d8cfdb053a3f5248dc82d000124460e081c508ba2426323823092071b2425648fd8d7a12b2479c1d123a12396363917091bf08d48b348dd885a419246ac42f234d234e21790a68de31bc47d848c9890247d239ec4630e79231e3de9162918b08d489b48c38c624322128c23504a1092e11a824a849f08d4127448b88f2122a248c479092122ee1dc90bc84ef08dc13b4273846e09ca44ec45f2165128623d84a0909f22744274845913a2112414c89d105122e646a88d2911f235445d483991aa20e216ac88f05a9202e447880a9013232440448ad919222b245bc8f3117122c647988b090cf23cc433482591e6209243ec90310f92196481886490d3244443448079222201a45ac911116d1bd648d86f49117246c445488192362202275c8fd09d5200648488008deb239437a465f91be197a446c8dd0cbd181646386049117230c3024869918a1812275c8b509d51036446840c900f222c20642d590d20b52000c80700012016402800090032004000480990120002405c80b000147de02e849ca36b07ec8da43b389060eca8d1c23d234500b6344802ca073017481c50d188ae434218cc06906310b8612082e0851b08fc146428b847e0a2a135c23d04d509a611e826884cb08f41324267847a099a144c23f051112b624184ac867b090c19e4263847a098a847c431211d12662408498875301b41d450fd80e243f2892c4812249430e31790c2a3eb144c24c51f38832105c1d651f1803e19bc14651ef8aca17128f6c19f003d0c3627a8612860f0c1c209830c8a331a6c28c50a388b6428a431c88f10c547ae1c7841aa23b1b043d843a9847e0ea488e51e98c22173a8f3c23f073a1b1c14551c9847e47222c5d0bb08c915e62c58578a3cb08dc18a8272891f11e42474275846e09d2148c06d047e0ea414851e38242007a8f0c0b50c25472636391c8a3bf1be430945c18fca1cca2ddc5c10b7515d62ba86128a6b14d430951dd8c52164a444c91b11121032266c6bd0999476e3bd87b0a3831a4437b87610e6d07de0fb90f980720292359c05d0d6647022ccc23f21f116562ca86090b311ace3598862a3b310d418151d78d761baa8eac6110c1e17128e9c4550756104423a51d180660514247819d113e20be484882ea39f18442e245198902010c28c436186c20d5420d51cd8efe1eca8e5c77f0835457e8bd918492170e4420d45198a321262266c695099916ee2dd861291cf)) (q (ReplayFast.packedGroup 6 0x112485c547382a61e142ca536b8bea4daaa38c63b045151be2268228a8db11040778308a8d703f41185469a8a6322aa33c4252646235448c8409113611aaa32c45d0835518e129940d06d5518664592b7887a4adaa2fc19928bb18ec11350818e1a42049a2545b91365082a2cc43b030203bc10f53458e1a4d12a2bc621270551562498594a8a7429431090d9270551461ec846ca89f096c33e544d88320c2a3a5c0cb05e51d1e3a3874b0cf9512e21e821aa893094c16554478876097ca22c2d70609510e0658714a7ef1d243a6867ca4ff114c93f5307884a4c1a9f1c68d27ed015602a93e2a70f15949c353c18c764f029cdc62f27354cc61ea9330a5bf10f496f52c588524b1296cc43b25b1123e01a848ea41f05349074bdb8bbe2f6a16ac23905a913ae23e84eaa85710b49df540b8862502a9fec06527f909ce02e8272a67f07b499f52a188824a8295bc62d256d426e22c9196a05f109484d47cf8f9e1ef43e287c3205d4ffe323942a871b1a741c6523d86ba4ffa903c0492479136626c9206920701c448151a38092468aa20c459273d50fe13e90e0a77f187c9df543d8c3e11a485d93bea877186c21485e30c9e43dc9d75439a24a14641815437843a4eb407a543584360874058910ca86705fc10f52d18862188441e907f041e4b448475431887e05ec3ce836ea85f09e48c8542d88421192383c7110e0d500e30f9402a857117c0948232a5ff110497f542981c64d2aa13c27d0e9a4382a12c18b20b5508e31b861b0c9d50861ee846ca83f06ec90040ad815a089aa0ec3c108d949ee114927b026d506e21e846e923702bc015891aa83318ec0c68226a82f175c329541589da430c39890eb060e1a7c024879d04d1504e3239411823208c2943c45b250d503e0d3845d0755503620c841104a60c12a05c62104215026034917ea80f18c410e5405902e08a2a01c0c90421500630b8650871b0104180826a87170e34203838aa7ff052493553fd89a24f829fdc62909da4912736c5e50bc6177473653f98b6e1ed29fbc349049d4fd61f982c08b9b1a3c01a85cca14f039c39948a780ba429a2e6c5cd0692229a8a7c0350d1e453a82ac01320a94fce29d8732a7a713549e950a78d6e429a9f8c73301da1cd2893d12711894fbe88187e2a7db14448924b3180822cc2586c69116194fae0228594a7d306bc1004b318d3a0c041334b15962a034459853e7a112453a9f2c04106094f8e25a849ca7c304fc687c037014d2ba66878ae8a7bf01b41cd82889a1f343c0638c16a4af188421887e2969741f42344b1980e2495a587c871112d246e48d8160961b1dac3754af396962bcc0688b1895d32ba458780d116194426884873490af1a4439b866b0dd11246248885691c3011447053dd81a22c4a9edc5eb09594f6637b9160a7af120424184e2a7a71a6c9e953d584ba0c0a9e9c51109314f463f2858ea79f17442c853cd89b61ba2456c861115a12829e5cc2b0192363a9e4c03d007216423b3c6b90ecd229631c84048923229424853c7890614e29e2c5470dd14f0e22684688d03130434053c1831a08929dfc0d104214ef613c83eb05914eee0bd83f104054ee624384830b8d4ede34d86990b1d4c1e30c9306a76b11a44428894a767090411f831ca76318b405c8612a75f186c96253ada1ce00fc9b053ab836606e400f53a98aca17a42c848e186d24d923cdc2dd06451c6639187190cf91e563ca879b0cf91c5603d81388e0f1c5438388e0a74f117432281bb045d4e9631b8e58a74711740d3822aa74319140d4822ca73f19140d4822ea73b11740db822aa7371c9c28d53998c364e0a9cbc61b270643dc32753958c364e0c9c9d0f70ca14e468878652a71f194c09a938d9052235a9c5c07f02714e26075821e880b08a417bd10f0c9d0bc617b840505e14e1e2f5936aa70b03f429c51e98c8647a429c5383885a031c10853818c72339a9bfc4590ff94df613c832091c3238436e53618c664d829bdc27905814de62099370a6ef108499353658d4209aa192c63326c90c86192841706414dd605e937382ea46829a5c43d26954dc608d874f0645451e30b880f228d4dbe2a487f6a6db09e41d8536b82ea16429b4c27923e60c7a9b3c627212d4d960b99360a6c703948735361888a086a998c78d085e1c3c3ef8913122a21f44389330a6bf1b1c145535d8c3243929adc2cf11a94d662b68150a6af115c86753558072029a9a9c43708dd4d460348288a69f0b3c38880d105e54d3627a80baa69705cc10b53498d3a099a968c15325a14d1e22b90cca68b18743f1534384f60a0c1fd53418e2239aa99fc39b00da445a99ec77f24ed4cee444886b05dd4ce62018384a66f1a741325335886e45d2999c5030c02192a998c24705de102c1a6532f84f20c7a996c26526571a8434e87eaa65303948785327859e0bca992c24706994c8e30e9146821f13d408753218506464298fc80911191c6e392871b0cf948a622a9228a63b046c18e531b8f1a4bf298cc3e708e94c5e32588b912094b9e19583bf25cd4c460709310a62b0f34233531384a60daa988c0d7003d043e08780baa61f094c160530d86620dba985d0b90fc14c26386930788ce4c1684c87e2a6074aa427e53018dae1f5a97fc627222a086c01f80d902ca007a97ec32b25cf10ac97352fb910a) (q (ReplayFast.packedGroup 6 0x10ec1f783b71d360b8c19f8a7b218e106c6a78007004207147c58eaf1efa0a5c1258b9d10a201f49058d4109463e626a7c2d9087645b49d5814706e61e147c58eaf1e923df414b8b9d1a5e306c6a581db22aa423a53dc2e3067e04b405580a3095e001c010803d038a128c7c58f7d1f2e3e6481c868f1156214c128414386ae56741f683e113ee10ec12e8363083645b40a181510c1a08ba0a1d59d025a0fb41f7825d01461a140a1890894833e2c79183151f411a1668e88f1176d050e096959d07da0fbc12e80a306c60d941ab83e113ee10ec74d8a410d4a106c8b682f905f6050c07e8f8b1d5e3d247d18ef91f3e08dc02980250d0a4404296847b1f421bcc53d909500f62f3a53dcc1b0f0e02fc98f4a4184ba08f421d887707c2106c16c916d2756053c3da913686af56741f683e113ee10ec1f78e9b025a090c20c833506660d541ab8353060a0c0c53d94e1148129ee8af822a948327dc0e28645046202c46a749f7948229ec84a89f69a9f007c07680431a9e198433584a727e21dac3b186cb0b7216526a7cb0d0e3645446a78c1aab5700dc05155a9a32a08aa423c8470fb93b161ef8ec4ab4f181c30585389e8b2c64136828b25ee4d7c14493510d7e01b47a28deca9db34746e183c91ff61eac8f48de49e8b3d14153810519ae47a41e48cf90f563fea7a2cd2f2a323c7ca76837d1e89569627685389d8b01ec76242a79d4a53b41538f3eab4701840df55a1816e461418448f5908623d2acfc4190605567621d84750ff1566e01b80a4ab331b1c034828cab2f017c0539595800a04aaac9c4df0ddd3e4636a875c9ef746dc03080a285373e44150829b1ef53e4675682951d550a767c8829d05363ae27c8cf91054e3ab2a48c6650dd54ab621892ad213d353e2188209292243646a75591910220eaac7c4e50a05563616d86fcab17054c10155458c8e08bcaa28230aa0710c4a815589aaea397247bc037060520a641488f6ab0f106cac2c067016d560e00381c4ab030a1418f557f88b211d2abec323063a1b0cabdc063051d55e6144935100da08aaa70c0d929c155de16582c300c645faabac4630ff155ce37f875eaae30ca41b954598c625162ab7d1b72475444e16b9112aadb117c85054478e4a511aab5c0ab1d5d444e22f9112aad303a4181556783160e22ab2c187045d558e05e947aaac301f42f281e8a8f718b4a3d555fa3ce4bdc87e828926a2557603691e8aab711241e18468aab3062c7ab54a7a13e423c0a994a6aaaf10641b95555884a1f82aa9c89108d9444e3a79112aaa31054199954fa32a08c2aa6c62b0fd5552e394940caa931054a18554784a60c1a9f4c3e527d155160cf9194aa87041409a554185be1bf2a91d52302e654149b08e9aaa7f2c3c9bb437f820a0dfaa9ed4d9280554ee1f28331286154e61ed8f94aa47548c3fe5537818e3be2a9ac25906d554ce12c8370aa6309141b6551d8c5610fca8e552f8892162ca01552d8dae3e72a95d2af1f39549e0649062aa47548c1f29526aa531e748615527aa46541419894311d35548e71d84492a0a322c21183c508d2224c41e9522aa4b108ca015523a8063a6c7429521887e547e393862f2a3b1e743f5551b80861642155c26f0555546668e8105193951a6a348e98aa2f1824308851aaa2b09141b8551387b611b2a88c2432959353e6a793451a8d543e14290e0aa1b03f4191550ba1b2502aa81d07f107a10ec31092d128161f8c20c80bd2a0521de16d841a86ff41ec43b837f111154264478500a3db06948f6550780be029aa82c7db0ff152a607794a8aa071bfc1845501833e47f28cac125232953fe12982c2a9fb081c1008061014d37fe2f585651bfd53ee03f94f98db60ab2a7bc6210fc553d62298228a3c7049c8f154f386664282a78c621086253a410754bf824652faa77c25d02ee0dc29c4c17d271153b679c93511fbd53ae122836aa8e304142299470a9d3436484754e790e22102a72c17b06d5538e8c280030f715386074801ea9bf124c9d454dd82d605f400f54db8f0a1f52a6cd0bb08d5535e0d393fea9ab41f423554d3889a0f745a59418a9a30dc49038594a30f10f48c354cf8896113465f54cd82f60dc2a65c19103c9532605e940aa98f09bc1e08fdea98b1064209921ca9872f940cc8b88a9831064209836ca97f047400f53c7890a4f1aa5ec22f21620712a5dcbcf1c6a063466b54b9866a1e0aa5bc36d06de011413354b59026225a50cca17143219f2a59c1e5296320e444c54af8e1e3662180c43b030218b410f830106e11bf627986fca95b0ccc00f437f862e0dfc11154ab885e1884a2b90d90fc552a6318821e96632cc41b954a78f0a0dcaa52c17b2905205640a8898a9470c7ca518322a943086ca50821ca43b431c90e841aa933112ca4c51c980d24722a51c069051d528601f80f4a93f087410d803f0f71527685d846ca9370b3418554998892370aa4bc335083544de11e836504be44daa4ac6650cc21edaa26d44d06e5524e20d90c705b619f2a40c43b290152466a394031835523e5a5914aa91b00540e2548b817a04e2a44c6310a2e0872a43ceaf1f1652160318288a1570b5c21d90ab0605520e24985f50b295206182947f86a6106aa3ec70f1f3d51ee0c0821ea86b18b4a1a54798ace163a3a5c7170e9551de16d925ca8eb) (ReplayFast.packedGroup 6 0x1a1419143998d860a3a1bfc0fb10d60dfc19883e1290e10fc618863326c2439c1b387eb1f46489420d83990ffa3e943b587bd1f3930c6a43843f01f621ac1bf83e10ffa30c477c951f049930c6435837f07c204b407d948718621ff2a43c86b06fe0f843fc512b8c5e145c3f54ec18c5244aa68ecec11d7129ee27a94a086ff29ec1bf80fb0ffa34748738ef90a7e0932618c43f1861347695b80fb14f60dfc3fe843f025a30c6a8f80f694f721ac1f783ed14f601d4a438b739c76354c1378dec94f7354ca768a7a849b093461880c91b310dfe1bf84330ff10dfe3fc837f01f621ac1f783ed2a6611645b9860713ee0a24ace80751a39567643583ef07da04b475787f50a8a02aa5b9cef9043a5674aee80c716e601ec60d559d88b204b475780ab22f648ec0308007007200f49d481c4aa6703eca998dab01963a1487890a086ff0dfc07d92b7025a18a407b4d1d9d5e29ecaee959d1a3a0b3c46a86291a8d0dfe1bf87f8ab3b56745f6544bab5600dc00680f086ff02f41bf95d9289605f40b58459218e553aaeecba700f6344aaedcbcf00f634baaecc7f501f604b429f80f686ff03eca998e5d06fe36aaa99c0fb10d60fbc1f68ded1b562fbc1678e9b085e54cc680553faa7e574a126c0c70499558e21e9562a71318c421e9388a5671eac95955d78aca165c2c985e90a3157562b68612aa6b10f40be9534aa9f191c856954eaba7108423555d18f3a461aae7c84b2b9b20dc0f255cba0fe208a552caa3154a007aa67d5c924e20daa1bfd4cf084211ac4488ded059e0dfc68055c986d61a841b755518c8e5542a32c33128c921ae95b886aab8f20dcad9c1e52b5b054c9b0544f8302461c1b88335289d52de1b6869d296d567603d8d50ab130b0c1658063223554ce082957506fe354c410807b026121ae4358c8a991318ac39387ea90d7322421f95ad1bda567421680c7059e21acad99588aa2b05dca994c89991632243fc4e3980ce06fa644cded086656b407d95c71b52322421682cf2b120ca44358e391b520b3c227888890d710b441d886b041654541765589885a0db41b7824502a65622ae3cded086656b4218959d018e0b3ca2b883b108221c4176824506da56ce19483312b662222ae2c3df00f607a2ae1c16f06dd5626ac4820aaa2b054ca8a55c180be028a301c6030b5156fe85d9420ab7b426423555bba132423aadcc459046138e61988e38ab6f1b543af55b587be079a83ac45920e956b63ce95acab67113c71d55b18c8e422a1bfc37f1c7556be36387b2ab5b1e14ace8c8b1d3653a6a749456ab3b03ec6d55589a9ce0bb2abfc45921990a8e1518fe6aaf3069c1988d4f2b320ebaabac4531a0132266d480c71911428664580c71b55301665880c718090a7614e8eb11f1a0a7c7d6414387863e5207dc0fb02864284aacc7290ff94e1645a88250a0604d42729384aaaf00fc8b940ad8c7602b2830d06102714a7e94f81e8a5df4614001913aa41718cc9b083670fd542860a1843b0f3a55327edc1a522e10a961528fdb25de3b32152cec1053e0a947ea4bb780be018c18e46858ea60a3c18e435b83564c82143c41906b60c1207dc43b028603ec1f6847507da10ec20a841725b903ee6a98143050e1a1422b82d729021c7c39787ef07c242843b08335176e456c07d9150976f0a1c342845705ae42ac1f7812d063e45f403495ab24151a166a9828707c20fbca7682872ab20f841f78143087629ec5db86850fca1d8401c95572a3153b613694ed290d2ede143955907c20fbc53d868504ba00dc1834a7b9d5e29ec03d8bb68d0b0a1c096923b22f61a123b0c43b06a61d82760cec105323b0aaacc471050f434414355198876097447b54ed80f62fbaa70c6c30ea90a1e21d957f050d0a9e43b8754850f3404143928d1c750a1e6a98377050e09b487e828b25ee4d7c9a88289290a1afc03682a7020a53b2a48c6bb29221eca7a2c0c90419050eaba81431e8a115c72e54a78c1e4fc606c80baa7ab10c4a01531f8e9e0c827a2d5751e8a39728afd19522e14556218909ea26f054c0f04f45828611c43fa8143082e10ec7a282530ede0c127a2c14308aa44dc22c94851e8944de0a1841708761fd489b8253060a1dac1615137828611546e1c2871c751bf638d86fd0cf90a1e6a990951bd9050eac48dc307da0fbc8af814305ae04b48aa8287226e354c905c8f117dd45560a18dc307c20fb416b9155294544de21d95ab226d457e0a190e122ab1d3c3fa5137a7aa028a6e1d0d10285353e19883aa828755d4ace81431cba09b41f783ed07c25214144935100da55e48af94871e465464082807b1711350603e85e503cd050e0a1958899af10c4a53476185f6106a0a1d59d02861a1634283e107da0fbc3b08dc322aa017c7919519020a425466b476180c2019c6a7468588760f841f683ef025a44dc3428d4106060c1c05b87611b87370c5db9559197d1d865208f230ec24544a8c4d41825a4614ad58d4122bf34746e18bb7197e01ec0c58ea88d0b0fbc1f683e1226e04b412e80a30d0a455653d8b9d1a5e556464e5137825a46dc0df80a3002a04ac6a7c6851a8329eca8c8f228287050c32389f694f742544788bce93ef08bc033823082874adc0a14357887605f407482168497028cad58039042d050e8bd814306ae56741f683e113ee)))) (q (q (ReplayFast.packedGroup 6 0x52ea9c3c3cb03cd0e9e316938686330c641d356bb87ce0fb419e56afacd65abc33e559580be565405256b98d3a09aaaefc06d223538e6b588e38a987577ca6143bb877634bc69483b91a755ade95b83f8aad30954ab4563181d205c410b414d874a0532b14d6312c5122ee22488baad6b3be4757812f1e455ace0f7822ead630054007812aad5f415400c812aad5b090c00d801103820ed27a9c2c3058202843744f17868a0d0c7a94f0d9e1a3a8414f8f16829b0534b5456ab87e2096404a82c0ad531dfc19e52fb88a24beab53c12706415a1e9b081652d0e4e8ab52c2471a755216144948500da07f2b51c0fd27455a2e31881712d15586e0d0961aad43191cab2569f820a5a76b488134a917522c87354a9888252a2b10c18b2c4157660f095d9044536a62208da8ad371b5c84054338c5a11040749432ad3303248309402ad2f01b488c569588b245eab49c10524f54cde9539337235a468c945944aad2302f4873568f848e3df23efc70f0fbd5a3607e94aead1703ac10c5689883e10846b75687a75a52fab42c1bb27fd01ce2548072ad0710943f15681a1ce4eb4a1b87b90f3559fe2b58612acfb18b49224fdba32a3f6c00f567b8f461f52b3cc4511c7559de1678427100d59d630e90e48fbf1e343ef556786560ef4ab341f789ba07daac4c6610d3a562241cc839069d57c60a9834ea95f190caf84e81877a0d3a6d4c1752951369e6d38e831b521c4474b4da79b4e1c34a574da79d02369a858c647218e18c446184ed2162553ab39c3cf293a4b12b21c5652c8559c6221841aacdf09e41f5940ea1a710a486948bb877222eab36c2570585526e122949aacd7005c008812a8e871d0c367875c87130ef41c456698dfe0c1ab33c6cd00ea0b12a65c5dd299557fe214815d2bfe4b12b02c4312c09599601f8184acc7435c44947818f0215b419e56618772578ab2fc4430e6257dc861565d82a60d2ab2dc3390759596613c965788b64382b2ac4d101491e0e2b78782aca71884b1f433b8676106ab28c015000e03cab27c01501e5593616b8129250d592e29f87fcac93108c235564788aa4c62a9ec4232a79591631585650bd614d42e356438bd6164a857c32b077242bab20c42b268958fe1e7858b258958f612a8095059558e611e823f058515de323862f09da184c85690c30e6215a42bb963921d558ee01b80f2ac7303b406e81b72b51433e22c90ceac6f188484f48e388f6238ab1ac4491c7558ce0c681e4904f209c236487f858621fc164563187a20f5c5ea562f8dfe1e143f5562d8d420104135562b88ae4c623c7c77b0f651e263c4878f0cbd58a66fe83dd178d589e323840f0461589699394e7277d51ae31a946a86830d0417648e380ba238c1395623ac3e4a1ab10c451110241ec1c2822304da03f418e561f883250baae6d5cd107d434e86988932c3b0f44234434788620d1ab0dc337285d58662b485670679585e26e85f6ac2b0c7c2098474ac2703f4943487f80764d9241cc83910fd58460ac815f101544267cf8fa30d324422b07c44d08d50e861d0831cac1b0cdc20d55fb8d2e09a2956c15d25594ed60d786432379427eafd90be868f20f483f909f068e423a45dd3b51175582e1228306a1af10c4310883d20fe435ab04c6ff25c9581e01c8184ac0b4f5486c9344a8bf1144a2f56038f1a53a2b00c6610f41435ea0590d70fc51a8e41e820e8093012435155ff907e21f41a552fb833218ec1c492fb044d42be23290af069957f634987a087770eec6fb83cd1c4d0eee1dd83c11bf957ee48b8843258957e6003800f014557de18483050082493aaf5c4d10b8d52de00b800901e544ae64487fca143121c240858e86ff1e74a5b424d808200fc1b541438f563a3a07dc37f0ffa14fc0a190a121ce03ec1268ef8a1434adc895437f828603ec1bf90e721423be21bfc37f0286115c21f80fb025a57ac895863326c20d9c1aa87eb08360b74a449436a25703ec0a1843f025a03dc895879d028557d621082eeabe7191c8565583a99e560c07a55f18a72128c2b055ef88420bca37cc6f90a7152de21f94b70fd5576e21f800b0f2a55be1b7804506d9533e006800301e951a600c800b01e1050e1bf90ff0285512e314851b0c22165a7d7d51f00760daa0a1c1431d3530163888fae8287050c3fc4b8982e6533c9a54143a51a050a125c07d1d6d050e3fc92b701f6050ca3483ed07de10cc1bf80fb025a36ac5c495db1d5e3014125806300be4c7a602d5db1d5e04b462c944b2a6d2e2695b83ef07da354c07d812d2ade2e24602807b1df2512c757556f97de04b40c5807b1eae55bc7575523a36e45320a1d5232bd6050aaf6d1170435050e71d8e5d02862fbaaf5c37f2bd310cc8b55523aa4643341bf84572a47548c72e4e818e2e3a02af3c5fb0b51579616e80db09e1578e2248464abc30b34193491b8862427c48d940aa8d351a46d555df8322062c67c55dd82a6087aaecc837109557262f48565220b124c88255ab85ba4d32acec241047e0c7a990c2832642019c19047bda3c61ef2a99c56d037d4696279924491a710bc38788d3234a1f7a7ebcff71fae0bac787551f86d6572413354eda34a0bd2a43c27d064148963a887530cf930c62b285e90c52124c2c741b7836e06c400f486b8d0a01b418e47bd86421e6c141801e8d0b) (q (ReplayFast.packedGroup 6 0x3dcb5a9100965319245948ae8a2032c7457c942b16b12ca63b88b29059251241d497430f0610cc3f78475088e5cd4ad3853f212e03dc63d85d102f607f40c396b528fe2c2a594d755086611d420a95e9251a1fbc3b883a92e8614fc2e892b702f631eca42829d22022c4257ecb2915f95dae3218538a9eb0414a7a510199463484082845322015da66d793d5186d5d9e0828d20aecb118420d576385220b12bacc6430b8d0ea61d4908d2eb15b5630696d4aec301bc256575f801a000c07856fbadf61942baec63927255d6e4668650aeb315145a68f9aae2b164c2c8879f17b7010c24c4b4d8bc6177c5ee4ae195c22b7c2eb8b4c87535d541f783ed07c215143b897150b323e6c5ed86430aca4b5c1d485c49dcb400425a900a8dfb19f416d86fc9dbf40ec76f8ee51dd55d5e7668ec709663b22b95d72b0b2d5d0e3c1864712aa1924adc87f8a52b4a54308860b0b255c86216820eaddb10fc3f556d9882a103c1b651cfa39e14e2ae1c6532aa3141c2364015802a001c07a54ef847a5d0a9dfc6330fd541d632487f88f071da49df853f0ede1e0c95b94ee8f074efc3c1876f0a7e5d3483a86492aa12b862f08ae0a79701a49e555518ff24adc9779240a77f41d43c1853f0a8a14ac3b785270a42547432487f92bd21924a8e87f9086603f4a7192bf251a11d420a955106de15cc8468e392e424efaaa8c17b0aea38e4b908f9aa77f194c466883d20fe4efaa99c43b2a660db41b8824303065542a99c43b024a047c11e825d232a5444ae1551f8862362a83ac78320ea5d52a3dc007066605bca8f52bf887a51ea126c0f304ba4afc126478381fa1e0c95b97550fde0fbc1f083ed0a7e15143b787710a4e31eca9985d10ca6233441e907f277e53bc9a897512e654efe63d96d9277e4e0c65b88a508a235faa99d6ed1f362f6c5cb953322a15c262ef9708a41315a490457558c922ba2b84c5e315bd1e0e324878307de2ba63fc89558ede54723c1d2b70252191c1db80fd0c9214fc2a2876f0ee2149c290951d0ff210cc23883e107da08bc9a8818715d25c242e885f70b721b2c96087830ca6233c41b8955123e24945a8808103cd4b061839173007e15cc960478384be1e0a4aad75112aa27c4ba9c07d03cd5d467578f9d053e3e2a574d51d256e5c242e88c7b15d15c26b7697091f351e5e19a87968f0710ec08f823d04ba0d4c1b293ab232a21dc3da8782ae9f1fe4ba6c7292a395d2e0218594ae93121c33c866f0f661712ba3d4dd043553be21d812105ae492c182804101e50a1e21d825d29de0a1c1b55745890e19e433790458f66173a820c423042140ee81d9041096a4112ba1c24106093b962598ee4a07712ec260903a95c3174c57057418f72085ab6cd6d9186d5cfea159729907a23343294c6b8bbe31aa61dc5df18755b6663e93231921440632988a5119a32849688bf695d303dc77c8eaf1f3a440457484bb15e54f2e9a8921f24b52ba632988d1104a2ba49c781372db201fc9e553bfae5222942008b59163a4efc57c56d98ca62344412813700fe2374b6c8c6aae7b06bc6a754378c66439c0589436aa67190c03491c92abe17142e581292a655cee21f920aae7331a472880c916913fae7b9903107063faab9bc7ab1ef15cd622a845721f95cce69096df19450a1e21d8286a87b10b4a1e5731887e1e543f547838f0619f2b97c43d2a220dbc1b6823d29b95c5e14885c486c70d8cb8b572d88a651fa923c569248d5ca6b948afaae0b08f4b82572ba24a0dc2b94cae728562c1ab93c0c917f15c962ef8b04ae4718e440b8224ae434b5c5ed571f8932002433e571d995650ac5fe5717a24a5c5a904c3332411469e34e91a6a48f0ccc923571b8c720bdc1125719807a1262b8bc3650b2d2ca6590945f16515c36892970caddb0d8cb7657159f363e747578f8b053e2e5ab89c24d01e55c463cf836c98f7186430d861718f51e5e3cb9168ae1f186430b8b56ae1b16441b4858eae170014001812a8ae715fc2b94ae9a71e2ba406480cb18195c268a88b96a92710eca4957078bbe17546365705847e0b02b81c83d28554b0621d92c0ae030edc23456ff884610842128c34adfb019401d80a6adf7443c113547f8c720bdc1134c018196031c600435f86be51fab7ccd7716724e5c6294b978bc6177c5cb56f78832104c1b95553a0f6554ab7ac1a90bde171ab79c2951ef95bc630c9554addf1594922851d0b8d5bb689283650b295bae30c86171c9d5ba621e94ada18e52b420d54ff87e253fab73d09908d95b9631c888a862b0c5480c55bd884a56f4aaa56e39e2a0bac7ec56e18c721134a0256df88a62292b6ec3c519515b6e4448890adb3032c9c74387889e0e1ab6bc5d51749101631c844d08095b563088538ada71dc437856d19172194ab67c5e30fad34fe2ea85df1a7d5236006948cad9b471ca2f56cb82324e82188c45306215b26a1590bb2ba55b1e22e9412ad8b1134680562581a21c44b1256c1831a177422996c0acd3114ca0c52e986120114974518b850a1d4c190515ba2b61ae48c554f7886220f483f940b29ee02f4b3456c38bba0634b60d5cf283145d60a99174a82318b495043858c8e1164a084311a0f62204444822306220e1298ec279263957c63c295f0ad7f46b49458216ad7b106c1c7831ca98705d410f54bba986) (ReplayFast.packedGroup 6 0x3bc28d4a1b93c204145274a1394262a9c38b8a1a94271c343878a12af33150cbc54f6d9eda4022bc5d03d153d49be22c926ea57710d495d515d882e0c0a86cc45722b940f681e978b096e4364257866f0cce12047aa8fb8af17120486c84831f69436681e84b1097a120c86c8fc0a07b436481e8fc6ae93181c10d503da07a12cc2408fb6a07b120c7df503ba07612e426184bf20793b8625884b71dc13b9e25e8ee6adf70da418353f39f6e3efc25a8eb6a79f18e422896faa78f18b401789b50fb619d4333853b0e6626b4955c70d1f3d47ae22f8230a26b1964309402f805e12047cb402f805e436489a84b31f3944d62418f98a1b312bc33786671eab1dc43744aa1a1b24552530c33108764c4a1d4c3a92855296e1f2973c93eb1b6403f875d026e1cfc07e93c692df18d4328493d93a24f5249bc2390476201a48ec4532f3115fe310930324ad00be54f802f0be25e2a017c02f158900ce219833107c24b42017c033005e063e29d8a9e806715fc01988cd107a41fca0584fb24ad00ce31086530ca21744ba4402f953e188449e857f153e188424088cd119e20f483f883722aa502c8479257006600bc3c286ff23d6227c2e885f50bd243944b78aa114b6063c2a3893688ef03f49e0418fa2aa0554a0580bd02a6247423b9457017e284c4009781226a063cada89f493a3032495549398142138a2bfca9f1272151c2bf493992ee24e454f86212816210441e88b7119a194430084ff0a7624f6328863513a115fe4bb8939153e15fc29d893714c2151449e4a61886218845ab93450e1a1804981457f817a298406480c70afd298654f87db0cea199c3b793f28aff2a7c29d8977127229843038a9f0c42120450989d1119a47ac26e85f50bd216044b78aa10c6e3d542bf943b13ea5e0452d4f5580f63aca4e8c483090e194c32892c70bc618e4550896f2dea2742530ca6102a6455441e8845119a2464329908f0ba21e148504a618902121c530891711724f3c3294a618902121cbd8908e92ef195c32c90ac927325dc54f85470c421f6c3338679090224e453080fb21ca1e8448b85951086054c8aa4977953e1f6c33386790cb6151c49c8a6101f61e343d085f504120074005848112ee05740c28f54af6b5ed43274a61927203ec53057498c6a18e4bda93b9a772120cba481bb13c15ed631b8abea3d720f483f91eaa1b3436492b578b8902121c311978b0b225ece3c2815329e15e2e24084872f155ec63c28596af5f1bfcbd6c0bd2a17542c92b5473939a452c53a51eba11e51cc8aa4f6da03a16947b64395872a47aababc6610cd61cda041c12f01051b7634186dc9dcb3b94bab57ab8f3a4b3a7e2c42f0e1e18643f14f65886e50d2343c6990fca4672017c687005d3d767b28f5d0b423f127b2c59f0b3a3d928fad1f50b215ea623a84390fe942e621890b924ad123632487f4805f00bc2465261808a4982471c23711c55e9e4318276891b13ec24652658982499242fc8fb10bd2d8634f908496af1c349f74b5596ae2d8438b8b5496af1c443878b56af4b10dc10b57a38d721b0c162435986b249dabd0c9030a3a4912bcfc44d083e0cac232831111210e8620c83a0af330414bcc579d889a18e48a1579b885e1c3c9f757998c721864a025797878a578abcac64108b208babc9c18b22960ef4ae7512989da44a2128c0310d1a0942bc8c05f01491abe3578802894322a4250578f9efe3e3414b8eb0af1b536482e578b8c46163abc4c43723115e1e308860b0b1d5d7e31e92d69a1f5d7c68757858bc6194abc1c18b08a251fa842c6230bce4212bc0c43b04a65132bbfc6210c9643d484751dfa76e477c39951c7a38e089aa0cd2c5238e5062967c33107ca4b3abbec43524515dee3ad881311a15de61e89774920b241423457778c362be2482d6d1113123064608904a4bb1c7492e5775aaa24b1a396c72d0f321faabb9c41f2c395dc631b85d50c9d49b6214820e9dcb3b9426084bb1ff90a2e14582890cc249b2bb7c26304ca000c330828eaedb226c2364f458c3e3d129b5c62d26d552162119484ac370facb0d551587e25452a80c1692a014f8e01893e2a75f10a49d755ab824256aaaa0c7512a814b7621d92dc91e711e447953ef8c324fba4a7c9d30bae253a9fcc42327f15d9e3b5951caeab112c2248dc8adaf178cb6b43159e7a0c547f25743885e1f82b99c42d0421557e223841aaa3f18e46515485885a547a07cc00d000603e28f8c23f23e14fe62c58210a48f059c92352c18a9a09328b4c6190c363242880c6390c6e33f283cc7831616193c465907b15ca452c59f424d8ed20932594c1052dbd1e0e31c8b0a875343649914365889a50621b1c06d231d0d4e41e940b017a10ec184841925a1097e968940b083241e2126c64915d209341f683e116521dc41d485d10f06192429f85450bee4adc32988cd107a44048be955f04be5d44588425f88661dbc3c183a90ba209341f086491652151495b97430a7e1fbc63d8653119a20f488094ef0bee190c9e3877106c614749fc84a725820d4c1b2825f22d21bf21b1c3ed07c245f4aaf85652b4e0d8c8a88ca32ece5cca126c64915d22ca42198475082a0ea42e887830c9214fc2a2876f0bee4adc3218653119a20f48809241049a13d42ba857306dd2ca659483ef2ea9455e2269156a203))) (q (ReplayFast.packedGroup 6 0x194c12688cd258629ba48fc26728221fbcbcc42a3a71a1932133c2a3138625dc56282670546248448f898f0c3625a4466883d275e25344968929085a083c0a997cc929b25dc562861b12d2233441e93831451247e0c78483090a256c4a6891f0c364e0c46e883d01fa23344b78538931f0a8cbcc492192ee2b14490861b054625a4466883d0a82603a4b4c26712ee2b1432886530c6a18e42e893b912e524d641e88cd2f09248615189c28f770f5c3ec473b87c2496a151c2a30f76248450986670cea1cec7cf49218a9a0a8c3168437003252823ddc2a30c5a10dc00c94a10c5a0a8c21b86750cce1fbc39b87eb0a8e4d842c3978a85474ca4316843704ce25dc56286670026002c33c90ef04364adc05e815304d61eec05182a30fde15443b887a1214217447d1865311a2233c4128837124246bc1db8935123e4e2c4b4493583d2020403d8934924327b43c689fc8547004c133932900161eec05184370c5a086c8778517017a42b431a892130221fac2c3903d27ae0a8a490c66f0cce1baa3ddc53b0c5a43bc05e9329215a18d413387bb207a0a8e49a82a312d11eee994862d215a4adc3dd84370436054c490492580fa04e2490c2670016004c052866704d618d44bb8ac5090612042fb864505960f9c7728a568f7719bc3338771279a1dc43378481090e163c29d925e8547191c4e642959f62603414a82a284cf249400586671242099ca2084590cde19e4323908b0f76004c00e800b003243fc8f889f514023e247c98295052e3eccb598ebe92830fa40d383b092733bfc7c182eb1f8524969a997990fde4f144bb8ac526a6250422b97a912ee2b14337866712421bac0058267278a063c00983e9051e0c848a880fd13ca2494bf7898e92434d4c49c8921278a25dc5628459128328d44a08948924324e41f986670cf241dc23a84390f4224824c9c619131743942ea880e924310e49e28977158a2484a20898b132600bc31b8ab6931710e44dd97df1335248649094690cea19bc33386792d5e262cb5a863900ea264c53a89969327186c01793932fe92486bfd89209283270c5148a1b11b924e64ed89390ee2604249cd3c507e6115cc039469128240f449c8935134e54dc50749398906120449c4941aefe0fcc22b9807128200bc33a86670fb61cd49e29469090612044da892113261c3c80f8f192006403406584b3135a14ec4d3494187e6115cc0389411376276e21c9356928317449e28977158a4d5c87f843913b628844a08639272d5dfe22b83f30fde601cbcc55438f1a5dfa9e2c6670016550c04d83f3278a1dc41659819268e09aac0cd54307e6026c33786670026002c16582c904d6499c88d53c5b022550c1f9809b0cde199c009843926ae48a488d93c50591550e33780132a8610e4914828f0a9a199c375800b04ce45445005817901e3f12aa1c54d302151ce3c2833107c2461a51ac61b138527c62f18ac4939b27344f889772f0a2b124f8c8d113e22094aa18a3493e3063c46588d120f62094a398715026a27c407e937cb02b178c3275813886e48a2c08c9770fe9603e4e18ab1285628a2c06cfdf05323fd2c05cab1138603244a4424d8026002c83b80a3049960261f490d0831f1da40c757d38902121c0ba97d2afb31744c0457cbae524ebabe1c2471e1547ae08b91ea95971134ae94aab8c561ffa509ca13159628843888aaaaf4f112c235577baef6194aba2c40908020bca4faca810f562afa294d7a7115d063e0c7865b0a5115ce2428481090e15d42b997ca8a531ff433786750eaa2b14c068529031e27d4c058acfaf861fd24fac53b21fe2b142e884830ca6232c468907b104a204c4a48a9f159e27844fa863914025f64540845128be089c55f81872e895f6694697d8b01b14a42a597e10fe958962169624af332b5401789c2a78f18e44f0418f831e5e2c56a8529278e42b20c7c18f0a525f0a0c7d03d031e5e64562978b0a8e602e00c800b01e619d4337875521fe2b3c4f089c31562252431c960528022b54466883d0a5250aca0190ad145210743f390c4b01318b48505807886e11d2c02c44d2c91600e21285fca0fb0d9483e93c2b003475c8a857ff8c2a42b2bfec61b08465e72bf1c619084a5e72523c4412fc528f64cb802f148d27564ea96df14795fee0178940aff322dc46842f78bae0bdc1b257f78a0e11a2bfac94127322882bf3d7031199262ebf3898aafe741eca2f57f1a5862332b68d6d1122d5fbe30d88dcafdb186430b8aaaafd71934bf4d0f7275d50662299418afcf00bc4ed5693af062612887d14b221e5e1253ac4532d2525ce2f185d512e5295e53a8a57139a25a42f19792afcb199c33c92b70f415f8e07190c4afc318ac8564aa7890a12043958aa6afbf1e347d157dd81ca4afabedc72928895f6622b866700160f9c13c847521a2104c135831f05861d94bd45099a1324f0abebc4450f415f56222821eafa718b42cb57d181c64afabdfc4332f7d5f3e9a2870d122a22dc28057cd8902121c3ce97cb8c56165abe4c4b51d714bee19583bf0f564beabe3c48509021cc407390eaa617109498556f58c8a5bd2be2c62b0b215f0e31990aca81b503496c57c1a176083abdfc33107c20dbabdec33107c211541d557bb81fa0892bdccfcb1f565ede1a28f84af630a6cbc7499b886e10cc4cd4aa78c62) (q (ReplayFast.packedGroup 6 0x48616b80d902424d32263c5a5098d407e37f951ca00742144498fe982a620f48aa4fdb83d252c42344815902a04e27e1d07b20b53ece2b291b289fb5fe427e4fb1883e594a7c9c641232e002c1174f65889a3d0eae782269e7f0f74212907c85ff20f483f915521521f82029c027052e014c9f3827485f70bec17f841a9e630df41bc8fe89e333dbc1bd8f669d7f025c046801e9c3b02c401f800a9c1f08c4706c40f043935ce3ce95d72a3935c61b8920728952e46a4e938295ab1894320844504364a049d69197045e02c4005408382ba0f3ca4e820a8047013c0118082959f1094b074ac58c7a47ba005c00b210d2afe005971e956f002cba34ab180165cba553c00b29251bf600586fc953f002cb984a998016544254ac00b2a652a0600594ac94df002cb744a57801653720dbc00b036d293e0058fda9487002c8f64a3d8016457a51ac00b2d0d1ef600587bc9453002c9124a218016513a3a3c00b0e8d286e00595a89427002caa24a0f8016478a500c00b232927f600594be93eb002c90e49f1801653124f6c00b286927a600593d893cb002c97f471b80161c6a4f0c00b27ed276e00593aa93ab002c885471980161c623cac00b0f292736005910c903b002c98846af801645b2355c00b22c11a0e00591488cfb002c33e401f8016007a150c47b0d5d021635580530542009c40e82750d060f2c04246838d0648dc40d481d80a61a0c150802710ba2184429881d049e0f5c04246ed85821bb24e1c13d2a0d26ee4dd8eb509623aca4ddc4bf09723ed24dac00b1ec907c603181f101360ebe90f83af051126b64d689b51ada1c346b849b58e2e1c3c70649ad9c1e35cc3888e1c934f1a444cdc76b0e69265e3b886ee89431284428498f827e566a4c2c03900c207ac05249778cc21ec24b9c4230c365d74108496f879e41f24b4c5650bce163a4adc00b06120c14058912292931064209836a9283091c17848eb8016037c85e477b8ef62e541e88b908ef70f5c1ee8d248ceb002c34e93d88ccf001c47545a38ef6596a243c207072207fa240c3cd08d900be0b99312803b168c4454013883e4c52005c01d0902121c005801326d65e62009c00b0cea00bc4f08977158a007424084870c564dac2fa85911386054c30d975d20b9002e4bb800b153e1ff481e85d1158a194c466883d0a9a14fc55886170cce004a017c949005e250456a49498cce270a4a0c62b2be51f16211861b2285004e4e180130ce91cee21197968cf3045c9d14667a56e0074333867908de5f5cbe9467580162a5200ec01d0cea19244f889848ceb002c54a865311ae226ca1089848cdf1864c014485ae9a1ff2009c4230422004c05e8209090a1204bcc939b3015120e90988cc84cf107c1e78468849b10948d5418f8c8a47aa00ec9771589004e3fe800b8016099c4bb8ac5031e00749e38651119641ec0098969123e27841268a4f063303f4520424d8452114c52740138026270c00e89e1001625dc562801d278e1944466883d119641ec4c2914b275e2a049468a6e8017002c1338977158a185430c861b0c2e4a844d697c7137500761c2800a8027099ca08800b9292002c9a9800b04ce25dc56284850902004c30a86190c2e5ffc3218ab101de14ec28d85f70e6240f454c40138016004c12689770c8e2b3a009c977158a004c9e38319119641ec00e89e0863325dc3288ac4803b25dc5628639031e099c8be80fd123e10d42418487045208942288187130a2a049e08abf0c860c642e7401392ee2b140c786750cde199c24184850cf25abc29c8643130a25ccbda88cb20f6278450d93c113a9002e0058977146a2b12005c977158a004c9e387c50016099c33a866f0cce19e44c289e11386178cbc197eb150229bc1f090d12d5e286c4ad8f308027191cbf09798801719bc33a89410cf2199c00596af0f461f140c78483003a004c242898512de14e432189f5038215ce22a873a80171f144c2894100161e8c22c8483090e25bc00c89f52f3219142b985c480330f84897400b88b2099c21a866f003a004c005801922364c648f8496f92ee2b1453789c3129b178cbe54941831e099c48f82d708ae10d4337801308ea25041ca828e9283115c133843508ea0b5c00e86792d76106a3e2c267031e1f144b4891e8f8b253433780130f8a0a344b787a3288225044fa496f8cde004c3e2828d031e19d433386792d5e2904337824d0cce1bac521952d13d11f164a68267086a0fcc867866f0cea19e433396af143609343378f390f821f143e38f431e7e3cf426d925e929b25344b4c267086a063c337896908ae0b5c9ab9809294525a6133866f00265df488d494d9f4a2534337867928821ec24a6c18f04ce247c7d2866f0cea19e433396af031e120c242894c92b7063c3378483090a19e44a6d76b0f61247e22b90e0849b19bc33c824d12b61ecc48f944113ea3e9248fc24d26a6247c3378675129a19e433396af0026256c88d87ef031e290451e495b849a5df4133494d849a099c21a818f0cde004c22b90e1129a48a4147494d84ce0934496c43526ad24a607183029243062c9e7424d849a099c21a845508ea0f9c500891f1292004c005824d04ce10d422a847507ce028c757807b130909363f79799049a5f94bec424d950225dc56287ef123e099cbcc8aa72fda2b54b4989e108b2) (ReplayFast.packedGroup 6 0x904121841b086610dc23997051246278c39a492388e6248c4f1c23d047e5ec2491c4732e0a27ec4f189230e1e1c5c4fc855713e53cbe05e9067122d322608b831c934f431c644823d047e454433b89a6991310cc334867b191227ac4fd8f218f425f7a644c4730cee58e44d3c9a71f3d2b1e0ae8f4894df08fc11e93f48e6b002400b812d01e24ee439a49b78f1a26da532c241048610d420d4a6394c61e34563493f94be1e34560492b927e1e344954a558e62110ca774a3b88b228e621c90c69467245448c8871113657bc2048466937726ec9f9499186862642517c6770cd241bc220873329dd27be2de91ce93a7026cb8249c98cd2002426589ee933711344ee4991868a53c24a7c63b031a3d92270c991019626a2163c4292c7d0a5e14b83bd0772259214bc95f0786294a07ac61b14bd021609680090022005c042899b058e1e1407a8ab114a903d653582c70f0a266c042812d001208f400b89c9139603c407a8631052e17a424992bc852f04b411e808513360b1c4e5894f052e27243c284e08ddb111486344e18142004400d84e10dda08840e089d289c31384b1c49d38ce208fc33d87b107611bb6004801701e203d411e97b90a7a274c10990c708ba1bb24e9c0170012515407a49cb9dea0d1477d49c9825a00444cd823f0486253c00480a5281e0b1c4e4925303d606bc4e5845b2461272e11e87852f7204b433480092cd6299451981051396274c2e98a2f13ad28ce3348009146628ec2e98a3f145f16544f7c53d093127264a7812d00120044052823d13360b1c11f8243281e04b48c8966b14ca0eac22a80850012005c4f78a2f020a28e44e44a659e4a0d147904a2f8012005c5178a3987a2417c0788efa929f0a5c4cd9704858f266c14b8085058e28e2376c94f13ad0b1e20782c72e0a137cb1c42c7825a19c4334823f047a299437682c694cb00240088017014a11bc52a4a39810a04b400480171f4628e452ac0f11df128e611f899b04860eb4334800904820044121801714de106c222919c93370a5c334867b07c628e43d0899b1f4528e64cd812d0012005c042829707ce3be407880f50c624d8422290c708ba116cb358a390af644fc30986572c9528e60968009002e03c407a84450cee19c411f8c891e5e1d5418c8a4a933704b40048017010a0a5c1f38ef901e203d43c2899b088a322429e87fc93370a5c1f183eb13361e140968009002e02141f38ef901e203d43188209076e0a4c4f78a5314ca11b444a8899106e22e451c81532ac2295424991b51f3617c42f48a5f140e29728dac5d10bba163c2b28a5c94731e140968009002208f451c8a5500fa1794ba980a51d563a9c01893e3028a215441681629473124c9d4859514ba17c452f8a078c325dc24f7c78d15a1279e37387f69337257c3c6897a932b281c4ab815d13210a5e4ff8297130f4f147ca473593d627ec334867b0f421e347834297825a0ddc14b89fe853727ac3c689fa810b08f405e829b144a032c4c3808527724f1c4f390e7086e10f44fd89ef13d6254c225902e810b261c0968735044259ac51280c70196021405e8009002247e4792812f020a3ac451c8995133646d405251f9930e04b439a82212cd6289405e800900220facb5a80a511b2266e065853b14711cd64ee8647144a031c05e93cd144a031c06580bd155a26fc27686770cd218c48fc85790a3614fc39a4987944a031c0658085053602f4338823f0cf6116c87f89ff13364eac4c389cf26e64fec3d896ac9337116c11e83e7133648ba9e6d0e7137d4eae5568a91084226fc9b993fb130241f455d499b8cee19a4b1c84750872266a918c3ad0ce219ec3d84085944a021411e922f9f3e254e1758f7c810b0a6c91792311d5e4eac1db823f047a1db41608f8b1efa3e744a9807d01094eae06380bd0cee19a439b873521ce4eac03e853b134948c609686770cd2002400880a5014648c429d8736a4630edc91853c7817a4ee4a0389f2a4631b9cb1c522fa6ea031c4df51b5847e090c31891f9043a07ac20783aa85370a6c0968377052e3e52479c1a70f620ed214bc23f1f1608f47be823f22a20a4c0048011052e3abc91d91b5014e028c918922f1eae3e6c25781f51f323e5c02d859f1e921a3c479429b852604b411f8009002208f414d80a709be45429e2c23f047a5bcc7c553b993c6031c4c653ab9296031c4ab438986560e229cdc45b05ae0c8c220841b066e0ce433a80d901d2007a9b5c09504aa0b02924c79d2491414e13c912ea06f032c0648c368f831f0481687bf206d1f063e087c720a527a619189e906394c5639887f4a623166448f4edd9dc23b72982c3232b3a27f297fc00d000603ca961d5cd22a9424e0cc83bf0f56114484952a19696089a92ec61f01924fe291bc73128d9489622596c8a43f1134a6a94f4a43b117c8cb521385be4972180c79d060254728f8c5d30ca547b60c685d728fd165e2b18596a3c704648b8519588be045c115516d8c2e113438b90aca2c3185cbce4f9388be3e4a8afc0a51d61452622b9076826f4e3409b51238bae193a85ec4370c4e4a0485e821aa21b191c885c23113ee27b2864c5d7284542f6bca8e1d213542c631c94f4a15b1094982846aa153111431990c8a1431164858508789465d6233ac2d70ce940f616b91070ceb0c7486286750605))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec4ee8a3b149604b4b3588d893af108cbc649c7883e450a4c0ca5f13ae29e497d8ab292c74b0407d47558852500a14bc7ed138e0a5c3768a090eaa117c22d896308da225441b898114fa27740c58d410a862a6a3aac12d052e1bb4506845d2cd619dc3388755047e29045254a0d852e271c50492b712c6118c85b4a09a0be0a5a4e3c7f11521138650884e0934b112c5254999aa4e54924afc3dd07a2257a14bca0d13321fc450485490ce219a400484f7052e10fc4df80c9134a150c32d86e90932271c54142978012006c0c28a1507f20a5c52e8efa942b090411e808508860c2c3f289bf0192269477a8f071de60d2452949a58482090caaf953c8107108c04149998fe228242a48241047a2664964808508860c2c3988aad13ba26fc548844d2a792666338867b0f6626944cc8a0d8a7a2ab24ccc5f309ee19c433480090a861ba424c8a151332032450649a58ce219a400485ed0a8614f43748499155a26944e38a5d819226fa4e3cf011dfa12f478149a5950626944e3953c942b3c247de8fd11f9a032425e89a4941b3c043e18f02941304b400480170a7a03ca4e4d0b1020a49f24d7c1f307f926760f781fb0b91252e211861f041d15660408ac08aab28244ce84331419153e2e994228103153c2f3894b0a9e26fc2aa8ad10ab2272450a89af010228924d7c23d14fa108c22495e3135e27ea50aca1512c70f741e28962942b08fc11e899d081e353c52e8a148ab3252c2a786690012006c33d855915a2155450489be94bb11244cd81bb14f928ae3c289b68aab155423187f69393252c2a786690012006c33d85598f42061484245558a9e19a433d855513921e842ac49c98a9e15544e485598cee19c4334867b0c4615644b449c98aaa19dc33886690cf60d9c31185650ab216424a5c54f0ce219ec2f6894b14560f94311856502f616443d989c88ab3156455f49c98bda272456249c7888e4e7c4e34a2b8cd219ec3d085ed0c7a188c4b4908503da272496b494b937e153c4a58ad11456111c226939f13b928ae334867b0f42108c801846a92972b4411f854f1296103cb9e939f138e26fc11e8a158c42108c23589af2b79284606380c91421282621d899c93cf0f8c82949af8f0a224c7f48370933b090c11e836d2f660daa2a7c9bf0a9e26ba4a5c243047a53922a7c67b0ce21ec45688abb0a9e08fc121823d076e0f741e883ad1302252c535454f8c42090411e8081144a153c41e907f2816495c87280bd0dfe2674535454f884608fc121883511264f0c23489dd088e112c96483ad076a292c4c08187256258dc2ee81e7128a29ac03d83e313fd02063108423172225140408893278611a44ee844b2562292a040c621047a20f483f9155281650ac92b908f21ca054c1758aad0f0a29ac1b8846d0a9e0f941f18897153626044ff88670db6020415649af8cf619c43d889bf0846090c11e8ad1157629f44d7862108921eac39d93f9217227ec44987850f1a20f4535915502a60dcc21d8a2505d63e224d7c3c514f9267621d830a92f718e4950494b881e539242ac6190eef10941e8909921c90cb630c96f102c743d4bb840318536090c11e815306e610fc3fc8243047a054c1b9843f083a279c1f883e3076e0cfc1498f7d1f4611b401893e31122224c42a8881107a41fc41688fb12961ddc4ce844902c6421419692b3135d1dde7d1823d1efa1a340a986710cf625ec3bb92570f221dd43d98fa48eef1a34004823d002e0bac1738a59281603c43c88a2b0eee22224bdc6710cf6282484287b7142a255e3d58fa4929708f44ab894b12f6502c4a9925693cf090c11e836d087e29744f39705013e58e433886691ea9279eb8296390536002400889e70149297611e94cc94b3254c77c4a2b8892112c4e389a9145529462348895102208fc11e85e31fb6599c3ec4a398c72452a4fdd5bb08d127e62ee87ab0fa927ce31c861b08d2226445c8650938f113422489c693d718e42f189e38c32193a4e5cab314ba2ad430c878d2aa926de0a99084929f17744a749a9847e090422f8c8892d726a44b593af14b1269e063820a933326743d589ae931b1864ade43838c665f5214bc29714a229cc1e78962853726644c6829b08ae115422c840f0ce2004400d867b048608f43d989dd14960e0c0df83ef29c90e0e11f838307da0fbc4ff898104de062c7b34383934e0e0c78c8f6a87070e0c7988fde934f3fec7988f6e93330a6c22a8a7c931b0a6c22c89dd0536115c22a8459047e004411e801714d6289453e8a4b1332269c4ff8a6f07e626340958945020a3ccc79a8f3906f23c7c1a181eb1e39269e11f823d04de091c7ea49998536115453e89810316006c0088459037e3d5a4c6c09b14dd261e3c68a6a9257193c87b9732853728e414d492389ae13742ca47bb9eba3db214dc29b0482090c239841a8537289423a898705351cd633886690dd50a6e39a89a70cd219ec11e841d086610dc56887bb131a27ac31087a1053642fc79789228f771c3c33d96392bfa1eec3388669001208f400b8a630dd2248c04f80f08f7719ecb1c95fd0d9a002411e80170dce1fcc4958999136226944db85df0c32248cba180f11226026c40887bb129524ae5358009047a005c4f189d301e2248c49580c71395278e004801b030a2b1c4c049239e360bac7ee4735934e) (q (ReplayFast.packedGroup 6 0x5c393813f294109064ff801b20be00c4078899121ce002400882bf0dce029409d876b0abe1b9c95b905f26c2054c4ee8031047e38343c285870eca0c840428a5312ca2a0c54483d70bc23fca07ac23f047a1dc41624085810a03d45018a3f08420f7452840f5847e2902042c23f14822572040c01b256e19ec56886690f42261c7d14031853628bc14d843529de2974508401b93fe19dc3388669047e19ec11e801b0536090421a89dd017a53bc37f8a111412116423882c30ed628ec8b796af137e2904a858a44803726fc54889ff010a090c04082e70036257c2aa809e8037108c2358893107a2774004801b047a00c40c28f49132a5b244b58559245e4fe41c080f48ab31c9c04f40318846277404f951d0e4e1f944d880312f19155611f823d076e5d9c1614381884611a4449883d27f2082c30d815d12e90b9e3fc8081952202043f6809e848727fc17383810102090c40b438185ce27fc4cd89a113fe08f45468381017a502c4228919217e423c535878507e253321c0ca8d047a0e041f8855513a62964a55893287032a34334867b1e42294a173ca9105ce02144ff86710cd208fc11e83810586274c7a987f9047a03c44ee8a0d124e29644d4876b1e090e064df83f107d60edc33b86710cd219ec1c089810ab2277450c943d27f62a8a2acc4230ab224fc4fd438188460fc41db8669001219ec30d84691126226441e907f11724174bb88153070229ac3d089cb217e15942f589d90b2a47744bd8499030e02840ff438181e227744a2842313e62714a1e8541139d0b9e173809f0ff10b9e04289ff152226fc338867b11e61ecc7d287f913ba2894211823f047a26a44d28f7d1f163e7c23582e71122224c444883d07025ccc30d8a78935308f43b7922e934b1c9c3b58a55076e58e24cdc9dd053603c44998243847a08fc04d8a150589021612180851336112453e499b85362a42042c29b010a2646548899b134a26a44a2424384862a442238a108487111c4ee8ad1137e19c4334867b048608f4a7b8f7d11262a9c236899114d50906120823d23b20a6a479c671047e19ec121845d273e23ca7edc617279d285e0c392a0936326c450b943d15453f5607286310c8e0464707496b92d62a8a7e8c3dd28593f3631c921e9f7b1e34ade4f898c3242b27b6c5650bce17227b3c2572889074e0eb81d31d6d3d9690393ea9ebb09ecb534f559d12500c6484ced97fe53a46764f398c5e1faa36cc6d900fe1322146c23d003e0b74357924d05193cd60a2805710013cceba4822e9e630cdc9ac48aba48622aa339c6730e6d013e02788a09e5f13d42bc4f1f8c7e44a278ec52706413c662b39128920318643c6890121c9383622293be8ae30fa43da450f845a08ac3038e0c8a13126428785090ae13c260038003038906760a2837d039e0672054c03b01513c1e32d84db0bed35ce22d93b305ae0c74141939b21464a1c6b992b1283e4e8c77acd2b1842354c6a68b9f1dc34ebc87b90c89ae70b5c9438ee11946116c9d982d7063a0a0c6b9841b083a4e6c8518d3f250e355c695844d0f1a0f444fd8c209dc3116c9d982d7063a0a0c6b9841b086a4a1c69e4d7388b6104419b8339103a40f269fc45b05ae0c7414184431a7e583440e4d3f8886116c16b9131207934e621185fc9a6f0f445324d2788462244449907b107a416c0e8820e972f107c5cb47bd88b61ef2517c9dd145d34462f592489a1718ac6b9496f883e25ba644c4b91dc10e8620a83a0983318e493f4ac58bce2b1256ac6ed15a9006622a801892d3188c4b4472d8c5e1cb2128c34904a127c620b89f08e431c84a3b4c1793ee52f2607c45b2d792e663219644972f1124857457788ba15da3ded59d0f792b1ea4695829583112ca9f428782ee0a1a55bc43d156d1bf63a386fc8fbf109c3ef48bb883e22ea55fc6912b112aee1e592b2956b0f2ca654ab38012576a3a5c42f0e952ab6065938a94e71144ab3424b955a4fec29d8a7303962e5c32485f7025a02ac1258d42955b185c6a44aa58aca17a48434a7394de186c30b85f914e62a9460b8d45173215941d38dff0bd605d49a9869f0f3a0e0c69b8d27008611341e8841f09324a840c39086954b29cc30d93fb173630649a98da91a72344422695d3113222e4329853b1a7d29ce30b8d49173e186c5399353184129ce537861b14e6430c3ce8da9181e5de46094a7394de186c539844515364b1c465907b28be34f42268acb08d6343420f97ab1a1529ce5398a9b913222e49634a73981a2b2c6094a6f8c32355a532d7f70c9d298e22187312595277604f844313b9297e207941294bb1dac238963894ab0024008801b002e4fe4375861b154924a62208928942b19c4334855f1429292e22d931c947719dc3348241047a0c0c85394ee942b156c374409f813e205c2a587fc8d1b1a3402946eb8c3e4fe204fc6710cd208fc11e809f05261bac50884710529027e508881708e227fc33886692c725c1404f86e89423299414d481781e2251214bd20b08de0fe2078c29701e21114319812d002e205ca5089dd8e5253ba40bc53f052f277414b87fc89c318e440b90b081e30a5c4ee80f10ff90c2e22197da81e304b4004801701e20c2c29f84e11df12836004801701e303c452a94b68617090411e84430e520c2a4eec9dd0536282622b8a6493bb) (ReplayFast.packedGroup 6 0xd2c51382450e520c1252bc57f0eae1ff252ac3d114d911ee23d8abc94a726cc52992b714d9294e30c96d121c9294631c9222949f19143d0416b8ada06cc0b591fe88f711ec4e04a03834206ac3a3450f8a1e0446088810b003511ee23d89b30c6e280c5694a4588de5a2c2078554947711642aa49d188be0a5c115447ba0be11ec4c1499f93121174316822b046206c43078747132a26aa4c4c111273911ee4e8818d08f626240c8899f08ba5a8223dc9d1031a26cc31b8a0313be06440c38ad314fe11ec9004a0388fe11f430c922293fb11748bd447b888a4d8423d824282c718640b190e48b0b11fc23e922288f701ac23c847b1f6a16147df45058e2e14124e8c9b30c6e11ec23f85a7117e26e64678652936715fc56149ab810a46824d1c44512f3117400448c1886e116400447a1886e11643d048b388b20044902481584de0e2a2bfc815152615fc45982090a864d4c95b87f113562b4c4e88983153a29b42ec83d70daa1e3431d89fd11821f6249ec51d0ae922ce4598abc91df054cbdf44ff88f211f4064861f09fd22ce2f388151526150c23c8a3b0afe08243139283240a1fc405e87f311662a7456997cf0daa10ac4778a6d0bca24ee84b898291671fcc2a1854b152e24ec4598a0312f115fe2a58a3b09ee1fcc4d187f1127a27042bf8ad2927b24ec56489b308f211f449e48b388f211ec0e585e5116523be23c847b11dd26ae3f98acc934720544d587f11346187c54249ab935626e430f8aa8902b205451dc53d155d28ae83f883d22aa28ac8474a358c7a3db2517c49912d1205640a85491599287e9d081a90aca450240ec441222a036410d80e9103922ce03e8eb71f6e22cc7df4a158f1a0f4430e930a92fb1ed47d248ef9f6e3f1c2668fbe916700f403280a4902b28544778a3b08f211ec36a881512fa0f742f284c52eda22ca40aca3b11de285440a8a2f0daa11349b38a6707a2444450f8711285a52d43af48ef945e28ec40a844d09ee150c23c847b0daa23bc37f87111c1a5474513879914da50cc20f83d10932119c44b88b1098a17642f28abd074e260a477ca2f08f2291447788b514692916adb8a3a947b1bfc3c28e0c9477150c54e4a35ad221402517ca35102b28bc4e08a3b13be150c23c8ad521ce4d849d6845d08be02f454e8a4d14fe28f451392ed01b2251c51f88151305290e27a9244902b01f440a9058947f05943414a3d8e221084993950910e528ee50a8ad2945f213c517457f88f211f42bf4a3593821134a9e8a2f8a96251a514d0bf07a25b9a50ac4250c3a2852512c495275128862018aba94371ed44ab4a19907a532250ac47908fa1c34981934494271b5c03d82450559284625196f493a3277c3ca89c0909f11e423e95250c3e2742302c47f08fa18144278226941f06048424a0d884a4f0a504c61d0e1a42b2501c1751365280604e82029357188430e89aa93ff1c3492b457f8e1a15fa4fec47f08f606342d349fb8c8a4b5a4f9c07b07a607a24f6c43322c927961ee81e525121f524f0c7850fb127762f195c28ab348242ac49db8ca64e3438a49d9aa3a1e7459849d586624c341b983e324e11dee16b8411066e0c14862804100351cf639e877a93a713b4222872d215218ac3098f190ce2484c2b4801f05ce5794ad284ab0035273e87b8754939b094cabb4389a58a56441c4486988fa11fc43449cb88b64da24e2c43127dd26fe22286332d0126d63c98085136319c47ae49a9878a0f2c1df8bc0934b3e9c7d684b31f51268621294752aa9266e31287ea932b1d1c90880ba915705943a3449f80ba12c4455849e93231aec1cf878e930f19040db822e93031db486f497b9026219c41286d700f61c541ef92e505d60ab24bac1a7274607f4085811101e925aea6c821092cb10dc850495f888a50da4aec5a10b3a3dc24adc01b030a03648c44945882a432a49fd5731c1914a602e8529207124ce7b88f770b3a3dca37cc6f70df1016e09f803700be44ec02d898e81530ac4054400980124432493c0091a7d23ce0048e1c91d7002475f481d80123e4a40bc00927351e86004910a8f2b002485e47658012256a3a3c00911d5002e004800a8e6b00244da471b80122ada37ec0090df91c660048a9e8ddb002452b41b7801206da341c009149d19f60048a428cf7002451e4577801215da33bc009146919c60048a288cd30024510455f80121d1a2acc009143515560048a1287030024aa742e78012283a14dc00914010a5e00489fc848700244f6424180121c6a11fc00913c108f600489da81eb00244ea40f180121c6204fc0090f29021600489cc8103002440e405b80122792018c0090d05007e004867c8037002400f401780b6470a004c0090526005c3b88734802f002411f823d22a10046303822e8013020400b89ff003600c411f8009002208f44ee86ed088a439c9b0809f088e117422f815320be03c414b8e0d0fda0b0c16087850dce1d94052813b0062021454840f193fe006c82f80170dda117401880f12d6e58e2078c76b013d005e4ff801b0062005c04f87f6802f27fc00d80310022020437690e720be4adc07a82412c720fe422d80170276461200bc08113ba006c4ff92b7006203c44c8905f01ea0904b1c83f90dda116c00b87ed15224d84706878502a61da40424017888a03d4873863313ba))) (q (ReplayFast.packedGroup 6 0x3854448889703024afc83d8825017a088c49281311cde07340ea85f11ea12cc65988ac3889a112c65e4a1396b6284c73e896d1bcd284e3108b5b1586581489696730896224c44b8e092b7a42b41ee883d10ce1e1437f93f922aa02f40a997811a8a284c1834ad395a633546408e7d0c3a3ef495b8e1499ab2b4c598c42508d6224c83f93451cfd2b4e2258449187e37042208986905320a45f44acd81922082414c82915992b4636a87d69217115c21a82d712164342566c2510a7a2b1c2a4825095931c342814ac796b6321474996051cfd2b0e6f396051bb91d2e167874a957b117c395843b05ae511c925949701da08fca7993049553418ca05482984a239642a482510a7a09442a1825116b64a0c05e8e931cfe39c4386807d027220a4adb48238cb63eda410c105026a2084411907b116a4ae4a7a4a9d887a261a52fc7951cb109465ad8a5f04a22a745548e531d1a1fec29f9113157339eca338d9e956f18849624aa9953a3a341288b5b1bca2aa43fd4aaf8a7e39ea554ce5301f6384c225853f142a39ea54eca9d17d12a9e8968de8953b251c54e4aa3889637a254fc4e500de14e254ec2511cb12a5e14b95e4952713d49f84347919a235c1a3976c951b112c1634a898a7e39fa461ce35101b1ed43c5c1431f49094652f82511d1a23045f28b5b18fe188407d909f1c25094612890ff14bd1d0e87888c32302036c0db89d08cbf515c9ea8d9685530fb4a2442519d2a297c5ad8be908b22a4c542834b151a369455c8de9190a3a4cbc28a89119a234441e907f10ce204ca059155211e495c3a180bd02a61e143c587870dfe1c04bc097bf0cbe0aa440682509527230430c8c850bc6194cb1b8e1708622334468883d20fe219ca2b940b27aa1f8c6d280bd1cfe1bfcaa383070aa235341228e7100f60f7ca7c4a9188562d5a544cc851c2e5fa45444a8d990a514c74942a99a9a38dc1e3826f00f60aa2544c6530bc23a4c73896050a7639fa189c31308192a1621b80089507186c6414a5f94be3a3a53fc3c3291d29f62248cd494bf3a5467e97e314be396253cc4251f99297e52f8e8e94d71c3c8844a5f96b6297c67e8be914d63a52536d0d71199297e5ad8be919fa3a546f48a5f216129ae31c8a6b1a9a01ec5368e370316452c1e3884b106e178c0f34a6d8c3227ac466907f21ca270470b4a6b8c32178cbc189eb1c6e23341f3907f21ca57a470b4a5fa0f6297a533c6192fe227aa52fc8cb13d528469a8828900da480a4c3c6272502086c01f845d130e02c48cb48f3a6c223cc87349fb84821dea008c357212e4d2c0b9860901b219f4008841502a21a0a4efc0d9147d277622a83e7300d0d36444949b069926ce31790c309da1cc430985892a2d260eb64871101a250ac20494e72bdd251e1ee89dc920b1164323896512be08c2427c3dd14c907169be81c5158e051c1c14585907a41fc283457f9122232c486846913c61f34b78451b8c661cc486184ed01de52a42c6851a8a0f0d2c218862122aa08449a281450056495227fc263254e3d92277c2d7246d11feb5f8f7c88fb060495a4479afce50021a5c4ff136615fc3158479155e11f455e86450aca184c277834b0ba2178c2ef8983153a46c461896f50d8a00c21a5c47f069626cc30d858488fb11f423fc479155e4fec4fd447988f227ec1a5847f1526108c27f89b3109e251cb6581191306507c2f18a7f0ca6141cbcb44798afe13fc1a589b30c3611e4a8e8a6d2876260c2c285d50bbe2af454e8565142121a622586058bc60f74482457f88fe15fc3fc44ff90d2277a23fc4ff10d2277ca208abd13f611f61a589b30c3611fc23e85d5244513fe302886913be26cc1a58a5f070a4fec4a38aaf0ca65fe427f4a5f869626cc30d847f08fa27ec91146058c0a26ca434c9b30c720d2c30d88692eb511e64d986ff08f128062fa8a00944f10e491449fb936618dc55e49c187c257a24b8c423033218ec950496d889654f21a5c57f06962b0a4b3c4590c8a289c9374961812a586c045801a8427084c0bf8a5711e6090c03589fa92b3062caec42338c8a08f4119434b869627024a8c4a901d7036c075801a8a0b1a4c3488e0c89fb12a4bac447988f211f430b84fd28010d2e282895106951296252936092a3181482f8ad28c0b178c4c14505869611e423e86190c0a18b495b85e312c225442ef85d521ca468410d896712e2245405e844129be22dc4ac850512d9254695b86190ba211fc23e89610bbe1754872896712e2243425296e512a1222e30c86508c0b0d2c9a98a9308de10740ba86190ba211fc23e8a5f0c721134302888b030e2244b80820094bf11bc2078a5f273e277a52fc5d51579297652f846e94b305cc923934b0e8e06b404381fe894b19142b2816d02fe295c9d8823d003612944fd4a578c8a1594316822d1c1e478411e493b8c5a159449d4a55afe2193a1a5c57f06962b0a529c5e9236529461c186332bae383223dc1811a160e0a1a5c34b0c2e2abc9fd847a869727045298ad308f6270423f847d0696293452889de949b1914937845921ce4d84513c8f3045d0d2e1a58a92927717a42c9434b93820d2c3198a2707ba24ea513c32513ba260a1a5c47b138229542c2863914da277c52b8acd083e11149b093a721fe054c53f8a4d2eaa578c19588911126222443d9677059a) (q (ReplayFast.packedGroup 6 0x4d8431990ef1c1210e45ad87f1170e115c86882d71806303c20d814905cd2e1e5c38e8e9cf70c4c2f8906f1c12326e4ee8c038fe2326a4acc45112b12e1e05e8d4d180603bc5c389c9176a33c62f189da980744046018cfd11a2272441287151769326e74791011806232c83d8cfd19e22fa25c3cb8719f632bc64d978512f62342601cc030ca139260978f369c130c4c31985f1187f1164617d205275a0e02430d365071a38321c0c64724b20e022f8c8610a9217c256ac7e50b2917c6430853d1d2639fc5ad831310c239642f88ad5190a54f487f8cd495ab2b5482f8be895ab39fc1ee846d112e2094458881315aa150c7384ad58daa1794adb807d124a13ec2644ac388be2b522f8ce931cfe2d6c72c8e0910c239641898de920be2d6c18985f119fa04145f483dd12d711b444b88252d3917c656a845d21ce38dc05e83c508da224c44b886d104a17c46d2871126ed17c64ef8be90a8617c2430c96b1d1d20264048860957b38343b189be92e75fe4280496b8ffa14fc4b94727884625aa390d0c306161a842218727218a010416b8abd08be493cb3894270efa08fc390801e92e7392472c87fd16b62b0c73d8c77185e39f46428da512e641a461f8cfc9cfb39fc6428aa32d92369273dd05f06252b1e21085fc95870c4c5ad8e7d16b639ec56183130e52110c5ad830b05ae43143a7804122760c8c6428cd508b62b1a746c0c912e539f673f861713be440467e86512dc2041446b80fd1bd2226c16b874f0646116c71b83c508d939267248e589cf7444c7048e7e9c93251c5f44cf1a29638da1a0c86d083e112c16783412ced239e074801a8d9f1b3c3a288e724c930fea6b8d3e8e1743fc67e42498e1609241784c038c2e39fa4efd36102e2277c8734ac3958631dc60197fd2a7a33c2601cc3f1c92300a72ac6d725ca58bc3e94e49820a5b82418c8310001387649a93989c2b032c38882f298ef186c30b8c769c132a8ca9e8c849bf701ec1e981e69bbb0f5c03d86d713e60ab467cc3490fb1337e397871f003d31fe16c934c966303b44d947098da61c243af4acd88b64cba563ce7f1c6e0f1492e4ab9aa1a08a2557c45f05ae11047378a1513a20a5c33e94a7046128560cf81651e650aae36b82aa942710a4108465fa16241ec465863928010c4e74a81318626197c3f9813091ab01840e44131942623541048b5b026203dc3318a151cfa0ea46d04a15841230bc6ee8f048263197c50a845711aa08241898131086a0b5c9a390d130124d5c53585f3155e4bfc34280b1227603d4ba54aaf85ae10d487483030d3a49840248594954f1bfca8b4a6ba52257da50ac3130a7a0c4c32f87f311aa2d6c5358a151d2529ae7498b5b14d637a473f935b1b4929ae32f813111aa29f42188a6a94fb10d48674a6b9cfe5a6c6a64a158c4237a473f8cfd0e1a2b3246acc8502624d4c32fc31302622d6c72c865f0a7a285466a88d4942b4b2469f88d5aa7a39fa32fce5902620c4c32f8b5b0a7a43fc2a48a7d26ce235439f8a15084a29ac841844d19e129f66408c0318ee113450448d5a6ce235450accfb1cfa38542268a1491ab10945358409089a29f4678908111aa1b5c6579659193529ae5048e09205e44446ee465f8cbe1524189465f8cbe0c4c29e8ac694bf0f144874a138a7a0c4a32fc31316b6197c70e853d1425197e189813126ce2d6c6e78e551bf61e3432f8a6b1b09197e313906f20da297c72480bd19be187438688208627197c23183128cbf3a3c18984250c32197c8808cd52285197e87f865e95131b8c4b093bc8cbf2d6c189865f1bca2a2467c80fb1c26112c212921f0bf23ef2544c65f062604c43fd8de508962d6c5448c7f2a7a2aba544ca4522222ae232fc313084a04c430c87ff0cbe2b0c88091428cbf2d6c5448aa30cbe29145984a89954e224c41e9111190a54945444a138cc6284c6ee8f9e9cdf1104b18465f884a11ac6428893107a14fc32f4e1da22204c2341c0d90c121a0c33e815086270c4c72c81311cde4d4c22b8c8516b6433470e4e6f8fea04c49a382d7086a115c9ab92290ede394c9f290e89ca70b5c3b4876f29460c143308268911b20244464e358c32194487a932286270c4c29f87f484bf20f412f4e1d9b4a580c70b4de78dae0f543ec4d979f1a4abc7d643138fea39641898de716b6365c73f43138262379c5ad831301ee30bc77c431388b210d491490cd1cfe1da47d08de9190a38dc70b843101924f54554844f0656210c1894de7a6a604c26cbccfd190a37a40648105155130be6cb80cb019230ba6cbcd97018e31da6eec70d0e1e365a098ce9502622fa26e0c0c91551351624484c88263094429e81309a7f112471b4131905204c412885491cfe3354212846b112641fc9a28e9299ab113467e4a7d889a29f2098d0ff02612076313881c8263094429e813086970d2c79a491b8696246a3c4c34b0f1132f61a596108e0f0d2c383480586962012000c34b0001202e1a5880a90030d2c400488d8696223246dc34b11b5200e1a5880290130d2c404413184a215240984b319cfe519c6d24ad38ab20b640db45f1a22a02f44928e70826320a45ad82510262198c2f88a139cfa519c6d045f18be218743869467215a112c6b145f1a8fa365a098cb5b14262b4c2128ac31662320473e8cfb1bce18740828fbd08d6) (ReplayFast.packedGroup 6 0x172a901d2ff2b3548065c684e11779347603d8d1c97c3186430b8be0a3ff43f49a892f705124d7caae51f98d3a0c2437c8732971f2e3c2708b788d3b0c2434e8302a39f190c8e7841a8f031e0420d40bb8036239c05d4de18c32185c6f051e1853a0a2c8d751d990ee007a8e7c7810b8a17242549118a3871b8cb3651b58bde421a8d8c42b0852319a740c32b02ba3a028d0c62b1a21465e39f968c8abf157c324974f24554626aea82e6a2f710ec12983e32a8e555c886516f82f657228a0c5df16a144fe01b9172a21b10eca3150a78aca17140379132a10719243ff50558bc62f8a483c44919b5239660590b118891cf62ef8c728d97186430d8c668b631a5c374455fa45615142af8b49120e48ac29f855f0b6241522afd22b20ea18ac2d8872908861fac3cc87930abe1bf425387710ca6235c44d8f9b0bd623943d786cb04fe1cf423648e5935211b22d8c5b10aca48ac32189070ba241d4394862b08861fac3cc87930dfa129c2e292d70f5e061c29f910d11ca429cb9248e58aca41d49158729088618ac3f587990f261bf425385d10c861714472855f120e420c18590c522120c82886c61b0c2e31aa82ac653119a20f486545b1a456192488687f90aca190c394862b0c2614842d885eb03525bba2d8d41f0c8641542d8822ca21b190c2e890750c565bbc0dd81a922170fe44d48f94a107177c8414b418bbe2d02884c0412275432e7288e010eaa31a2702ce6918e61d5470245b18c8616c427a8521047a08c4207841727ca0c22863c03d22cd13ce31584f309ea00c407a8592a17b00c43f550afa7f61582856c44b2ee516be29785aea15310942118af6a14f18e432893cf11963f0c59c50a1a14212ccbe450a19f82130475a509f807a011c0ff426184c20c1284cccef279e38ba841ce471bb639ac4b68c749ee33dc406e801aa1031134bb9506d8882006c4738171043d419e1e289a0a0ab0fe44d48faaa0a70c2418380450d5d40f60339116a073192483785609fbf19242b04a178c7250124d4ca1713523f7a801c1bd036a006a7f4c25320e53f7e1ee83d1177d285e4d48bcd07ae37d2483ca17169241d4a19906f16b211043248e13120e178c2378ae4920f11ec59b83d1083e185c483878316161134532490788f62cdc1e887850aca18cc322861309e613d4018823d094e4ffc2e78b2d0f46112c3ea89072ee53f762f18ad8867b0cf4336828e9f9b1594bac4f719ee2006a7d6c7af0f5a415209bc1370ca53db606c8f6c9f4f38049ae8e629f27136c1624f7787860f3c6fc4f738ca64e3409c4f718d5e13c27b6c0e90479182e30580ba9ea30b5c7a84f6580720e0a7a9ccdf1c1914d629a85ce9ea31104ab44f37adaa5d624d8c2d70606095c4d84f35883e598275fc8d711365dca52bc1ad14ad239e06c88e69cf71ca48624a179d7e3cd488892b720de285c30b894717c5285e22686490c72110450b84050c9e51fc08288d7030e226c2b2862d230250cc10d895b2ee62f2c6dc83dd2f060b5c32184a91cf637e48c985ce942f113431c85d10bbe178c5ee8bcb0946107c1e88643142e4b5a79ac6491d7e18e483784411ca2185c32888cb20f642c46eb82d722222f5c8a585e31c5a428c70083d7230250cc73d83ff05ce4a1a799c3372ce13c8630c86171d113c6603296549d7f444433d8ce7128e2e32745c075058139f6129830a9cf71104316821b1f561ff43fc85870e523832709d5591c19367e16b83029a97105c4fb86ae9807191422f8231045e06cc14b438787920e1a5f2d34305ce43620fcd809268e434422b8e6f05ae4d84873967102ca07b40fc933d01b2006c25485ca94af068c00d48c386060c1c34892988cf719ec2208125824a090a33dd43314ad00be220802e86fb4e7c20a81a92a0219ea155c5f106261fc474782ab0be22e1c5ad8c8506fa43fc88093951b490df630d8da5270620ec73d8cfd08b22374a35939485570c4c2f887f105560df46018be53012230a601c5f106261fc41be87ef1d160aac16b90d116b6230c07d83e71a96597c36b807b1f3a3abc26f856086fb17c4155831306fa4d1c21c8b8716b643fc6cf437d8be20df49468e13170e32121bec2ab05ae17c4868845706262e1c73e94810e6243fc60142ab8be20c4c3f88b5b170e3a3c3f78439055648a43da8c850c363e947498de91c6e0df41f98d4d04de1b5ca958f8a86fb38dc75f8a7d1f2a33f41be93ce9d7f35346cbc3c904de1b5c6cb42ab8fde10e4155928d1cf90aae642861b1d2637a471b8be90bc65e0cbc28cfd11a2116443384750556384c1f68d4c85570f2c03d82aa9b3f4404642861b1b3e1cc486280bd0ca2186c466883d042210a470b4d9f8c3644043288d9f1cfd39f67098c849cf741ec8588de89c27385c4a68be89b3f233441e87551c2d33c64a492db06e1326e12990b5060e1f94a604b878be24d4c5c34bc5a94202cc20d8673a47a49dc70686650ce52e1e18985f10fde2e1c18985f108722d6c3f88c9b178a352c6cf80fb1c12384a5e2c5f106262d6c31990ef19362e1c21c92b719e22f145cd8ba51c13091c23f4cf1817a33c46a64c9b8be20c4c9b0863321de10e473d8c9b01b6522439689b51c19326e70485f119360c4a73dc5f106261fc431990ef017a38245ad8e8f19fa27246f44b879cf60c4c2f8906f275a)))) (q (q (ReplayFast.packedGroup 6 0x14ec1ce8cf08747137426d9750873b0fec7bd96b5256e40e2125d26f04960e742f48f9a854f172c79b83a30d8e0a9a64ac24b246d2e3e71c8aa4952718ac9224a4389461824ad385b52365248e2b297c48497290c837824a8ed310640a886ae8497185c1258c98873b178c5c7426997c633dcbc18e3281db355c9688c2081bb157c0798269124619243218521073a1fbc2b094150c5e03b4aea829b01b90e762af80f304d2248c21a86490fea258c3b787710ed256841ce80692ea11da622c9441274e0fec23a45398cca4372134c0f30abe10d43218a930156510491491ff192e1fbc3b787710ed214fc64a85392b4e5b5427a8cb9073a454401d826914ae1994330904499730fbc84b963b2481325e2af843501e62a4c055922900ea190c324856109da325c29c85b50fea505405e93e100c2172c2e88f72992f15849fe94150fe932569fe96fd060d2a4e32180f30abe10d4324926f2d6a03743f789630ee20e74ba88b1923fe115423a85158736479c8df439daa3e29bc54940dd817a190c2af84350c921bbc2b084ed01da037428a85132baa006c2548ee5192a5d448ff806d08aa46fc1ce8474992b346c4e48c9695271944466907f15264d7468f84e119412a4e68b84e11929290e30d824b17ed248eacb944101550bf68c088e681e703cc2a280f30abe10d417e847508b219243fa8923148649043f39250948746140338aa49247157c17e843508ea19243fa80f308aa248c2f48cf0939b45fc88d86c323d1248e079853b0abe0bf421a847508aa116449180610142135c26e911726c240e482949238a765ad428485ef0caa00fc2d8ca570c56290a284c4a30c8640e49b0911700da15942f4967d0592171437084d50f1e5e1a079c55f086a0bf423a845901e616c4284876f0ee2492cad045098abe10d423a845908aa19243fa850900be568439885608a13190c28440f38abe10d417e8475082e352c07982530ede41ca079c9230bd603cc491808b0abe10d417e84751a961fbc2d8864308aa48248e19133139a5b4a491c55f086a0bf423a80f31a961fbc2d8864308aa11648e589230ba24fec65c49238c863e82079c55f05fa352c3f785b10c8610d423a845508b2105c32496b512c649843b7853f0c22147427a83052eb209542e880f308de32e2340c643014a01948df85610b6a56922d8c55f086a0bf423a84591a9616c4b8596b100ce1dbc49145b19a96190c2af843505fa11d420a92490b62295c27a926103d64c4c2af82fd1a9610d423a8455249216c452b8417269a02f40d681a31ee22a4c3f7818708b231ec34085df213149863b8876905925cd429c524988ea115422c95232d6a1dc43b4853f059240e4b9a806d2b4e57b28e5c0a504aa00dc183876b249255dc8e552538f5e0ec28e5d0fd237d14262be8509237d44fe2b587b28a13502416486bb0a1138162b293c91f42029265cc6531196233483d907f1c0a37845de8cb92f0637224e6c78f233a1b7c4e650a79d121d54710458da2ce16343f550538c5615949d4858f028e1f948294fa180c2019496b4f318c865d642e484a70f5a1bf265cccc326ba32e2702d0b11a0e4d746684cf18946172c84385b52da91a0632988cb119a41ec41e913e8b6f094c678457da1fa15f22d8c7712c7916060da8f308afb142435e82c88a130b242d882c0891f0b24160869721d90bf62af82fd214e1fbc3b787710ed2174432988cd0abe1d5c2f483ed07e614fc24785270a42142402f82b9131e0c1a284d07f107a17a428492450c2a18b42be913b1dca095470294f725a514261839245224a18543168ee51c0a39ac9ea92d2891f174432988cf106e234441288cd20fe17a42af83ed07e60edc247807505660ae418380bd131e04cc25492ff0632569c9028de102a607a45dd90e51759123e2af926f0c8617a41f383f305260b8cb5a85812b4e16dc157868123d245fcad780030cca14247728f97091e3df2340d039267e48122dbc293058a4494772867a8b035ad405e85d1052616dc2d98fa50b0215f47a48f731f2e3e847ce86ad0d0144fe472940b042210a471050a785fa17a46a5c5650c921584321912892471abc3b24687858a5e8c88d42fd8abe11c417e86870ede1dc42a2856507ce0fcc21a89231a96149c71c97589a9719144fb822f03661d946a582550a4e0c1c2e2898f2ec5248e2b2843507ce0fcc937853f12460ae489f83069247190cb5a92ff20724824bac85c9058a129c3d982f923951a1e17e855f0c9242bc2b286430a76421c8d986870a42184c31587f48d0f0fb41f383f3086a49bc8db873920725ad415c89230d0e45ca81cd1b725fe494a4c8c56d0d5e1e0233dca411f16229c7cc42fd8abe10d417e847107da0f9c1f985650c5a50cc8c0867b043608744ad87710c8613f48538291029a568c20d82f905890bf62af847107da10d481c848d0c664d8487380d90aca0214047908723660a440a6967105f20bf416289910fd5496671c9086a21343a48848304a4ab1abc20d87812d521722929d64f037d493e977970b25d5492e034805f0591492612a82c2a487423c3ee8c7d0e1a323a0e3c1c71d4e3ac40ee8eb6a47b49bc2af521b8cc2486a5dbc537262123de16b8bb7014e00ec47b523799461384690523188320b64b895211a5360c1a905c253298242d2904d0fd22fe) (q (ReplayFast.packedGroup 6 0xb0c164803b0149025e22b82d709fa5d645db8684811b025c29f808c81bb0b5c0fc408d8abe023406e809708ae0b5c21a80f307d206bcc09913113f60904485874f22f903ce2af8097011a0374324874f034645f206ec0970a7e03742af80970fde5c3c046864322261514b84853720f1025e2af808d012e60249fd8097011a07cc2af40978abe023422b82d70c92025caf487f521560d8468540978abe023487f848d012e190c29b40978c56159422b82d7086a106c54980f3049616bc298917c811b190c2af80970bd60234130868707de4b047d082a70a8a029a343c08d0a8a1a1a130c55f011a025c2f5856507e65df43c0826129fe05ec3b5910c84c3025c2f585650abe02343c0868701421b9c13047818c8604ae87e812b2eb11a1e06e855f012e510404687830fde4d4c5b28b3715f24504aa1468196ca53dc57c45b18bc22d4204bc5b10abe023496085450156094c1f68097014a018c3b882c284bf41fc12f45b181ba02342af87ef0b622b945858b6514ce2cda33dc5e315c916c606e855f011a1fbc32287a115ca2d9459b963715f1145635e85c489ab10d419889ed10ee1abc0de8fad24b50a9e01d809681331f3c827409780722524a8c408d89aa026406e855f0c9217ac9a980972eee1fd431593fb1a222c447ef8aa50a2a06bc04691e1052a07ac0248922812f10d48ff8455054d023621a847107d20fbcba8808d012e07bc4c891b4854f06bc8ff8b19054e56642e5451589aa17bc25186430132456c28a91b50b8a06bca4845158946157c26a944101ba5b5407e838f96160e3c2298b2c8a1303f40c3972289af2a942b0439ba3fe190c58c91e70736173a26ac0990abe192426a8b190c8647fc22a85152f51135604c80dd0abe19243fa85650c562c4426a847109ae2a942f491b3073e0feca8e872f0ec2600226ac5650c8614242f491b30b623e8426a45b1853a5ec435d92748a131bbc055829c89af1bbc055975089ab4f24051425fa5c2097a1c7ca17161504ae87e9716817310d4b234099a7f6157c21a9647013102de3d6965a81330e3c2af8435013202dc26a80692b4204ac88d8abf017219ac549873289ab0e3c05b84d51fbe02845c744d5871e02dc04c855f086a19241648fdf0dc2148426d84d50fea135c03392e289af190cad08cdf0fce59fa26ac4a31c721e0492c40b7816e3f7c050808f01320e3c2af843508ea105c26b84dd09aa33c488b892289ab128c321855f086a47e455295a3230240e219ed12528720c12148c5050dd102de04c86491fbe02dc14885ef181e33c436195de85233f7c552855f013219247ef80b70fea0e3c321829100da142488d92410d861f9c2f489ee816f02647ef838f0c920b04164825504a61fd426d84d5148633c42d8855f086a14249d4821d0e7102661c7855f086a0cf415c809900be02da04cc33d0132157c1f9838f0c9219ec34084dd19e11a0604795a3222e15b426b84dd1486164233dd5230d010cf62af83f3071e19ec71c833c8cf70cf47ef8649094619ec15782b5052201b434394af0bd2475233dc2931fbe128c32184af0aca17a42e285b50cf5026632489cd013215824e6c55f07e60e3c8db82552e16000c7ef84a319e227347c94a538aca294a1c7c48d071e48f219dd42705ae0abc13d8d9f288a239c19d8240981f52bc30884f50ac217bc25191b523aa295c148936a8b3330846ab859928151e0689f85ca85333e3c14c8f848b3335240648c20816f02dc8c283028a6b1154898439d830e1744a3f433d954a3f7a130c3f3059103769fd80dc83f30a0c1ce841a81bb03740fc855f301209820fcc55f01ba09840f9c649181e068e21a935721a24d1c16b84570f02190c0d1874f123e16648e485cf03e617120d1c127086a4d5c32190d1268e0b5c22b87810fea59c40fc890b0fce184c299891f23920cf40d18534981f10d49ab90d1268e0b5c22b878122fa436434286c324d2000c72991b50ac1205e86c8283102d27ee142925292170b5c21a910891ef019c88c4261a7f609821cac72b2629098606e855f21a2115c16b84350c9223dc2a287f5121659c48988c0f072a0cdc173891f0ea619c466f8260921719242af80dd11ee128c87f845705ae1fd4b3885650497190c4fd81272232173c3bf90d50496247a47bc55f01ba190c47b8537a1a20b5c21a91931216303c1ca91bf0a6e247a47bc0dd0abe434422b84350c923f7c3a7891f192a23dc4b183fa992b0abc3b7944493f7190c8be90d90ea65a5c8e685ce873b0ce414289fa84974464ad785ce81e7190c8e787810efe05343d984a70b8d03762af824b2882037407984350c92151429d8c950fea4d4c552862b1a220e7264ac0dd0a8a092c2f7855f288203cc21a8649245247fc6788a43035a068c3fa8c951a2e325c5494d1783de07b4ba884d5275132e60d78aa4992f13d447586c181ea081a125c0dd0a8a092a1d1c35f06050e76ac2924e849719243fa824b071f1484549424b81ba128c079855f086a192412591ff08aa5ea48f3838f073647a443b94e08497157c07980dd0496128c21a864907460e7422a97a9192e5d6479b85cb0ad61b048c6839323b1325e324855f08aa5ea41cf8fb2873b03742af80f30a76092c1d186490fea49bc21a8cf1073a46dc7bd8475053a5ad4bd884152bf6574481c439d8746) (ReplayFast.packedGroup 6 0x1f2e32988cd11a220f483f904510264f54619870d0ebe56dc8a992e518561f2c60683ed0bd240b27eecfdf16ca2b5e1d493231c6a245c31a86391172194c7ee87a12f0a2b5a7efc08d16393cde7ef84a9011a033c79b96d11f253f7e7ef854516993f7e7cd81f30c8612a406785d11fbe1e8432988cd107a023430b8e392ed24e0c9ad8c90a08b41fc41e93d526ba30927efd0451fbd413e5b29323163941160f9843709520234321862d0436528427a85749fbf174432988cd107a12a404686171fbe13841ae503981965c9a7efc4a91c73023471c4fb39a0e4c8c65b4f939be64c8c6b44f7b84be31127b8c5e317193cde2f18bbc9cf7185c32888cd20fe37cc5de8d4b21ca0e3a0cec19d17192e0e6838cd12c82341253dcd0721ca3342528cbf52f0638fa526cc5d2f062dda512c5df0bc62e0a254c54d095120c683f883d0cf632449918c368cf750ac4a68d7489ab41fc6f98c4526464d746b4825f1b7112a6067848c8377147cb3e40cf819e1fbc0f940cf83762d3406744958bc6177c5d840cf8376033c7ef439bacfa13d431591a5094e12a40188a50819f07cc30b8653119a18ac45a80cf240a59f487384e5017a140c37f8e0d0b0e3e6a067c653119a20f40f983850c2e12540678c8f17e63414be5942b2f06387c6d68e3d2a3a1e74bdf83e108aa0e6a24ac617177a352c73d8c4508aa5f2c6dc951d0f3a5efc1f0839b8e5e05bc0c184d4833b302cbe58cd0819f033c28f8a92819f166c0f9843903760e140678653119a20f42b286170c920674bc18453114a0c641cd97a9092a1154298cc5d285635fa1cdc39b07ce0fb462e97cb1bf1125632497a9082a105c22a8c5d23fe5f2c96e8df8833b194c468881319de302cbe58cd12a3a1bfcadb40cf8ca6233c40888d11026233441e862b0c2e2f745c68b7712fe1b5422988a528fe042408395b70dfe1faca8e878517961f443ec8a1324da033c0ce815910610e3e9468db8837715140dd435d996e50ac60541bb8a8e023430b81f3071e174433d81bb0bc648020ddc56523662a94315843908b206cc0dd8a93234a13d4170823d0836125451296a906ba163a1c7c547011a128c32186170ca60e3c5968df11ad21c4406585312ef50e3e2a38a4d0ca62344409808d0946190c0f984390c2e192479b8b291c722d8c58e838f0c6605f407e873f14f652ba79bc8d110262c2c6828f37196d3d9638880cb2e893cde0be8711019614c639f8530949b151c04681f3149a367c71c865311a220943218e81826a03f4adc4e7b998a35a4622863908f1394e04f94b89c732be458e867b2e7d37866f080c90196308a6f0d3dd15d5367e81b8af901a22c72512c62b1449352e6e497831989349e7448cf70c722232241c1cf0905347e31c8a648b1b011c2c640bb8d5e02ea4b8c45112e12b2630e8ac8894b17a4252405b80b646ea51fc171147d276621f89d89a37186c69342fd88820bf2430c4291d0101060208860805f0fc401748298fb620a2482c385120914a635b852893db11544f649818d22260268bc41f2361241e22689069a23110c73d41318fb604c2685c08d055533c616b928693cf116c4f343a3a1a20b5c22b84350745325e32196ee992b0ee4bcf4a33884228ca607c44d254107c60fd81f093f30f2c4fc42f78c760bda5ecc4430e521faa5dbc423109d2e3e225844d19892ba6225844d198127962258b2c9323112471e43698842107c2118bab17960da45bb488d8c322232457c421109d2236212884f8bc6213a405c44b1bc51c1630d842314c9143e1e1850e8abf202c457436796ee50ac5d541f393221c141b381f3177a157c66247138e1a5a0a2afc44d1bc218e432888d71136099c465907b2296233483f8de31b9236e46f983311c6a55545068d690f0a0edc1ec92d91a410da6324855f01c6384c3948ae886cf1c4c222870506d211344c886491bc62ef42f186050c2e194cbc18421083e233c6e48d691b7220dc408836690ef186c30b8c3c8e2726443828369089a21da1b4c99103e633121b3c3310abe038c70983830f0a054c1b3836922ba2792382c9911bad0316a059257019e03143828713111929460428a50957f108c82e81cf278527be4a4878502a627924c8c991128e27bc30b8e5093df27bc2708abf24552c66319844521ce528405a8a9295d35bec1c14abf8a9a2d224f7c1f319cd26465eb844b03e62e344f7861b0c2e2f845b7847b17862644bb949ef83e62f5c5c697e317ea2f5c0f98b8d157e48ac4f78bca957f18e4521c65111ae27ee44d90ac93df18e432889cd91ae226c2d7974d175526e631c910e932318e4448889920f622e41138653030e177c5528bd8905b38ac9918d76800320b400043fd887653dc12f825307f9243e71a93230e2e1804951413780fa04da485c947177921de5de878318891eb62258783884618123c0c54717b907ce9d381f28d0f50ac6c64685ae9a48aa305c837137116be22595d28a1f108caf1417d8e221d6a0b5c421121d0446322816b02fa037c06a8111047a08b20bec64502d605f4287823d022209820bec43d02fa085a29bd41323c6105c0d981b90e8e4d344d54531919a4e1446842a79b5a1c346d7426b9d0e3f1474442618462105c3058e0e84971bb41c141f984d60114020838283e719249158ae92215068e01b8f6481e7))) (q (ReplayFast.packedGroup 6 0x23430b8fd107260d744188437019e115c55f88cb20f618e48a588d1102602345b18b3f163a1c449728b1107ce09e405b83a10f5e27cc0da81bd074a106c4fa82dd0a0a006c0d182c893e709e41f38457285e588c20c831f0a662a4a1d0c27926da0eb40c397bb074120c61c98e3886bb20c41ae89f3128e339a4f9c35d119a41fc1c987ef011a3eca1aec39306ba023458c89f2a233116c8b24fd18c722d2458e844d115d27ce1c989f306ba023430b92b711ae226c466907f227e3e9a4f9c7ef1fa20d74465907b0c72452c1c9808d13e6425e71f8e351afd27ce31685e30c2e233c41b88cd20fe277494692052232425c0a989f31aad3f461c987ef157f233483f808d209d0d761ae8831a80218e48ae435d87260234466883d06ba235c44d88cd107a232c83d8393011a20c4226905b157e3f4461b4831872620c4466883d011a1a1a418c3930fde18e4466808d0b724a34418492985ae24a28aecf710ca5456e42c895aa2a7116c22082d701c6431434e9131048208fca874d1bacba0e0a4eac9e11c191bb631c86171a35092e222845b0662106c16e91c50c660a141418719013e092c376872313a944fe22682670c7222bc6ba5119a12e3882523c45b08820b5c0718a47226227a634e89e89a37232c4668d1b20f641fc95f914b01c620b288bc45b06421e6c887c28301093f0e0718d109a37232c466907b20fe452c71590e51be9077604287990f26044c141823f0641075e21181dd1a364f0c41d81d71f85077682e84231a3607749e1510b907a31a473192c521ae10ec70051099596309286ec63921ab185cc0a4393872642663248c2b8a9a1ff2343c68718d1160622d82d70886344449380e101ae044c00d88590b010e4e0678393185606ee23d8457300e42649a1811303760c82855c81325c940b696a87f486771c4497241f385ae40b40f98457300e10dc523833b0ec6247a84cc4372f1246043a35097a64643946ba502d81c60e8a619c4372f1246043a3828302264c7a559c8cb20f6452c71e45b99196233483d883d229614c21c9cc33019e0e4c2dc9785119a20f41ae4a51926a50aa2dcc457086a0b5c68385e3212e06721c9c54d1866033c30b839314a240b431c8c91186e323c38894010bc6234440992e5184209e41f38a4b08320b7416f91f30b7246443d78c51037a06d455945b987ae10648f991910b723fca528c617019e2944816c5e3149929468228c90872718e42a68c33019e185c52883930bc65e0c32788cd107a14c21c9c6390c2e0e4c2f1864f119a233c41e881128563f746d689ed07c20cc421c82dd05be0a34a1789e7037a06d43d78ab39566006a146c3e10662178c22b8d1507be1b5cb6787d90f461e148978573298255bc14181b505190e4e31c86170bc6193c466883d0725294631c80cf08ae185c21a82d7205a29442f1864f1e6e425eaf49053a9e6520439790ab292e020408989e894a3033c81686170bc62942816c9c1205a411608d8926a05b18e4a1d8e209fbf185c327854716993f76962942b1ae93cde46588cd20f620f48a58defa58a37e26bcd637075235d421883a90bc6185c4f59783119a20f483f820f211e054c3c297bf1afd359652689c118a1342605e83a298671f6c615c6490a9a1fd260cc457181b0b5c9b84bf18f1a4b9a439c42d01a21c444478873264d2ea628184e51525223e30b88b9111e4cca56bc38515c929de95b8bca949f1c5c74e49a5986e306457c47cba8160e4ea158dae8547062c1e58f4283e710dc071892925d25e9209fc5e105462492067c0cf1bc607cc06783931276186409f8b590bf202343e59055272253d249dc61b18f91f2e67b89051d11141eb688fc487270e4c0f9813f019e190c5ac905516521e8467b4393827e033c0468b591b3a31f482a81d3ae524e0a0e7c3ed059104fe0678de303e60e1449d80cf027e2f8c67b86190c3617e430a864303e631f4744843726c2439c96a847b073646948c08153242e384482a874707ae5e4c7198455037a106c55291bf072639ac2c687af0522269209fc1f3070a033c67b80cf17c6178c067893b1d0e18e4bc1972d0a0e033c71981f3019e151c32788cf102223444098e6b1d121b5421c81cf18fa18cc10e92050ebe1bfc70687850b0e1f6409f81d2839f193c4678811119a20f40c3943b1c220f8419885730f465b3c3e883df039e1e146a4820f25b210b46ce45078c72193c466972d2dbe0424083907f1f8a20f409680cf0f9629dc6bc8507282231523e5c0cf0f9607ca49dc1f3070a033c49d8619095124ee82a8cf70c7209a432788cd09521f2e83f935d251a3842254c7ef1d11033e06784a91e6e1f2c49d8a4f0196243c5dd8def0e2237bc30b86490bc65e149c788cd2ef603f445a873f0a061394a57490f8c2e243a527c93b0f9612a406781f315ae2caa49dc7cb1e6e12a404680cf03e62c4c5d08d651ace58143868c232f0a2334468907f10264d748a992e51ab21e1468483ed0aca18b40c0893b2e551f2e30b81f3019e12a479b8fdd09c21f2c9ad8ba917e2293c2f18b8a97e3032c30b84e1271e03f4937935b1a0d2ea60f980cf09523cdc7ee87cb26b62ea42f18bf12c4a2dd25d4d35b0c2e194c466883d270632423e5cfdd011a198c6d787cb149e185c2708cb68f971f2c60696050bc62ea2606c5e316d1) (q (ReplayFast.packedGroup 6 0x50446c693231cc64d844fa8153156a38b24fad0e701aa4d844c480848e33185c06784a9074b00cc06783850c2e44041d285d70c9e233483f941113ea1ed438c8d4a94ff1eac66d49f58c2e4a343f78a7b13e7120c7c949d59ebe20c60c8818d19b50e9688094112802233483f8da526461fbc74a4033874a033c0198c69070a185c6428c0b0bae1fbc6b28163192100ce1d28617019e00cc22f811710624e942f1864f119a20f496286871c020b5c88394470876525c11f4831870a00ce1d28617019e440401985e30c9e233441e92c50d0e3804ba6910a8067033c880883121921fbc466883d285641fc30b8c191f663f746d780330b7120c606787ef2202185c60c85e30c9e233441e942b195e35e46d144a999ce375c2418e5887fb105496843a5874a0ff43f78c6887fb0e9430b80cf0fde4e942f1864f119a20f496286872e9a38021d2c0cf074a1ed41fe8c8512ae31721fec0cf074a1ed430b83fd08f65dc4466883d12ae14c21fec61709521e84bb888cd20fe0e1473183fd1f4d1e861c28e5889531ed430b85e31a9612a438cc4830b03255c66d44a99c6e5e0c67e43a5819e0e94254861708f65dc4466883d0d0e4a347ee447b9d2a0ea46d243a5819e0e9423d84a9990a31a46488163251a314223dc45d0c2e0e1472c8e632ee2058c4668e0129ee0cc421d825d15a6106a1d2c617019e0e946428c450906302a1d2c0cf2202185c23d8d071ee2339ca1d864f086a33441d288cc8907114c8f6447b819e440430b8651119641ec2f1847b1cb259a46eb447b8c2e440432888cd107a4b1421a8e7b08a647b470b8e95074b0f8412f40cf816e033c5f141dd889238ca067c3a504d2033c0468483016e2c6425440cf819e063c2c08483016e07741ee871925aa1e84210841f08f635b23d0c7a108d2224483d8e33284a33da3d0c449089a334a37bc44d14fd077613486490ffa033c38c848326c2439c06a81dc8b0309a405b8e508907251c1348581011a02dc0678b431b06318430d9383107a233487f86f719b9075e211861b0c7211340eb864f14ca120ca3f477f90b206122c0c58104d248aa2c0c0cf031e02dc2c08c7d19ee4154719861b2f05160638c80cf016e09a42c08e5118fa33dc82a8d9d089a10841ee861b1a3d1c6613480b709511bde31c98148953394467b844d1a4d09a605b826917c50a3603d83c703cd09a606790ff016e33dc37b84a9016e09a474387190c721bdc05b9785119641ec8a58e332f0a233483f88cb20f6234431c808d095202dc0678d9d04d625ec1468d488e3302dc5ac46f7816e33dc32484a9016e1c6481686392f0a1bdc465907b229638ca38cc0b719ee09a605b893b019e178c31c826918fa50ec4e08e108e2727ac87a8fc48def10dc4ee928d1c221b0e6ce8e091a9119d60a9879d2f7d12a633a86450a9a023405b8d9d16b212a482a86190ca6233441e93830f4231f233ac54d011a02dc6ce8b59095233dc82a86190c7209a43299395119a31f483f935d2e8651cc708456b8e22397a297c7630e31096612c82ca874b43fc06740b7819e43fc05b4393810234420dac42516ad02de0da80b717190d76868843505ae0e8c34e90e924220fec39982af0dee247a0eec08503ba044c7068763222d06d631c80b70c2e0d740da808d0ca2235c44d8bd715962eaa0dac35d036a18e405b8617019e2f5c5f994012dc2233446b80fd20fe226c3898acb17ea2eac49382d717a23cd45e597fd16ee038c85a941d173d0d760da8639016e185c324835d011a194446688d117e62b945d588b5104a204c418435d8c72185c5f99401119a20f445a835d175638d4a15871117ea2ddc87380bd17510d7606782d70c722fcca0088cd20fe20f422b86170c9240b45bb89ff17ea41145e88451279e285c0c380fd22fa0d742b583930efe59c21c9c6430b9e14bc549435da1b245f436182d7086a115c33a8cdf017a284c5e594812bd106d605b81b506ba02345eb8bab06d310848b0435d819e06d431c80b706ba2f5c7ef8369089a232c46b907b1136416c11493c32f2e061c07e83b707b62f44b118b9e86bb06d431c80b7019e2f5c7ef8bf5089a232c46688d7084a41ec83f889b27865e5c114932307b62f4407e8d73175506d60da80b70fde023431c8bf51c6a2eaa0dac0cf016e1fbc31c8fdf17ea233483f9323175610d40f990d716ed068e3a69486816f02dc86e915c816f0d741c9808d0c2e192446688d1116a209440980b7034632dc4188d04834702dc1c98b0a816f0d7432487fd0346232c83d8639229623444098825119a22d41ae8393011a185c32481b5016e2acc4188d7e816f033c04688cd0c72232c83d848d11a2204c41288b50c2e192405b828d074a20c606587110a0604d433dc75b09ca465a1d2cd150bc606f2146c63308ae0f9c1d08279051a03f42968225063e061cb0f428d84f2190c19096230a3e44f20dec8cf1022234440992e50dae0f7c37f89d4816f115c31c88d1104a233445a88cb20f6185c6d680cb288635541f38279074202dc3d781bd0dfe2ea20dece0d2a82027c00f850510fd06d60d188cb20f618e48a588d1104a233441e835d07260234067830f0c9203dc3fa84391b3e16e42b084af09463bfc2948ef704f206d4a159443184106d64678811119a20f461b8dad0cf60a344f641a38726) (ReplayFast.packedGroup 6 0xaa20bec0cf051a1232076c8cf106e233483f807b01da06f41ef81e702fa0634682428d8c2e4adc146438f99465e0c69a42a99a42120c651428d8fde07cc3da89571c7e058c6fc41f38bae18dc32788cd20fe233c41b80ed13ba34ac0b18d56831307cc9e040ed80f60f7c0be81e7031a29ea03bc617019e01545c386370bae193c0768b63051a01dc5b289dd16220f7c0c4428d970e093e50d8b3e83e703f440b4189919e204446888130bae1b5c3ec87852c123832076c7ef16ca01de0b192b7166d015606781f301da03dc6cf861705520a3419f838f191e32144de8c370c6e175cbb8871113b63dccbbd88cb119a234403c8077117a21b445a881305e2140c28087090ebe093c27384e90d4e21444548803100201543d281890b590e3e5288da51b5a4324b0288cb119a36bc440883d0f3a500c7a284010806054c55d97bf0a610a36324828d190a31442eb838f07ae276c77a83e71e1d0aa66cf8599190a30dc31b8e350551166649a87ef0f950aa63f78c90851b185c49a8fdc81db03b430b81f31a16175c31b864d119e20dc4688825119a20f44658881086a0a342cc838f05521a0462e8c210c062ad2340c43528063d14200840302a62aec69a83ed0b6d180e1f681530b6d0aa603d83df03ce06441548c5c871f185c2eb86370c9a233c408883711a2219c41288cd107a232c45e8881071e180c6288c5d06560f5c0c887ab07162aecba985ad089e229a301d4030eaa10042018abb1bf1166614680ed0c2e07cc68585d70c6e19344678811106e233441e8435019e16641f083310c061a0464d923125b91a0661086751e89180e03d95c507be054c0f397bf030e1e14b3d85728b33115430b8d0b0bae18dc32688cf102220dc4688867104a10d4324838f26323bd21c7c07b0552323c6ee8c508553032409c428d891a03b63f7861703e6342c2eb86370c9a233c41b88cd107a232c44082a901da0e3c62e8191156a054c301828d0b31180e1f6876f22190e3ea0193d50802100c55d8e3e81db07cc68586170bae18dc32688cd107a0aa483f8435019e19241f08331071e03b48bd825325b21bfc1b5878502a61f747a28c90871f0f7c7f996171d890aa61548c9102c63142154d3d5214d07ce30b80cf15f22d6c86488cd107a41fca158b1d03e62d8c4ff8b6515f2033c5ad90c9119a20f49628b37119e204441b88cb1102175c1c78b3f03221eac1e5838b03ce5b3c03a829f0d9a0aa4588438f819e2d6c57c90c9119a20f49628b37071e07cc5b1843511a2204ca3283e12462326c588901f25c90e3e2eb8b0b20f2120c4e08b2c83e72be486488cd107a4b1459b88cb11021fbc21a8af916ca1a0486b825f04a62cb41db83e1162207cc59f417d83d2079c0a98187116500ce30b80cf00660e3c30193a51cb239842eb864b119a234445a881313e6191c08c91e328223634388914702fa398c39f90e726c202f48b18a9f0a0527ce0678033071e180c9d28e590bae185c730864b119a21b4465907b0952339c8f69783278210242008e2d01fa2d5c5238e631b1a1c4487380bd05e51d3603a937b1a79180e1c284370c2e033c32491010e9a21ac52685d70c96232c46688bd116a41fc4f9902d22d60edc5108cdb196e3ecc0c8871121ce02f428187ab0c05288630b85d70c96233c41b8ab32f06054c9b0909693e7440430b874d10d629342eb864b119a41fc43688cb1102352c2418cdb089e50444f98cb721ce1c4416780bd14420bca526ccfd13eb248471b486b9c7a3a4c68285d72f051d3688084370c2e192481689dd0e9a21ac2eb864b11a2233c409883713ea45ac1db87f526c2054c5268ab38bae58ca4fad1010c2e21ac2eb864b119e20dc4688813119a41fc4f9936102a627d4526ccb70676328a4fac5d7031a120c0f283df1a4127ce30b89f31f6521ae8808da51a9a1c44a008815a15623423a6d101086e19247498d050bae14bc0c6916b0c9e0edc46795c70fe90bbe21383d3048e250417780bd0816346a38cd09d240916e608b899e8a5f34142418df0871f00cc1c7838524550e3e0198617019e440429785d70c9e0e3c46588cd18d2339c2548e6120f620f483f93c12f0627fc34380fd1c5a249c731438fa2020e3c2dc86ed9436336a2dcc6170bae193c466883d23da120c52685b91e6e10046a58d0904210e3e88085d7071e4a340ce438f8c2e175c32788d11026233483f883d119641ec32491ed09064f0420080fd0dda4d141c78c91188a10e4493916b251a30dc1f3833b1de90e3e30b8479258a1c641c78927251a35d238cce21138237ca376cc8f258a4a3470f452fa202185c72c8c8519fa500446588cd20f620f48a592c51c6e4a3470b43a58f0a27e2125c11710d646520f9c1910f562052019c3a521fe185c0678033074a07cc9d285e30c9e233483f88cb20f639643768ce71b1a47b4bc193c12646111c71680fd1cc618cc22287190662092c8e283210e9a14ba38cc6170c9e233483f8d8d2646398c0c688cf106e38041eb95b28ddb454c7e186ed19cd07ce0f9811723d64654303920521de051c3a3806d263d07ce22b9807076e1fbc21b81f30c2e440438c85d70c9e2334467907f106e3ecc0c6917503c91c6688087ef03e65004466907f1b4a4c8c74a43a58066185c06783a5274a178c32788cd119e41fc41b87191cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50445ad4041809a00cc30b80cf0082031414b82a916b636940e282f1022e47ac4c491950c0e183c0d889950e350bc6210861719aa213a14bc0410c2e0bc431b85d70c9e232c46688d720f641fc44d8365052e0bdc58e85af16590bde4c482f70c66439c06a871a85ef26241988f930b5e51446d78d152de20f8ca9a87851562042c4cf42f18c2e2d6c6d28aa3038a22ba062c0cf006601340208617018a18dc2eb864f1196235c83d889b06ca0bc40768b3685e30bc42dc80ed19a10bc6b638297996e16bc66240c580822d6c6d280c52d8e3352062c1c50842185c4274041a56e031430b86370bae193c465907b06ca235c44d88cd20fe0bc422d82d705ee2c2c59b841f00822d94b38833728a22c447a8829719e10106b2087e300822d8a17bd15325aa291c08b8b8285e3031430b86370bae193c46b889b28222cdc4f28266818b2d6c07181c505e2031495f8e1685e32a8c66a8117148d0716b639100818b099c44c88b9280101360198463019e013409685f1282e175c466883d2a4a07140628c5d0786570a0e2c12d1b3e03dc77c40c588c604b42f89417119a20f4a92861705ee302c2eb863721fe31141c781c4809b033c019804d0c2e0314154c6370bae0676327813fa8b6235a076c3cf08d9031630b8c851b4a11ec068942b108222dc06280ed0c02407c28140eda85620f446690d4818b321430b96731c2d013630b804d018a04fc31b85d70c9e232c46b907b1102226c1b2819d01da2be46058c4518ba0b5c22f8117078611240c8831d2bc609b499c40ed8c9e233441e843b0846084405e80ed176e111c2249755120e2cfc16b81172a3a525c4f440ed8846193c466843b01da1124baa90d71c7d03b632788d71136233423483d9078603b471f419d8c6e175c32788cb1102112c0ce840308462aec62e419d8896213a09fcc851a7e1e0a062cf77018a18dc2eb864f119a20f409f84491bde317209fc64f11ae226c1338a6508463142062cd3f027d01360ce82a9009a118c342404d8c2e18dc2eb864f119641ec1b2838f06620134605956d1889013630b86370bae193c465907b06ca0e3c4668331087601341ab956d066237cc1788d20809b185c31b85d70c9e2334465907b06ca0e3c198843b08ee55b421d86170c6e175c32788cd119641ec1b2838f11ae226c1ec8477084620f41088469088e41740aa8153119e204483f8df314921354b7887e329ee1e1c27c825d06be488c16c8563036e1da402680c50f521b44b6744779a0e435c662438f8c9e235c44d88cf102220dc198843b089651445db8c0b18421174a32825307c627bc96c43578662302c6838ca305e30f8c96842a9866232140eb8cfd0f5a55b46f4419d838a185c15486370bae193c466883d06ae071430b86370bae193c466883d05e2232c83d836511ae226c324819d022e33c4a288ef486af2cdc9d78af885e336e49d78c448553185c5ad8e17190a04fc6f492c519aa045c422892712323a54b2091131d25071630b844b027e18dc2eb864f11ae226c1338bb718a104fe70b82c7190904a620c841306dd03b683f84252de21f8c53287850dfe0edca0683531821010637f80ec80670104915803300822d2430b80cf0be2175c9d2864d055204a46c680cb11a22094324813900ea258a094c04105523634700842700662d2430b80cf0be2175c9d2864d11a22094a218d3d119a20f434382f1119e20dc1eb813f06ae1d3c09493ff1eba07121abc4e919cd0c060a98ab2827f185c2eb864d11a220946c694430196233441e8687119e20444368a8f1bae0b3c09f82f30dfe38343c287d50fb21ea43d2870685530bc40678033008217c45a4974d0e52185c2eb93a50c9a233c40888cd107a232c83d90cb1c1a1e144fc8e2d055201dc25442f1808241d2154c441218a036416b845b01da037467384770639090640894da83e7243c6ae417d962e50ac578412381da44c43928241047e5602076c2d708ba110486280d901ba106c18e81230ef501de2208978808300cc02040558f460e82020c041256e0152020c0cf00aa2e1c03b817d03e60aa448286170bae18dc32680ed119e204441b88cd116a21b4180804110d6166465b8cdb01961c444fc8ab50a020bc409f85cc8603185c2eb86370c9a23344368d751c3e33447b291ec8083115430b85d70c6e19340768301119e20dc466886d07ae0d5c0208cb70196109c3888e152ef64c9c9c782cd0e7e5434662404187ce185c2eb86370c9a233c41b88cd10da232c83d947123da063455984090802079c0a98e1500ea0e0c6b4804126f50d5e1f385d71a0a14bc0c68ab304f2079c0a980750706010416043018c2e175c31b864d119a21b46aa8d151a56328c38880cb084e41c48f642a980aa033c5c3817d00ee1fbc0f9428d831a079a0f9c0cf051a185c0f9428d8c6e1ed44ab9096831318cc9d6838126c105f60678055170e185c03b828d02fa0624154848d0c660c0422c920506ae0e02180cb870bae0e3c1f683008553033c5c384551382277454282a8831305f402a80770c2e033c5c386370bae193c46888252ac61c520bec0cf00aa2e1c03b861702fa18cc0c487b5187e16042ccc6370bae193c46788372f0637e41eb84e9ab5a2aca0c4c63308aa30bc5c3828d0c2e175c31b864f01da277431b85d70c9e232c83d8ca30312) (q (ReplayFast.packedGroup 6 0xb4620982dd294102a65f78549015103161db825e81830b5c21c84770a6a0a1414188e719be43a2054cbef018a1fc406280a917e62f5c5f18bab01820b4438890e7017a2b045de42d197ae0b545f182f115860c3c5d58b8d15ca1c442108acb0196224c44b886d116a20944098e150a0204d409c875f25ca1d6c16881010d9d0bc65618bab171a1c445658897102656dc2ad8bdc85ab2f8c060cbab13062dda054cbf317c603040628bd701524bb42218bbd15ca0b545c6898717a244541e280bd104e03f48e88f6d14362e1a16ad2ed15ca04149768ae512d60f4453b40a985e2156c05440c197e62f8c062847b0b3214bc5eb881d0c4a0c3c22182e312fe2e345728b9f06ba544c36b844d1126225c44a881310224b943ae87091caa1c0c356874511d223b446d87a70ef22f448518bcb083e201c16a80ff0182209a23dcbf3018a16042cc847b05ae110c32d85431f360cf45ee85d909aa17c486f839b158916665f992ed0b032f8c297c0c50a8602a2274c4430fd65474afb44a988861cbc34987ea85e32ef45eb8b7712da2b92054c0a90cb60bc42a58f9b0daa17647ce85f109521af435d8ac489ab3e6c7ce84bd1f2d0bc62a582f08953110c374925f0e5e266a054c54b17ba196c054447b88861352054c44305ae0cf425480a925fe566c23d89ba8153110c16b83030cda0cf423d89bb015602a44d882bd057203ca254c44305ae0cf431284a889ab1cbc7b344a9888612a43f59541006112a63f2947919bd11ee3a986c91e3911de16b845b1e650d8676f903b1db90bc61788bb086bb0f6c5cf42f195be2f4c4b68b6c818b2fbc5f182f117e62fd40628663255503165f18bf3018a0d743ca8b8c86bb2fd42a58476818b03145fa870d0c3a152c23b9283017a2ef44108ae4818b2fd4386861d08f643441db80c506ba207495a815306c22dfcb20878d122a4bf44098b8125ca27745bc4361a1a20b5c22b836086bb43fc5b340c597ea152c23d90d105ae115c38684352c0a542c56c80bd2f2a43a41ae80c5060511ee2a582d708ae2fd4386843515ca58145bb92b5300e12a423d8849109a41fc409964125ca2f2c8a48b9e89530b5c21a89dd13822f2c53597de88f708845e8945f17d2196c20d8361267a473a23bcae52c0a2dda1c5c14512350dfe3c28a0e85e30bc45f78bd717c62fcc5fa8425268a246444d912d177a28242268b8d25622074572946717550db64739114860350cc04292f100350bc65f78bd717c62ddc5f98bf513fe581448c8ae5113644b45de92b1159e2e3214fc3bd036f06dc962426d88921c12135c2430bf65e0a0eec7ab1201073e39f95e0833b1864b4140558bc60672004c033019e073c73f86370bae0024728805504d638cc0ee819107861c1463e84450c66086c2368153296509ae01981cf019e39fc004805504d631f409f8033019e39fc004826d1ca109ae01981cf019e39fc00480551ca2186c8648423119a235c41e889b041e4b14a2881531c22352421f879d05e1015672885d70c6e3a2421289e31196233446b907b20fe226c1b2826b2ab644b4a288cf71b3a38cc6f1964d1a9100260678033001238cc50d8e7e801311540678033039e002402a8cf7053e062463e429f8066033c0e7800900aa33dc21c84551cfe186c86488cd107a4b1414f8e1080ab39fc1b68c7d027e39fc1b68c7d031a11542eb86371d0e0c042fd837f16b2194c46581bd20f622f46a494710b520f9c02a8de286ff384421c92d513ba1b0a180ce7f06da31f4319843906ae120c4678de3106e45ac90283b706010db630d90c923da2334200883d258a083c33a8e108013115406780331cfe073c744861906ae233441e907f04d6367421a836d19ee002463e924322aa4b143c281532f7e38421b6c4350c320d5c46685d7031a120cb8d8de301fa435c40b8c7c853f0f8419894652a3a1e7437d836d05f6447a0f3c62b06fd073e01981cf03ce186474487ef1ca2033c73f92b704db3844076ca9b01d9090e22887ab0159079e06780331cfe0d5c46b889b03ce508472841e78fde073c01980cf1cfe3a240b192b71c21073e019893b019e00cc0e782a91cfd073e019893b0066090c23d84771ca231f41ab88cf102220dc466907f107a232c44085d71d12455484781530f0a5efc71981910f560f2c0f3838b0fae01d4136829f0d9a073c6a4447b8fde394223bc357119a20f463e92c51c21090e06780331cfd06de0ae95cc81bf26244cf810b048626ac042841101be1d1c0db91fc87231d3c3de412388ba110416b8122871f0f0c1c543578c6e448a17bc3e31a9d0bc61f1930c81c70cc407142b18896099a14bc3e12441071603d95b4827f0cc40c092bf2ba20f8c4ec40e3a0fe20f466b40c587220bea020c2dd223100ce0198041019e118c09685f1027e505a026c3cf2b8501060268033019e010406292b701c606c47bb8617038a18dc2eb8a6521fe241a0e2cd3f1c6e11a4448907b284a1c2a071c1b11eee185cbaa80e30c6e175c53241b18842107c6ba40e3aeaa38dc6d28e171bd20cac2108f35059e5b6a062c617018a038c23197d10be22cfc31b85d70786193c53288cb0806220455d40c581c63ddc06240e3888e1124baa8907167e0b5c08b80e304960c7449482b10281031630b80c50c6e175c5328425083e388496a8b36818b) (ReplayFast.packedGroup 6 0x508a360d3fb019d183e30d8d6920d25fbcb5197548b8b32446d7939916c913a612f88cc8947112cb7f97a7112620f44368f55094630dca9e8d9c89474e643a58c7c875f52a441b909c869f186c69c43118bd61b02140c32b089e59dc44141bb8e2e0344a76932282a310440a841b7800e000c0e441439e9a3d1c0ea8ea68227011c24c40e199621c9c66540818a82020204fc6a7003502261d783aa8103038404f84430226020416b95e908ae414a040c09f0226050c07080811c7620345b991ff1f1502061f6808906660202044c3ed25ba105c83b4081aa3a1e7464d92d901020cd40448cdf05024c3a0a1c0e1251a044e3fe80e12e9a027a070ce1b0286027c08992d50622322c0dd81b708ae0b5c7428e3b0c3e0cac070880c862306dc822809e836f386c0a181b70376027c08992d51bda322c7428e3b0c3e0e141958c8b08523404962818b062220ea0dbc1130fde044c1c28e1b1d0a34040a18113013e4b5464581b708863a6432196471aa61b5c7ce862b0aca1bbc25484a30bd2475c2e2422b80060612070c143258a20fc43e815d0852072c04f84432bfe0d3c122878506060c1431580e10efe575a0dbc61f1bda50647474113813e06dc0a181cb0ffa044cb1490b6836f397404f81b729324b5411542c78e5e1e64706422b89d2050a0dbce5d0c1e050c0e59629036e4e9c68041b78ed2322c0a18e1b036e187c74241b7858e111c2258cbf1bca08ac2ee8187036d183e22681430ed213a67428e1b0d9e322a1c9c41708320fac1d54113924e044c23b8392874718ac3c98bd880e7491c0398087010101ce06b924714ae47fc0398080871318ac27441438a82050a13fc3eb04fe47ca0a1c77902861fbc72e414382860e143fe41438a9a1dec054809f0ffa3a640a1934707de43346f6860f0711050e04f8d010746038406b8e991c76110c70d862b0f061fac71d814314ae17ac2b286432eb246f4253878e8f07027c70d862b01c2035c74c87e50286295c2f585652bae13f407a4143877e050a1d1c09f1d320e8c3c1924121d20c1c1f9828b1b850e8e1d183ef1bda326c1c447839c761e0c3f387e50a8e17ac2b2929515251e0e70d83bf1d32050e0a18e8f212622042a388ff0e3639ca3bdc09f01521de422192291cb91de62318c2a8ed34b5404f44eb89d620123a3c1fd0e8b026c7d7462f900623e43c844e7821a1e6a0b4c33702d247f2115c1190455027e2a6809f1d31123e21c954908e9079e42f879083770ef40f3416f885a4d3a04fc09f070a1d1204fcdab02de027c0dd93470e8906ee0b7809f0e8a0fbc0dd953b1bda0e266a98d971c7506ee04f816f0e8a0fbcaa4907682df027c0b7874508724d5c70d8d530dae5a3c9428f9c82df027c3a2843902de06ec317932d1c365a3c6a941bba0be0e220b7c09f0e8a0fcc3bd809b03f24d8487382c1059622ac140850500da1ba426d8204813f36ac6808745037605bc04f8e3b091e4fec406448f9d0a1c442478c8b2856139c30f80d110823a3c45b8ba8891f115cc0391492e76354cbab86d7161a3e721c4cded1916589474241bb813e05bc5f78ded1c76062c0dd84ed15261ed40e181431edd06ee742962528c105be04f874502de15047428e1b17de38ec0c5967925f63a3c0dd8c8b2856187c41f8389053e21f43df886083cf0f5c6fb416f813e59e43a28ded1c76386c3bd82cf0656109c99490e71d0a02f43889272813f1d143a38769013e3a141f0833108721e740f397bf2ade09e40b789ed05ba006c04493210a76123a04fc45507c2601c645842d066210e4388942b01a221044f691c5023621c4166918b05ea027ca9847698e8a1d1c5f78ded0ed21de4645476987c2277499489ed21ce354c742922707be30123a3c7450e8e1e0c6458bef1c360f5c3b4815d085a1c44a1580d1108220fc08d8871106e25046a983e7149609e4b1182cd030e0bd40f082451d151e0e3a3877b991637b43bcd6250ed3150474247478e8a10e44ee8e1b1c12354a3a2c7251cb91d063ce8c308e4f091c64e472588c61ff238dc5d915a11c563da878b1c750d0641e834104151c2e1ee894e8e0f0b3c2d78b0f2be9073e0e7875a82d710840b541f9888a18cc99581f88d9f187c163410f821e024436747038bd6081237ac1530f0a18acb2146d1a3fe425208bc2d7022d069606b808114ae021c102410fa826478c20b819f034a19f4040810e8d9f478c08c819f034a092e040814082ef187c3934117a32a19e422f8117033e0694125808102ed0456043801a80e704540394177813605020b3c16702ee006a364c6ef1f391b0e0c3958a8d5b18ac214844324da08440a980bd0b261f9486246a785b2043a342c3c528791a0625386758bd647ba307c417082a0fc496e44e79a0238ec3078daa85a7139c3a0870305a61bd2307d6cd2855181e1e289708c071f642d087d28b9b00040b04239847208ec44445b98c4649422ccc25d003516062b285e70c46190444e921d023a300c042951b135505ae0b593268ab7161c706416b961e05aa1aac3d52649052686882d708ae59c487393ad26c205241aa8be511cd0f361e683c121e50f365c983cd177d14beb318a0c86bb0d74bd78fe889ab4adc5bb447b8db601fc75142ff88620bfa1aed54705e21bfc1db90b885e3094c85a920b2f66252216ac4170679))) (q (ReplayFast.packedGroup 6 0x40e36085f08023040c00882511bae5104ad8879a84a300440818251070a375a128c1031b720944081882c8a0f141c621482d8ab24fec3bf882d10771924a9487f4905b2cb495b8653119a20f462293991ad1141e620850718450d4e6b38e1d1885097e5d780331b990946128838504bd0946081825f04a2038c5d642518ab21fbc6f98bbd0c3219243f793fb04a24adc1ab88cd105a1cac622835307c21e6a416c5d70c6e1eb66228b2d272e35a22f0cadb16d64e5c5d0425f820600446eb41558cda5802081c103070a0552081c5e1011a040c12f8d0b2b621c063da89571bf117862f0825f166d17860aa825f020651042f0870105561eb462847018c9224143fa45e182aa1fbc380810302aa510412f83130a7e17843d6c637272a35d2380c15526a6040a2f0cc25189e4d6c62445638192031c6b6415584be00447004137989e3094bcd8c4c8207097c0aa85631a1604dc5e580092f0a233c408810321861e144fc85771bf1040e5e580090a76191c0814563979641bc004415584be0554275cb37179635d470e8c5082ab13ac4828155245513ae12f81551796097c70f8d751c42056e2f1850682ab097c09bc53f0f59040e3d686371c0e174c32988cd107a387c5348e2118a218648aa89c50e022f2c3298b3711a2209427b91290ac604dc492815b02aa02fc08184eb244504de2f08137166d16de0bd843b07e216da1e4c3c92601209e30c89c50ca21bfc4668a192a2d20362bd9128900b06443d585a88da3096cb8844d5a816495c05e8aa684bf097c1c3c3852131097e26a80112afe097a143c7ab167d097e32487fd16921b444028d0b0c365dc446588cd107a097c69e8287104e38b2143c7ab070d097e21d820907e2094c12f8e630a7e1ca41439172870f220410483870806084429f97388da320146c69399107a23344208825018e186cbb885f1035220b440686d0905b04e432980750ba24eea368ce2d0da234f2413c45d27460f94abc480d835211749d183e52796296a402d57f283631a23dec82d1c4513563de801109aa201422c880d03122dda406c80509aa00243f7880d191e5e1446888132a3a1bfc3af86d5104314ec63a480d801241bc482480597ae135432487270011135640684d484d32014134480d81c61232402c631240a259c10e47e7a0fe20f4218940b22aa1f8c05e81530dfe35c23dec7bd00221f9c004838517ad1f9e2a087bd80221ef40048bd700122b945f180cf17d218dc30d865111a2209406486471d011ef6008853f27f61ef427686470c3618a4246879d0556508c46688d1107a204c3f3842d2732083c5a4815308b25efc60b47e7aa3a1bfc3ce90c31b5a1d7c36a87d58a7636523dec7d50f3a430c15596d70c6e1ef23eac3130bae174c3e5c53b17b91ef629d939515c11eb60048bca8f371ed47d28dc90f5637a23bfc5e30baa2ed2008c77f00211e2ea158ba48eff118c84c477b81364b023b4ce7f0f5638ca307c00917e917f69fd8da4846314fc0ecc00917c500460ec8db900220764596401183b200441188d0b12160c9423186492c9621dcbb888cd107a3114a928de28ab300245de42a9a7265492118c231064a242a118c2310c1e3112118c4630c9208c45b587fd01c714fc004401183b20aa468580e3188a00442fe8bbc81c7175421d9423119a235c44d95130e7637cc6908dc904a6038a154c559188a506c2ac8c450ed237cc5de83130c320aa22acc61b046235a46f99069172253a4223975507b61e140d38d212a2a1562118c61b1ad22e441ee8bbc83b307641188b3683b308c40ec84630ef61dfc68589df2eea268c4d4477f83b208c43bd844508de08c422584630d8217c431b878b00122e8c3bf8bc28f17118c3c3c6492c951dee225877b1a1618dc2ea834f18a11dee628844b08c6186c835896d1ada1d843e241d98462076459b47618c6e19be9fd85f083b308c40ec8d0b0cde110423792c711ae226c896846d07ba2f22337c637089617541a7866f189d0766118876103b229142258e211f12384438b8d7483b308c423181d910d22f2a3b0c23118a2186c8358d74894717542f8438180122b92118c77b094608c4192844b1a1618dca9d879d0baa0d3cbba83b707b60f14a668253182108c63bd84a3011a1924ba68647087e18ac3ce951d26fe08bc11889f7152a1d84907837303060e023bdc4a30ef60c9422584632a7646842f886370baa0d3c329977511ae0f1444d85af184d1e0e01b919e8ef7128c95b877a8eff108430b91428ef7112c231877b019e00242f886370baa0d3c5b78b690c2e2b1a3bdc4630ef31924393c43f0f3a44aa2fed4590011128e95b84a316ca112c39387791a1618dc21297770bf91de65b284252eee118c225846b131a224c44c878520fe22e4bb885f1209e05ec2b285eb23ba2d62393c4a316ca5ddc23184a3084a112c235889911725dc457285f127f60022251c7272836128c6858779089645123bcc637089617541a78c908947112cb7f846b113222e439387790c32128cbb883128947112c3bc898d0f0a05ec2b285eb23ba128a3bcc44b2dfe11ac449883d0b891c9e95b87268ed3033c3a5c4ed2cf91c9e22587270c921b041288637192222345bb47278e4e342c31b84230c36112c2fec5d50bf91c9e211861b0c92112c235906b113222e436082512dae) (q (ReplayFast.packedGroup 6 0x97e30d9770815b054c22986370b36120c0c685fb1e8602b41db87a324b60d8c89740b7806601cc3458433002202dc3f7825f07de1614274910108ea3a5420a8c8525a25d6a12fc0730d1600cc3f782e903e700245f440b7806601cc34580b70fde0c4c74a8da503e632141d485571cfd02de345807300661fbc12f82e90e26002405b8ba485d3155c189425f80e64adc64240b787522f9a019c68b00e6192405b80330fea06961f7848e806700cc68585410e2502de1b480110d1601cc67e8453086602dc27b803307de0694331825f1b423a4416783a9190205cc9a580bd05d1097e6d287111f3d06961928639190a11e46d2403389ee00ca05bc01106d21a2c0398cfd034a39fc6d284530c7202dc30d84e116b6097c32841a580220da4345807319fa1c4c6d280b70c3606941f089f517d1069621684530c3618e45f485e30c9e51fcbc188cd030e38dc41e845506620eac2b9820f0d8e476c47740b785564ca4642409f90e205ba039c68b034a13dc05b8745013e499c03984f7016e0fbc21986c108e9027e0088369013e1fbc3b9808d0c2e138458e808d0c2e13844d283a916c90ba6991842f0e2e0bd204fc4f7016e0fbc219809f24ce433420a82e900e7491c9608091010e026c03942e989ee0ba405b409f8fde023404f877389ee4d4c05b46c1882a0ba20d2c68b0d820fbc92384330ee6433420a85eb02f60ba48468201012206923b9c7450d820da43b9868b011a14fc9a98c7d16b218e4a7a8849107a4e646ce47458d8219243a2477f99225e6c61b425f919a20f4465907b085a5ccc10780bd04bd1dee2768a928ee700443b942e98bd605ec1744115812204523bccd0518162c2ca298cb68ee74fec67b4745a3421fd23a0c53b14491c767e28ca085eb243448a888910e20ca4a7582f48d171a2c3c3836900221c743a0803319fa18e4225941b0f8a3212019c03317d11d063458e588e3b1a2c3c38e7e8e2700245ef409f9a0e32dc1d48c0a80e701cc04f468b8f0e033c8d090748cbb177c62f45e1811a2bc45a383a9162d17362188639114a51fc32790f707151616a148d0a84bb1c141db825c8ab305ec2f593e88a0f177c72244f18c32186c60444e98c322a0a24ac0910035122e486891720f6210c11386c322a90dbe30d84530c7251fc452864f00ae041c466907f214a16121b5c5df22b10da60818db8834b295c0d286a684bf054c1b4425d887613a44f141f3a19a10541f784330ef62e22081c10303e60fbc21984950c320044662863904be05ec2459229219a1054223836b06de1e6c12e8785248e17ac0d282012482061c37f8847044d122e1f7817b0866499c866879b082a17ac174c7452119097e081849503e6097c9a98d0b0c325dc446683ef08663dea12fc011020612540f98cc50c720fbc21986190fb64d4c12f8b13184610c417485d50bbe0c4c6af916f1ac24e4ca0142e988622c4c0bd86390c32193c46588cd20f620f483f92d128061f841988d610f0a122c314964284bf331431c83ef08661f6c12f83a905d217542ef8313272a2c9c8b78b2485d310bc31c86190c9e4e5c466883d20fe4b4410887e306520cc41748b2108a2201a12fd353198a18e430c87db15d638d461e825f2ee2193c189916f1875097e9a988cb20f623920f9c011020612542788cc50c7207cc22684250afe41ec82d8229030e097c2e885d50bbe506c28385590aba177c21286190206072c61d8a311b7a0e2c85d97968ab305ec1f28a011bb5141e08186190c721094226857f20f6416c114817b0396342c2f893e90a0e156407b8de11df1097e24a84250c7211342bf907b20b608a430c81030396193c466883d126e0e2ca0d8c4483e7040c24a84f10b9a17442ea85df04be372c8b78dcd03e630e41d48d5d0aba342a0f9ca59257e342c05e81f28b9b28b40088103092a13c466286390c32072c32788cd107a41fca0d8c390862423c3c285cd08764b3c6dd845128fe0e2c45245cd9aba0ea429f8dcc8717015c1c5820e89e313c424a455980ae109461e8dbf146e5e5c0c98893107a246a283c56502f645bc8ee8dbd0f0a419a278c7db210512560818df3234254ec3cd448b8c722bf49cb8d6328be356a1b4c3ef0866089c114818701fa07f43a38087012210642788a9886a700ac2e6425f8baa373a121c1990485040e0818db882b706649e741038022040c5de815b0a8200220adc5590a7e056c2ac42518a7617da0adc251091620ec219815b0c720da42f183530c3227acbc188cd04be0cc41f092d10a0d0d4e1a98b2a89170944a2c815b0c7235a46f8979b1be50da65dc8ba12f362eea135c18d0bc609aa12fcdc71ab61c4c6e2415b99862df4660815b1949094666292b72a52094424a87410efd094631c87ac82070044081855904be09445de97dd06d23312128d52104a1097e128855704bd094632482510ffd0da631c844d03ae223462142518ef21562081c6490022040c3fc974d0a7e0942126c6190499094612f800916fa2e841b48bb28207192400881030ffe4adca94825f00122ecc5be8adb1d1a2daa081c1030916192495b87ff087e1e74a8e82511f45122e2cd877e84a319243ff87db0b3618dc7cd85e10bee002425784f709261cb438e8f970d16122c44f88a3115223ec3c8865d0ee61e9400f8fa50d8a1b1c7cc91f71f15) (ReplayFast.packedGroup 6 0xcce466907f0252096c2f7868a827f41fc41e8333027e4e648528b3a8667316c7e28e3c84b717bc6c641298f3a03140bd802507e20dd4a1894cd0252105419a833304b60e7221ecb3f272a31721cec67105ce0c8a10fc3f1087a0cc4b0d804106b654d400d4173840e0e740fe40eba48e05cc21e93890c62087c06d80eb14ae1aaa368c6390ca21b06466907f0d150a9e1538d9c8d57022c101468b9cc23f147314685864a03122f0c83d285633da298c90719b61a1467b43e18c72193c4658c852fe63172147c45b051d0dc6483846a851f09e452d417d8c72193c4668431126e1732012c0c5004a05f421f828f02f654743ce91a706e25bdc1b981fb082a0ccc2ca957d007a0b9a147c33107ca14c20bed2b70d1605f401280c50d820c4c92383e10bbe0a3c5a743e1818a05ec0cd817d0d161b0418985e107de1744a68878521fe0f8436886392eee1aaa2f0cb410bc257245a146d1818a2c2457383a90bbe2c1c8b78b048d8317540be468ba56e1a2a359c5d5170d1a2e062817b02fa174401283e10d1618e483a843307de51eca6887850d660a3c9ca873c8d671864355d1032e851a2e1f080c502f605f42e8819b004a43fc345843307de51eca6887850bbe0a3c676468b89462ff467283a927f633721f0c17d033600942f783e08d0f186430d8c3487c303142ea85df06263604923828f91d656ac29d80f682fb4adc1f0819b21fe0a3c2f797770c72193c466907f107a0cfc06281cb15e22d1c498817d211e17343c284510fce0f9459c428f818a5ddc5848ae715f62c0c1d483ef160e0a3c4669423091d0a3e83f87e70f0a0a3a1f0d2b70336009487f83e10bdf4d1c06243e1818a05ec03a86cb0bde18e41f0864f119a234483f88b10d0e10bc71a93972e861f8c6308c130f0a1bfca418d0f18be512c36d8d448d0f18e432788cd20fe20f419f80c50396282c61485cd27aa423c2288d830f0a5be41f287e68bdf32ac5fe9381272d14c60b38fae87c3319c9cb8d8a851f423cba18bf88337118c83a4051a07230046564025818a00948d083e0804b031414783ef0be20f842ea80c5064a0fbc2f8863707ca0edc012977507825be2012c17b07de17c41f281cb067e3e6c7a48eaf135e00947ab814500a20584415882f1436066a1f0c0c5051e0fbc83a43c188a2066412185fb28fd0a7602192f882cf0cc41ad804102cd0a3e062908d21fe031414e828f234205eca8e879d03fa0dc40db9348851f0a7496090ff018a1924147922d02e64d2ca67801503fa07242f78560851f0a7496085d121fe03140bd85eb0bea07f418986ef051e18dc537864f1196233483d907f0d66517c6998d311a1a4294608429d818a54ec960848c851f46bc14e806d03920a3c003924c86cf11443de435f8c3217121aec6871ca105f60be8b4285eb1dbc3f5413f967a4e546be40c5827e0cfc00c90a3256e0b8409f833f00321b0417a82d708764b34067910106ce0d7c1288b8d0dc22f5c5fa83e1018a0f041ae8b7087c309445e843c1887603145b88b9b078214ba1b3c13f2e9a1b021afc13f067e0064170825108760b5c36892cd0d550b8609f833f0032428c09f8d0b0b0a0946004813f067e006416b864904a21cac83995290ff20b5c22b835f2bd109461288008827f1c4c09f80090baa033c5f4413f8e26033c17a910100120cfc298813f17c2193c466907f0e3a0f8495b800905c104fe298813f06cd14c638982f5256e14c21b3c713019e0bd488080090d16193c466883d06ce2f8a170c2e117ea2f5c4bf8b77089a17321f0c3e10c322fd21f0c3e1066210cc31c864f119a41fc5fa8bab2e864b443c2918716ed1c4e29f87128ee7302c5859383196d1d2621291428e8b314c2068d768e3b2e145c5932316f51c4e368922a8dc311342288bcc8da34a34360c25100121aae067856f8b0a2fa2298c0090d16033c880864f0012232c466907b107a15bc3558be328be14c2355c0cf0e261e2c5b8456f970a2d9ca158b7a81270b2413d80930592006c54c8a8104fa47144f8856f1ca509462a08250891f4fec189425184a2192424787f5251a1dec15585d70b090946324848f05ea4a3436082ab0386094435546c18c921dec3fa46b3993e1c7464946ab93aa1612351c64309da4622345c61b0c2e2dba307c6a311990d8676f836120763224773425980122eac0048be31c6a183a049c09304b119a6190831d0d7227c22c2c59b0f6a45e47d24419834610f420c831d06461d24355879f0cd113a603180a2891f1c9c3fc441988321b444f8440d885a186c107436387c6588a194c6e10dca007a17ac33f21fe0062071c1992e6d0066071928d00310b8630c861b16e9006600c80b706d2004495b8b8d16ee186c2ea845328fe06645e8426ba8be060683d88cb258d006605b80e306d2004400c40ad8652103200cc0090bae10cc2cd864905ea120c30c861b030211541f080ad261a1e743fa8c9128b200620c0c2f5256e120c30d826b18b900661f083310c524afc0c0918701b627b417085510cd617dc8ed8573003201b40e08513029e164217ad28d0b36070c66d81911ead031621d842528be06645bb8849018a303a071c369016e48ac07182f500222e3418b8bf50baa19241b187270c2e2f8a1b1c637139a193a18bc5d504990bd65eb80e381c648aa174c6b3062d)))) (q (q (ReplayFast.packedGroup 6 0x11d2066c33f004a02dc081845328fe061c062843326a6030c2cd81cb019a4b3c2b992192f790336229947f03322ca459e80eb125e1732061c33f004a02dc06685d50185033619f80c5283605f4a8e86ff2a761e7421f80250206114c0bd80b70b36186c0d180cd059e16bc2108707112222241229570819b09ac61340c3867e0314a0d817d2a7600940818453016e18dc2cd81cb114a193ca3f81071196233446b819920f620f444d80c30b5e314c3a29733019a064a061c0c5283654ec0618c2682fb031432487ef07de50c420a97a8825304a4bbb939128e104a6229863728fe0664086c43d1afd03ae229947f1652066457740c3867e009405b810308a6186ca3f81991afd024e2ea817c804b009406290ff2836302c061854d01d6024c231908281d743fc0128093018a54ec8d080eb08c61924393853081d732bcb6e8ca90baa18dc13640c38252066c049c025018a43fc9a38ce680874d4c6054025818a009406180eb0406010c1f285590126108422680c5283618e40bd857f20f6416c0c38a012e0e0932049c0c5021a0f94a9d941b2a72307a021c0c5283603ac0498243044a030c101844d008609342ef85d518ae31b42a8823884870314a0d80c301d6024c648817b049a177c12195c918e9090e061844d04060314a0d80eb0126324411c916d18a908e61e293070e2e31f2112cc5b04d6320a049c0c304061084075802500860314a0d93470c7205ec324843f0f3a54748d0872701261d8c11285d107c2185c63b826b18a9089622694d10b2a0edc90393c32dee0dcc448841520f62ae2101c0c5283630dc075d7fd0187010c062802528364d1c061953b0ab21b2c0758c2918ce318cbb888cd20fe4c8c2ab8c6081d70314a0d9347018654ec36580430c7203ac32880c5004a0cc41f2845b119a4de496840eb818a4d1ca9d8e6281870314a0d934718d2080c021833f018a4d1c31c817b0396186c11280eb12aa090c11c865101d610b430d86391196233483d883d20fe084410787e10fc6033406182eb0f0a064c2ca8451240e38942ea8fd884730ea4216861b004a0cfc06293470c72072c2e8825b0c9d089630d833f018a4d1c31c81cb0bd615948d08239051e1944a428225119508e606291a1268e398a112c8cd0472087e41e813e84070314012941b268e18e40bd83f10136043410f822518a6068c22885eb2342080c3658c67030e089ca3f88490cba41fcae4932318c108960628025268e506c1f8809b021a087c02186390c36089404982430ca20ea4216934703960cfc12dc8cb119a41ec41e8211041e0334061819308a2155c71142439cae09ac7154093821a026c1f8843f2a3a50c43b1876b0e461ed420a84e70125089630d80c5004a4d1ca0d83f10136043410f80430c7205ec2f585652342080c0c382250472193c14785df075210b4113848b10921f8417f87cd0f9218a47fa86e71c8108e646588cd20f641fc17f82270c520d9a112c61b0c7238ac228822728fe2124283883d2b9250ac727421f818a05ec6bb8c2901d6186c2f58203030e4f3a0d1cc5304d6318a0c9c229044e015c0a28161105620045388199150d04fe83d822904720e2a021c0c50c92010a086c3f1066209e4b0d835b2d56006c08682dd250d03ae6bb826b1b09010e9a387fc804b064c0218b87258e03ac226819300862e1c0628025043e04fc1f881290c72232c46688d720f641fc44d945f045203f43da87970832105496f87852de22b2c6be40eb8326010c5c380c5004a087c9a9812901d6068c2fd86191c561acc12141a3aee22e1a075c19300862e1c0628025043e4d4c465907b28be38b2021c193257e03140bd8025043e18b409f83f10bd615941d38dff01d6010c3dc971503461e3c8d941938252066c0949169032618e43284193832600940948639018a232c466907b107a41fc12d831328be089419985d52df10cce094835f066508961f882248667031409484330b8a5d0c3c292cf18ba4e6459f425b919a20f40c9812906be096a147c4511c59096e2b280c50bd6233483f883d025205ec2e293232e861e148ee8b59273231f20c9c1290d0e18e43288025018a0fc40948639119641ec0c9831304b60896198845b04f2586c1ad83ab2d56006c0c382dd2c26089212dd45f1afd064e0948025067e03140e5828f1b5e35fc466883d119641ec31c8451044e08a45118c3700ae064c48d413f804a04a4062813f043e0d8c19a825b06664b1c5c34333818a0ccc0c3905b20f62244565425b8252009409f80c5043e0d8c19a863904b624341ba8b872ee218641358d7c86eb03141f885eb1bfe03ac3c296f12802366a19ac0c526a618e41ba8335170e5dc42ea8619078238aa1bac88b1b150d8e46588d71136096c56588cb04b6031409f935302521b0219ac0c526a60fc42f580eb2dd61b4212dd07b018a009409f821f025218e412d844d20b6061c1998b8728be35f430c874886674afc31683f102f617ac2b280eb04060284b8a413f818a00941f881290c7204fc199836327f60c4c19a833108b609e44f383ab0f46061c82d884b0baa5dc445f95e686c731ec3284333827e04a431c8332866b5dc430c861b04d6316a199c5ef0d96194209fc0c5004a0fc4094863902f6232c466907b0666113482d8229030e080407e85eb06c60c4ca2f813f1afd) (q (ReplayFast.packedGroup 6 0x154c9968cd12d1e2fdca8f8479193110f632487f5004a042c00086ef19a210e4315932d21c6328a112c7c11fa5067e2ef8637262e089207cc09b05960b0435f911b00da01a40cf81410dd21cb407c442191c25ae43f54419afe2194216ec2dd186d10160618d6887fb254487843e1988e2cbc663863927290f56b7190168783186c31c8173040a054c0c391c708190e9e31c860f0c9d0df631c861701a224aa19dce1704d637e2124c65311a2204c46688b501961c4419d8501271e3dcc38495b7074d013e065871106760df409c81350492013a1d3c10111410e7631c8a5487171c5c2b5437d92e65002175c61705d50dd62b2839b2eb10d7e0d7909083bb18dc0ee43538896330a175c5d5089a0baa000c00120be41d20eec5d51a6d05863878e8880a30f54a7d400182c2186c000805106a500060288d8d02c2000407e97ef00a215045a441a188a6375a0cfc5f5040905860288c68823706640cf40518236014431c800101fa0516226822920f62244b24411b821632dc085811b00a200941ba8b0a823700040a2863901fa1134114907b1122046c0b09773069d058622685af2ee60da20a2c161021601440a28001023606845c797730bc2224a0d0c025194e3324912836882d306840b4414580a2000408d810b0aa64fec0ee4051800203f401281450c721134114907b11222b2cbb98c248003042c012800100a20d7c30d837d071632ac58b8d831ad618e4147438b82160004028835f0716339a1bec0511b1a0d7c028800106fa0e2e31c939516910df61af805102160004581876127290d7e634805180a20d7cbfe810b004a32dc1bad7fd0c362e441e88cd08407080c32843678c7209321afc35f2ffa01421b1c53b16a10d7e085800116150146000810b06c60d7c07b8051186e10848b08c7c80a3014477c4363986e05140008acb113222e432993fb09450d7e0008af886a7042c9c0939306b90cd619a8c50869f00946ba40018a9a000219ac247184107768808cfd198a33bc2e981dc85bf56dc36a84fb098a169424d87890fa1000619a82df00020d3c6c6863908f239421a7c34f00024fec2ea8e58869f0cd430d82df0c72193c466883d000215041ae4335800231a2199c1ad09f90b7e085800119cd06a673383a91ce900060d480010a825ff431c802505be30b4612820328010b7e31c8acb113222e4a00854718d506a6000810b05be06a46598c0715d25b244eb8cf302a6175467d95c90bbe33aa16fc001021600941998ccd1966301c19a8cf3075250ac681883d0c56224c2408f35193e336404d8279250e4ef48c5832108260b7c8e090bc866b154c67585d327f633ea199c0010353042c2a081a9196e260c08585470bbe33a20d4c10b0bbe151c5ff4161821632da0a2c10b181500062a0800100af186c30b8c7c8003015c31c864f11ae226c466883d089a51fc20281cb2ba65dcc0004057804a042c0d181a880570094628400180ae00948848a0520ba4104015814502c202bc00042eb8c7234da101c44d1d7d06a66668ca71992260c5fd41a38346194a025c04b250a3b92085c10b040606a4a2082aa8353080c08585f10bd615940d484fd004a4e8408f80f5274e07fc100837d012a0fda140c5650bd613cc5494239850235d2101c20320be08e4790846f083a4d4c87f95b1002218dc175975522850bae31b89931cc50b7630d8025163a36746ba828f939e1942140c637131636ba136c16316c9096e012825b1c2211e46ba425b8c364e5432889cf1b3909365ac84791639090e6cf8b5884732914101c2030c6e042cad8810c844b0efc3d5871a841f15a48ee41dd88960d3a0cfc3bf0f560a02085d6cb033e077487f801102c65b2c0cf810b03bb5b1c71b410b833e15040ee90ff041e042c71f8e331afe37242ea87ef10e638f2085d3a31312069c1f4810b02d212544ba420f833e083cb638e2c841f077431b819f0a82083c9d186791312069c085816901ea006c048897503fe0edc2e887052846112c40588cd2e0635a2107c61b1c6635fcbf3977083bb067c52e96c718b9067e10196cb0f4211241018541004a067c1dc81dd2d963694a1e8e7e84070ddc2cd8a1a83bb2974b658c84833f00440c78e1682a3054422f93610c6619dc222816529420b7420d926b157a19ca0a8d68b02a2067c54b867c82a3117c4e8822f02ca2854306815083470f44aa8419b889631120bec5d502f9064e3d58c5c82fb0efc0ee413f8e2e223c48b40eb96164e5460540cd8e22205432540c389c22c72012c0cd027e0cfc012801101d6030c27880b702065dc446688d7107a41fc44d85af02fa3394b8e8fc519ba14fc671417d867e009400880c318160cfc06283ef0866009405b801101d6030c2789771119a43341fe8d06827f0cfc0128011018632da075c33f004a004406180c52a7602dc2cd86ec81870cfc01280b70baa030a066d41b0189030e062941b019a186c30c80c319210336062941b067e009405b86370c9e235c44d88cd107a040c229947f032a232c4528109020e033406180c5039603ac2d78c69290a04fcb90973315160d4a075c453067e03140e58c37290a04fc1078211143a0d4a066c33f004a02dc2ea833f018a4d4c0618025016e166c06686190c36499c11240cd867e03141f78433004a040c229817b28fe061c0668747082a) (ReplayFast.packedGroup 6 0x3f1c1f98996825333440948637016d04de1f795028253339c6838cd1171e0972087cb8f2ee5025e2a6848d00024b54647810f0c7204fc04b81592802232c4408617000248ac96a977d18ba424c9e78c85030e059c1f9809b0e05025e000922b02520b5c5318137086a4d5cbbe92d518fa317430b92fb279e32140c385eb0aca025a0b3c00124565df496a8c5d188a30848ff86d704de151c3778fe682b300042a092d518f904fe000922b25aa0694628413780024d1c96a8c50821f000496a810f181504a696a83851815046e212930880a3091c028410d87ca059a085c5dd1009040e21781ba8087191402140f9886e09a206bc44d034101ce2cd807281870da46da402b85c600aa05fc1cb04a1006619f8018816f0cfc05b409f867e040a027c0d70d4d00260e5800880971e644da40438bd6287a000c02b0002042c9a98043196e013c02586390ca2233483f90e5069d012e0158daf005600049a980430216012c65b863905b9012e2a68547005636540258639005600049a98043009e18ac04f85df0c9e233441e8025186e35d46d68da524da1b542f581531f8e248c0ef86ef0d7e136489293f4813f365431c8439004a174c32788cb119a233c83d883d1022517c6d686d5186e35d46bf926d2c8e4cb43778178809f186c30b8c2c8087010c01587d48087010c01585fc808700ac04f80430c36013a04fc02b013e000421c872d0c521fbc27680430a9e234440988b1119a20f4465907b0ba618dc25785410c364d4c085802b004a32dca2f86d5163a35d40618405021a49b4509815902d2057c05e80bf2b5603e437f90eb0fd6550424484970b0600c436c84c509920b9c14288e31c9103e61f4875925ca1cfc68a8961277a437c4e5409f8a7e36b2027c0250471012e085802b196d010e015800126a630da015c04b013e010c015863904b60d9a015c02b0a8a013a056c6392f35013e01584af008600049a981cb004a012c04f863915f231446478c7d28022334468886d104a204c027409f8a7600aa025c5470057010c31c809f0056012c9ca8b508097010c015809f004a012c31c93950c362cdc2ef880f217d012e021863900564e5404f8b65027e012c01580430c72027c2ef8001015a10e49ca824d00024d4c9ab9229165a04a4075d3fb16b502b631580010872010c31c802b272a027c012932d166e1bbc021802b085a02b40f8404b808600ac30d8639013e1944466883d00024d4c2e2402b80561864021863900024d4c0128651119a41fc8728c508057046c01586190fb60004021863926a6009420c8136805700049a98c750002012c04f804326a600ac0758c8d000218e49a9877e81d74d4c64783f326a6072c2ef8653119e20444688813119641ec36a862b08722be412490b11f221d7c63e8c450e7e1bfc22b92130fd600c43c2827d0fa21f6418f87a3077e47cc62e404b808618e4000935301d6012cbcd8c7081d7027c00093530216009402583e1182a31c463984390c561bbc99690e2809700049a98025009600ac37780ad183a1b5419a8f86813f010c00080f9013e0fcc04d80ea813f010c07c861b013e18e4012817304ca0ea414a82e504c65d6a172c55709fe17ac0b18e64852b03e413283a902e6027c012853f1c0509960b98001013e1fbc73c4173808603e430d809f0c720094025817306d6098e216883d20fe5ccc4a987e282e7010c216861b000218e401281730bbe0e9c32788cd119e20f44089733245e1fbc3b581790db6355a0b9c7ef1c4103e6000935301f231d208dc0010fde046a07cc5df01f200ac0b98619073a010a0b9c00102374d4c648402b80024d4c01540f980021fbc04f40eb8c3618e432888cd107a1034b998153017a07f42848140815b091c36d8f86809746b494591a304c6099491c84ff0096000c33093da813f19243fa809f013600041f9804326a6009432484390c565ea4b23916b088e03e412291a30a8203ac056861b085a0f040b985d102a60e9a056c0ad189a38f4640811b188102b60568c5081d717ac2b2820711c2163a056c42718fa311462e8711059e0cac99d409f891a00040218025087218ac377932d013e10b405680eb1a8607c630d86390bbe0e9c32788cf102205e436a8d5482f33e1c1a18cf881d7091c8718f870db639da056c09f0dde10e47038d2b085a186c31c85df0db6193c7c38fc7119a22e42f5883d06765ccc1f4845505ca45ac8d7829506d207c422980ac813f1bbc9a98c5118424d4c8718c8e80870094085800126a6010c668809f09e2341c87280eb122d04fe3f7800081d700049a9810b09e2210c45c84210ca1010e021855d021633bc00093530216027c0218c0b0bbe155c67b8d071f66034409f409f80021fbc021c00126a6042c02181790ef2341a021c10b1a0a010c000843902f24d4c085843d01d6440421093fb26ae210467b809f198910f6085800102f210f42fa802509fe03aca8f968f19a103ae9a980ea8087042c0218000887b0004085935302f233bc2ef8653119a20f407584218bf21dca0bcc10b1a0a00049a980250c9210f41f9846f0bea19540bc87f52f5210e4315845508ae108407c446f887a026c00083f326a6042c01286490fea5ea421c845508ae15f407c8541234633bc4dd85d119ee5cfc605443d8c921fd421e800126a6042c01284390c56))) (q (ReplayFast.packedGroup 6 0xac04f82951816186c31b8651119a20f450980bd0002024c67388cf10221cc486187850baa379c65183f32481027e0679101001201e40158cf7198a2e3404f940111a2235c409889b0202341cb02912d18164d4c6734101800216dca8e9609194502de9a98cba813f00246688cf7171a185ca008093119a339c41e93530eaa302a049cb8f138d01e6585802b8056027c05b8079012642c432f884920f620f483f88cb23e203140128e871cee05eca9494590bea124c8828e9d09aa323a049cb6300f300ac04f80b70302031404f8453016e02fc012833f0c7201e45b2810128b2024c57c410196b22d5c218842515f24d4c5a44079818a0094a9d9529167e2d640cc8fda8057041c01581090c7201e46858de91ad24e543a58c4480f3041c03c80ff9be6058c1b44079820e04240158df114920da431c81f30bf6186c6228295177a175c0c6865311962344467907b117a22c441b881107ae4f042d485a704b605c40f2810101fe1ea424e807902ae157a0f9c109020e00ac6f886390ca2232c83d945f1b9209242ea88d71136233c408883711a222c4466883d06d207cc5de83d704b614ec6ed41f38baa10e41b4800104521cc48618c450a761e145098ddb1bce02f436a8d210fa21e8c18482db04fe00c20afd67d170d041e01590b120f6232c08484e10c364b1c685800104ca034ebc28b7680572cb40848639166e2d8c0158b6501a6342cbcd8b1c81a718644a1848315ca00046d48af906de174c1b1402b80562d6c68584ed00022b9431c967d28762be2015c02b15ca175c9c89668805700040158da92eed00ae000802b1286114c27b851b15f210a429d91412ee22294a3f83a7119a041c0af834b107a207c0698210821304240f98369001218e46f18bbd2802233446b883d11361d541148c4484930da431c80d7138e375a114c369021e4d4c6eb41f3923a42c44268825020a197c0048e8917c61384000861b026a110c0f98c7c8257058c59b4109965a0e04000822902124d4cbbb410988a608a40678b5b04d61754bb888a528fe232c46688d1119e2d6459b894316c62cfc07e8109020e0b4c41e88b1102620441f4935315f210a41d38211197a02f416f816916a217d4124812a84532d245ac8617165a033c5ad977111ae27ec59b402faa9600ba086c22915b9010621d83e500820434198922106b616620c0c181216107ce05e81f285cb18641a3865085c3444400042dd801a000214ad06f00010a362eb860b156509f641e8a13017a26ca067c0cf011a0002137c44d06a509a60b18d0a84cb4fec5c3426393f22ad4085878502a6165a130d0c11f49097604683131dc22c245958af708a652a41eb81532d85096e03e8d410daa131c38d4217842e2b72128c163062509360b180938c32024a124cc7f11d508e699480cc84532bfc59a86190905085e0b18ae282e3175c146416585c22b72006c21702ca28fc0b8800d11cd085e7378555082a110410b8683043505c6323817102ca28fc14d8260843f18dc5f442198c56325a106c193190907f631b85d30c9907ce31694c283e3418c50941dd80c20702078d13101e1076620f95e2837746b49458218834b37e451c8cd083371eac716415982b20044770819b04ce068644c88b9282d039e0738731088643120cfd363019905e62a080cc82b300ccb638584819b00cc0d08033018a00245e580cd0066002409fc16317e9033601980cf00122fa409f8009006603340ec861702b62f42066c17902b204fc31c800900662f8c5f986170baa03348228033033e068606781f2833f00cc09f80090342185c0ad819f17a1068601981d8833f05e40ac813f0c7200240198617177a5dc422988cb119a2344467907b107a22c44098811044e08a45f982d30baa0684066cbab033e03344ee8b9e83431754019817900122fcc00c8bcb12fe04fc08381970c2e4b545bb926d142632f416f8780833f00245f185d516ee0df45d541798fde05620b9c44d02810566019800917ae00cc004813f019e2fa40628bcb083e0bac5f14141883e077209fc033001204fc5c64117883e045a09fc033019e0024b63856e8257186c1d386c328fd045e22581dc812f10a430d81dc8067151c0194073843e224a019c0970c360004324854d006601cc16b811721325df49a384570fea33bc7178e070c7209ac32896711ce22334b0c85eb107a1ab2039c0330a9a025c30d800100e65df46ed8e2f089e0e14677826b1ce2190c2b285eb0256285c9e78319030e16d42e440738066025c30d8e471bb6108c225846b113222e4bb88e712d965ff467740338a9a025c000864900660b5c08b9099086a5df4868934708ae24b43fa86ef14c6000416b833d0bbe01cc32988cb20f604fc36a8fc71f7207ec89090a0827f177c71e8d5528be1b6c74985eb1f8d01ce6828cdb02e63342019c54d0c921fd404b854d21320004bbe8387027e177c30d81590daa194c46588cd20f620f4019863908a6285c11380fd030e01cc0a080bd041a054c0fe83f30d9101ce04d86c88067336c0b98cd1006601cc50d41738bbe194c4678811119a20f436a861b077e067c93687d90dea33f20b3c62b0b2616342c741598bbe025c30d8d051c7a114c135947f1d26061c31585eb192d04fe2ef861b1be20da46628dc90daa10a49e783a70f36061c0a985eb0402) (q (ReplayFast.packedGroup 6 0x50400c40eb81ae118c00c80010022192404f8173090a056c6fc40d78002110400880d701d603e6090874f01b903ae00c93530199037622d80dd21c1035e2468019000200449a982c700aa03360ad8e2c813f000409086330c9211dc8368127102e1ff202ac1210c660b5c220845b08ee44c4b38906d0ce20a0c0938944809b013402a8033018a2f2c11c803300222fd409f8bd717d221540c78b8c809b067c0268165088a0044000801905ae2abc0088b37161644641358b3e80ab0b84572404d82f201349a98ae4809b027c5c38ae51692015414a841f16b20bac585402b8e522f6416b96592bed006600080331a15004600c802b019a00445de80d7009a0022008c02b00320334622861b0c8e004400080331a162cb431b8651119a20f43aa8a131bc602f44d98df32252209c17284971476375a066c01105ba2ef400489651bae0f3cae185d7009b4fec6f4402fa88203e2015c02f025a0064008804d0fb600ac00493fb04a1013601580090032004402680cd01d61fbc6488ee127f63a52075c019005600bc02680cd001200449fd80eb129a3212075c0091dc2175c64783d72f0a234446788b1106e204412d8820819b2594004404d805e04b401580090032004402680cd0cdd0136017812d00560024337802f0056006400885d701d6013473140eb8056175c01580090032004419f864709da146c0fc853b0ca6234446788d7104a20dc44d82b11c8e01f449280bd0706054c406857503d25edc80d40cd9dc2175c0268c68812714fc004402f805600640178093070a002400c801115f23b840754093805e00ac0048965003100be01580090032004408080cd012600bc1588893107a4ebc9fd8c84805f00bc004409380223b8404940cdaeee0332080c02b001200647ea802b00122d240758019002200ac0d082b0819b2be45468b4881270564634402b820200ac049801900221f6c09f80cc82030064008802b01ff000401982688057024c0158786819b4fec5f4402b8056024c0668b77003203fc5d58ad7272a4fec10f40ff80320e1c0158093019a2fd45bb861b003200446859771119a191c13e40cd800200643c38a7d019a56c46ab80191422425471f40cd803200043238b311475024e00c80110056024c04bc057019a033c5bb8be315ca087c1474093819a00046858057019e006404995b1003203340008d0b019e00443da97711f4a23340c9883d0852500c3b44093ab62093a015c019002200ac21582e10126025c1c386192f4e226445c93fb0a762e1c0fe8bdc812f25945eb40938056006400880cd019e058c5c3402b80320b8404b8bf526c60044276809302be107c29d802b2f4d025e00c82e1002203340678b870c6e2f8c30b8a430127191c04984592b720624117811f17ea19f473780008127398c5eb805593be0002017d3fb1cb100660bc8018805722645ee88b923e1006602a802f005600646058079971a2534668402b805600bc02a8c0b00aa000468586190fb617540b197710252334409b88cc805700046858637005e01540158c0b1a0e186c3f78ce70baa2e3c69c402f80aa00bc00c8b8d19a2002403c8d0702c6099203cc055005e2e34004801900561fbc673906f171e06c4302402f80aa00046858637052a4d4c67b8ce70c2e2e3c328914511ae226c00080550056341c3f78ce72a26043c651802f19a1015602a802b0126025c03c80d7062614fc06740d786d231147708bbc80f303fc049809700aa00ac858907b1196212441e80790c52035c68583130b8a159430c8b2901a6174417f40ff8126025c02a977700322d9403c8ae515f22cdc215815d074e14ec2d8409780aa000468580ff012e000468580550056035e858907b119647c432f8a071d12154473c40978002342c02a809706d2058c59540978126015422980011a16072c5b2824d15f1024e02a809301fe035a049c0d7012600040128055012e42c483d88cb000200940808bcb13d63882080d0b120f6232c8f8884b117e20dc4268879020a00042298639027e175c241818d0bf618642d38dfb1b5e09ac16782e8812f0154136810c8127024c9a9802b012e197c11840978032015408682170012058c12e409380aa41bc04b809300f1025e32f8e8914f23942049c44116ca2d24095832d04d61e149678b3e80ab00ac04980550fde3114bfe8dd680ab024c0158101012e1fbc2f880cf0aa2000431c8b4d00aa42c4594907b0c36232c069405580025ddc5a4805515c9025e0158093020200943f780968203024c0158d0b0fde5d3404bc4530c72025c858907b1196040490f97fd083e3142080c25f18d1025e57c8b49012e2cda06bc09f170d024e015809301ae14fc03c40d780020a549a98d0b01ae0da46f18dd70c2e0502049c09321ce02f44e4409fa7f6033a049c02b0126006403c8ae50fde41bc5a481b129a603aa049c001052a4d4c685974d16b22d2459b8617022d01e60048be3177a197c572402b805634140498d0b0002027c03c802b19fa32dc3a58c0b0c361d040e940938c6e027c03c802b0126334401280c502f654a4a2c8d0709e2302c4e286510dfe2334468883d20fe22c4a05908f017a1e14bc094a52896328c67784890ba61b62049c02b013e01e40498b8d0bae194c4678811106e234445883d704b614ec67740938056024c0b18d068127) (ReplayFast.packedGroup 6 0x61c9ff8d0680f301e4049c0930c360064a1188cd107a284c05e8429000200bc0088649013e02fc8748b65072a3d5204fc0930032508c46b889b02c6398c79a8e3e812700640178c5d02fa324202bc05500ae027c04940bf8022342c21a8a6d2845027e04f80ad817e342cb1b8ae52c062eaa04fc0110852186c5fa8ee102ba0c4c1d396851a0d024e02b805500f300bc648802f26ba245c45c80d280af024c02a8057015a02fc6858313013e4e9cbfe8078817f3b8409f40ad80aa00640b181a31cc5015e0178d17192231a430c80ad274e058c098405580aa02fc02b80ed005e342c770942322f2025c5e888cf21860efc12040578c3600440008019011a508c466883d142602f402b90e90f6a1cc406b87550ed23e9206bc2871f49015e008861b00ad02fe02a80d7017e0394076d7cb0c362b940e98baa81cb00bc0088d0b019e3b8404b40bf8c36039404f80ed0be24e9c07c97fd017d03e657281d7161503b631b8ee115ca4e5c5d540e5805e00446858ee1012e2f5cbfe922b0e422e3206bc01100aa0004c0480110002186c00c9423119a20f402bca13017a344491540558c5600bc3248af900ae2ddc00480e50fde035c6478c5d07ae194c19588cd119e21ec40880eb186e109c0768c8500aa42ba076c653119e204441b88d11162232c45e8009005e18dc12d8263092631d2075c0091a160e9486140e5805e015c5bb894718d1035e017805716ee002457c801108721fbc647865311a2033c61b897b2c563082067c439019d015e01780110002006416b80571196234446b80e520f6204c44d8c5d1e6a517c6348c0b0fde29f406b8c8e80af006431b802f0c9e47c4410805681cb068c0088001005e602463440d78712582461040cf85ae591cb2f40bf971a32dc1e78b90815b46ac605409f805e31a45a48d8d272e004487f938081270044c048000809b155c70f402f813e0134004853f012600bc02680bf0012334470f80ad20de35d2049c6490e4a00bc02680bf001200446688e011c3e388427781f90bc65e140de88cb1a5641ec04981a4818313b48c14093919641ec31c80d7002100be02680090a7e00bc23186490ff601340049363009a00249fd8b87005e03b40264055ab9257c4618402f809a024c017804d0012072c02a823902c6039202ac04d005e00240e58e6100aa38b41de80c101ca186402680090c6e175c1ab8191302e233c1d78d8c818318640268011018239640c7892119cd0156026802f0012072c02a80cf01cb4fec41440cf9cc2030630c804d001218dc2eb981720de363202ac04d005e037c5338ce6805f00bc049804c805f00bc915848d025a01340048265009a175c00484370c6248147cd94890ab500be02680090a7e013400480cf00aa01345a48b3f077a03045ad802f13722c2a060c04d001218c42eb81910ca6233c41b871880ab01540728b4916b603040178b0a81cb013400480cf847203948738e628183015402680bf16922d945b18d0b163a07e431c804d0022178cbc288cb119a233c83d886d10f6204406b8b11019e0bba02ac0c100aa08e406f8ce680ab013400480111692015458540c1809a175c32988cf106e232c83d80bf001200440c693c101fa030411c80e5148e398c1c181f902a60a340f183b707a61d32060cb6516c6013400881cb0b3600240c685d70ca6233c40888370c920f5c0f2815313a6183429d8b510bee1b544f091dc80ab10dc3a1404d80aa01345c6809fa1fe0042026c055009a027c06080c5179604b409f848e8183027c02a804d025a00442778bab01822f5c5658899117213b40af805523e21f2a060c055009a04b404f80c117a209ac13240c1809a04b404f80c104c9035e3f7845707ce09e416082c30742141426f90de81830154008809f09de1fbc5f980c503f22f2c2cd85d5258e234446780c1102620445cf92e5019f28f46f340c191a2204c465907b0022115c31c83e704f20b0c1d086cd23f624fa04fc63900aa03145e5804d025a00440678be3170e185c32888cb20f6517c5e8809f17ea096454880f917e5027e02a804d025a033c5c38be30c2e18e432888cb20f6517c5e888d7113623444098825119a21b40628011088a027c5d581f915962f5c06087ef17e503060628bcb084e032c00887111c2a04d409c875f12821d6c16680fd00ea1b345cf873f24f20b2a04fc6170c722f2c04f820317ad027e22d844505ae44c423b80c1102e247c33882e701d21a7202ac05500220004557809f20de33da04fc055003218dc0088001155e0b5c30b8651119a235c83f889b26a6339c04f8d07033a1bfc07f8cd121463fa466d941d1945027e02a801100022abc00c86170c6e19449a98ce711ae226c2208633013e0c2c5ec8d110d420364a8980dd1946336c73e8f3519a1027e02a801100022abc00c86170c6e19449a98ce711ae226c3428cd1083e027c1b84055852a013406b8617000200640088f21058e01541358e3280ab015400040d78022000400c80d701d6040407c815b1c7e38cc212916081f3110407c410181d6035c00c817304d6004400084411a220364185863317b21a8406e80bd003237e496085d500ea3dca06ec2d708b644c411f80dc81d7035c00c863701d604040ad8e3f1c6606d471e410181d6035c2268011000204048518e1f1c2228247104101889a))))) (q (q (q (ReplayFast.packedGroup 6 0x69e05b8056823b116c13c81a72cde588c1c98339023a4cbc544823e84cb0f7402a42638a9a098600087f484bf1044acf425d856613a2040ca2b11250006000808081530004054425b800252ea12cc0010775095e00096c484a300046d3424f800258d2126c0012ae909260009498848300045d34239800232fa118c0011bd508a60008e96843f0004741421780022d4a108c00118b1080e0008df683fb000471841f38002389a0f1c0011d1d075e0008cca83a7000467041bd80022f520dac0011c9506960008e42834700046b741a18002382a0cfc001178d06760008dfc832700045e7418f80022fba0c0c00117d505f60008bec82f300046bd4175800236620b9c0011b0d05c60008b9c82d3000469441658002344a0b1c0011939056e0008d2e82b3000469d4157800235420a8c00118c905060008c6e827f000463c41378002312a09ac00115e904c60008d528257000460d41298002351a093c0011bbd04860008dd0823f0004643411780023a62087c0011d0904360008e9a821300046c84107885a269a06ad37302ea05a42f980d5140604540ff40cf84c2033a080ccf10a5a596207fcb49166e25bc58540b1816204ecb1d40fb8eae1fda07cc6430ce903b6000871481d7000468040e58002152c04087f881a700046454073889a18842119157181e01cc44840938126034a070cff90f8e409204cc0e101321f3c81987c720ad03863c288c70f9e41443e6903481af4d046ca40cf9f96033c7e740d3a0be1fe2067c7c31f4903360008e72818b00046c396a51bf902b600080e0813f0004b444009a56e4d4c00440978c825592004c0090127152404b40098002386c9a98008811b1fd40469360804b000471d4009aa0a0022008c717019628cc991400d800236aa004c0010012003455781511d3500360008009004a003472e8d010ffa36ac1e896c50c764beca168e3b1122225c83d886728de03f43a7937d1aa601442a28e72801b0004004844105ae3a6c68087fd1c261ca41858d1125f657dc12b80d901ba38ea004d3530012003400893671b622c7c82f8db722223564a33853d1b6500469a98093001a02b40084093801200349b3905f1c41004600693670012004404f80c5222214f4049409f801a4d9c0048b3680230034004809f018a444400693670012004482f8cce802306c400840c5a6ce380204fc00d26ce002482f8b34812710940088cc926b6329a006c009001a4adc061400da56e0004049809f00122ccc0068d6f26b62914705409f8012024c04f8459219a00040c48e18813f002404f83250ff1027e000905f1c31024e9a980090126000404f80bf8002386a04fc09f016f000407d409f864a2d72049d2b7000237f400084251666004466540098012024c04f80ad8f2a1f6c9b7409f800200242cd95b10e29024e04985490012024c3ca8097a0be1fda049c00120be3a6a046d0e7088a18cc5e240258002417c5ae4009812602340128b8f00123ef430e853d19ed024e31d808d004a00242158093243e1ddc30e853d1bc5024e0468009004a2e3c8888549205e2d8c3878b1c811b000468080010c760024012842b00ae487c6f6405780022d7a012c0570a92009202bd35300ab000472e402580aa02dc9a98055004a00246e991111aba1c3c3ef9331121a245468c88811026424c6dd83eb02ea17cc32a95b71b9501569a980550012338c8888cab059e1e349ba88d280ab4d4c02a8105004a00243ed911126e614f433194e300ae3d046c487171c99015e3ed866329c63d04387870d1b05015602a9353164501569a9800908562d148889373162e02f416788750fbd009600487db26a61ffa004c025001200ce0008dec805f112c5a5947080130024012c5490049002600080090896107c82f8b5d006633fa012d05f1be600bc004841f20be009402a8d03215a224c4369111196a0b3c70a853d19e901560178009083e417c1378033a8e241ec448961c805f002420f905f004a4dcc20f90ad112621b405e911116364c9c29e8b54804b00045ae8cff002318ec90f4009a6a6002429e801080130004004905f0a92396a00cd2772ec90046000905f1cb50026888905f19ca2d1c6ea86631c9e362c9b981050716538c7a04001802243fc00080c500320044012843b001200bc86b88cd00ae508a017c0090002031400c8011268e00bc605831718d100260008025006654a40048001018a00449a380551a0d00ce004861b0002031400c8637006600449a3808d19ee2c2c1548ce6811b002430d8001004a031400893470032428cbfe80cc80ab5ff473140098002031400c8025005e00446488c0b001209ac62e400988ee0102000c1790012000402a802f09d50026049809700121fbc00080551796027c7104001811a002400087ef012601547108057017d023604980090022000402a8e012ffa444c6684009811a025c0048055005e2cdc6288e1f1796514c6ba809f9a16175c05f4097805e01540088c511c025ff487f8cd08013023491580930c3601540088b371c422f2c04b80090ca6074c4678d751022033c0758df8811b015491580190002023421a92290e01025e2f18bca812700bc6288055812601545a6853b005e002404b409380ae015203cc799047d015e2ea801880ab05e402a8057012601e4056861b00222fd471f829f2f06) (q (ReplayFast.packedGroup 6 0x4bc89b838283b303dc33182111e09068e29e80a882f32d8424c4175889238ba027c7b51f4a39c43d58e2e809b4d4c131977d004b013406980eb004a013c02b80b7017e4bec0f181f104c9013e02b81050066015c0ba802701fa02dc05f80570eae1ff43fa843908524bec0f1862b009e45f43a8875300621fac86186ff021e032430f9403152609bc420404f8eae015c00680c7009e09920bac0b702ea1f6c3fa891710864f5429f810e82eb42fc05f4173830e4b0a0b4c433052d046631390b30436566c02f919880931b5c02440518f3a5bda024c75705261b22013c119031e043408b87ef05ba045c0868027055e02dc02891110092027e04f819d084604da04fc41f08520542024c027022e0b7408682af016e01448888049013d056e02185f0813f09640b4815b025204ac0ac81d928050126013811705ba043415780b704b204b402891110e5205cc1838d11013e012414583f71fee3fc427d82de82e70964394844325fe05cc185830505120b64b1d83f72f1d05ce39482f90711027e1fb8f0e80a302dc09681310fde024c12c809f00a203dc06881732f8648e4942976f1e1905ce0b9817902ea54bc61b4051834201440d1409f813e0544214819c84c300cc130800c804f009c157d3fb01d9009e08682dd025a045c17f905f004e1d3c7ae82e91a225944157402785ba0434096905f05d20bfc16e810d01da045c221872905720b740968117021a110c17182eb05fe0fcc230905f01da190c97f9651062e3abc2a283091f3a009c8928f9709820332013cf9d1d5e0a4c7be82c5004e43f47cc431787e207ec0f7809524a90abe39484430e9e0c2c16b82af0eca0c82184c0ed0dbe0a0215cc309060e0b6412a82b914ae2e64b5a42ff821a0b7408b87ef05e9034609680d085eb04b4177c23f1f290bb609680f701a23bea175c2dd025a043417580430be2002417680d305d6093c096823f24ba043a176c10d00aa0bae21c90ce85bb04440864119821a044416e811900aa02dc17580b7079e072c85b42eb83ae013602680ec85d303dc77c80d1a06e03440ba42e580ae0414019411985ba0464012823f01da015402b80b7017e107c0c5845108d2015c4488895016e220441b80bf14e635043d18a5301990b760c08116859f187498d4261883e098213fc3d71c3d09b6757827f1e9109860638340842f10e4aa641a584f2116cb23841308724bcc3fa4165816e1d540ce4157906245e2081c66512ed032e2a5928d017e09842ab810f059e59d41308457181a00340b28157059e244c43e842b0f1a04c406980cb048e102c0814165986609820abc3e708ae11d42098a4a82831894000413f82aa46e209ac10d0fe63a72065c13106aa0032062c15702ca04ac1d4812880a304d40498051033a04fc09b4051834a21bc432812d012604d4062813f09ee0b8c07b80cb012604ac12382e300a205020d2c12d012604d4062813f0256091c21384f705c603dc06582ed0812004c44b8825155a05060a085f509fe3c2a09fc61f1721031627b82e3025a024c07b80cb02b2031427f9239250a17d423d81a4818b04b417184f7012603dc06280cb1e1504d6096823e81a304fc10b80d1026904fe06580c7027d090e171826d0485009e35484bb0dba009c893429b842628ba124c6b123c908f62f39758846739a43888d92842725a40239084842340dc57942038c4649120a6c5e7158a053496b417f87860f3c101412580aa112c01940858c8a05fc0b6829b0c5a084c707404d809a15943168211088a2a4c27a8125049205fc042823d046613f49bf858705e909260269361042104960268211088a0492108c04d11821fe2026d3a701a6010c9fd80a9049208440268ab7107e21f43c688608423010c9fd80a9009a0924b1b8210809b0134132d3fb021d047e449883d05c1013ea158841102622dc30f84f7025a1c4446e867b0a050136124804f01fa01340f880d2809f013c32295b90ff9013e027811f017d092602780be845301ec098411f823e01540c0c7ef0219047e02184f70152013487f93a70492034c1e7925c809b015c16e804d02331534114404d80ae0b74132804d1faa1534743404d84ca046402b838500aa013c021804d05ba047c05485570301047e16e8fb1023e155c09f411980ae0e1402a8119283e093a026c2dd009a0682132c057070a015408c804f008613dc054854d283e0b7470f89910d9e14dc08f41118002015a027c1a7009e069c16e8043022202a429f81808223069c1c2826527f6069c08c941f070a0154127811105ba0004172811f0452094485c42e58a9a069a170c0d32a4a043a16fc1b5024e531c0fe424baf825e9a0ecd0bb03b106e609580c9025106ce1c280e4809f013c08c941323c6105c0d981b9047a546412542dd870a00043ab87fa85b70f8c53042cf80020432165cfed1fde16947b442c3879a46a45e042b392ba40a20e8c625095107366a687ab1a69050e0a181d1039a076c7af41d19d6e074475442b18d3e266a154c3d72d850a9e21194d284530004114429f856e19a20cdc19b1cb10a562a580cc851f062c64a428d848e02fa13fd5f92c0d09f675d8f05025e3cb2137c8b72b1d09b66cf80c718f90586153826d0e220582136ca4f1d0d09ae95287dc84d32b24954964083e3032430f81f0847f01540d383d1017d) (ReplayFast.packedGroup 6 0x420ccc50b1d81064e7ba902b03aa3b6a0c1c2431b3905d60e781e282e7081c0e380a8829f052c0a7816983fe06c20a0c79328f101460c18050826b0af4377411da2ce0ac424c410b8002069a084c1410c4a069a07dc2bf132d03c6032851d040612b2073c75701be1fbcb1b813481bf02dc05f40d7850e2d6a06ad2c502ba4a7a066c1930772067a04bc3eb0239020e14280f080ef1f6c3ab8077004d013e3ed804e80e70d84008404f8eae268c01340498b5a17fc2d54041858e50cc3168b8702be15941cd91a50c8613d480185cf1f5a0c02008c0411c8e0334024909b0b720042024c0cd0fe2020c04b807318ea012455b8e788093381c02480cd0c46025c0398c75009e45540a9801102d2179c2b2853d2e19013e11180cc8093025c066807318ea01240a991550445012602780cd210a1e7c2a580cd0bce188c2b285910c7a0124702853d015212648db8142812f03343f88845123203340398c750fe639e473b89ff01a9020e0248bdc81035944b32404980e6012404087f100020092040c1bb010203543fa408180e631d473c83a9010639dcb02808081070134084404981ce03343f987f11cd60124bbe8d9480930b8c041804900e631d41d481d92c4a032c6ec408380e606a463a4073819a14f406685491cee01cc06640818a962d42039c08300e602047358e790c3a025c3ee96410f0a00445078e06812f4a0c05e8915116e2b24272967d002102162b291de810701cc07d4081810201ce3f88072810339e43868e6a80e70104723404984661c343878d8e80830a540208ddb0896033402480731cf2282406a40738082376c2258b51002201240738e6b01ae54f4677807318ea02149b0404981be0332020c04101ce012473b80d7033101262a480cc808303340088cef0082160463a4041809239e4066801119de117c9cf8bdd00824ac45a895bf28ad012606680490fda39da024c041019a33bc9588b51158631d4063801108be4e7c5ee80cd002218f44c180831cd6381c3ce951d12d2143476040419b2a012487f80cd19de0104040810b18ea381c22690d31cf1020606680110c7a189c2b2861309da035c06f4041819a004487f8cef05ae0124231843b008231d4049911917ba38bc1e180811cf2109437b85f906fe2682040c0cd20de1fb40e24041a1fe33bc06680110092025c92380411c5e020473c810b8fda39dc29e80d68103004406680810e75025e0248bdd012e039e29e80cc809343fc0668b511b2a33bc97682d7089a31d40858e790fda039c73b8e6b02e6381c8518e2f078a1bac05e90b50092350a0b9c0cd25da11340858e7901ce39ac2218c7500220f4484086eb112602f441e90c512961f944db410b819a4bb463a844d21a6381c21d852f078a428c71740979cd6549441e889328a2143c6a181011c5d00c684284a7006101ce00885e70199004604b8bdd1ce2004463a81731c8e0f741538cef021639e403996371a86381c0ba81f116a105d63108b911b2a094c21d820b02a60b6c7178175134242e49fc87850dfe02f4a26420b8c42108c550824b0dfe51146ed410b819a39c404b8bdd002231d40b98e47054e33bc320810b1c0e0a545a896730106187c05e80c71cd626cc6ca410b8216108c1ee829516a211b4449951d107a252c1058e6b018e43ea085c2a719de108c1ee815d1c0e10fca8e86ff052a2d442368891112622f441e886d2a4a39ac3988d95018e4e0c17985f90bf60b3408594651c5d05ce0088c751ce2025c5ee85dd019a0844703815d07ae05cc677818d2586088e3f88e7882e7025c5ee82111c0e0f5c0088c7502ba39c42ee80cd0fe25e540b98e7884234a340274097812e03340088c75009e1fc473c821116a25df46ca83a90a8239aa108c0cd0fe239e40dd8e772c0a03520ddc7f30199037e2a48e76812f03945a880cd002231d402792c919de391c226953d01a9004602780111c8e604c0668627240a054c4608cef086e0ddc7388bdd012e27745a88e7117ba33bc0c681531a8602ac1ef807b2d863aa4229918f00de01b475a85291d59025eb2380cb1a86376c1ef96c0802339c404b8e79019a06ec06683dd1e7e33bc4c384411b2a037c5a8801101ab14f473540979ce20334222898719de035404b8bdc838b39dc06bc0d71cd5035606680d51ce106ee06a8bdc812f56b438540739ce239e406683db0526118c0398cef009e4b2404b89870c4e2a742208e0703760ffc86d8d94812f013c73c8c750c420f6c738807319de03349648bdd2c6e381c04b844b1bb64ac48518b511722365204bc3db1cf239c40398cef019a4b245ee85dd084a11a444a8837012e07140ccc29516a1025e066845d012d01ce21280cd089a41f431d8bdd181e066471780d518ea434c03940d581aa00220f8d6c7009d078e57690371891073e2b18b148363050c054412f878e37d206bc75708c61fdc231844d2a7a31d404980a907ba035c07e896a81af1134a9e8c7508c6024c05483dd08da225c412812f01ae073a097c0a91a8601eca4540d788da225441b88971026224c45a886d112241ec226953d18ea11140d8812f0dfe035c706944519e21e1412282531c5e2e5c70341cf87ba11b444b8825089a54f463a969f1bb506c60c58e2f030e116c678827905ee365406b81b1039e3852097c227044618042fc8503017a))) (q (ReplayFast.packedGroup 6 0x1ff432d86971efa0ad415f86950d221a4c372867f052600a6011901b1fca405c7658fff0052088c8048f3d032a149480c420f8a96098a105c65b0279078ea8e879d252d06a6aa9836480e701cc8b381a8837b17b41af41a9835206f411382331dd906f677481f1208d06a6778904d0456412a0cec1711dd23bb41058ee282e305c4821822b207d05c60088223208d00d601a8e9282bb3adc1138eb482973ae40da8eb682773c0477e824b1e05048629f87fa81bb090c0f187d881b7076412187d68183057406f405380a600cc06d87ef00aa03ac08587db0eae009c0499361275a116c31980bf03ee25bc3a783910be226fc0a580c0819b03340ce81bc81b71ff4025c03300a6042c05f804b001a4d4c08581f9088a5a3c06d964702e1036e08581f91c1a012c006968f02620f5c1f3813b1fad012e706935308ae042c8739361300e02341fd80db0095014e706844502161f6c88880530eae1fbc01390e720de036405480dd018608e4090896f0081037618586a101b9014e3fe80331c1a1114aa082d70216115c0d480530efa3d9c338943f003d04eeb16845704f2168c43f82c10d260a7cc03813a83f75eb417841f7815214f40c741f39d96088c7ff41ef85d2015a0cec0cd03e60ef40ce41dfac161e341eb842b21ca0d4430a95dc83af07dcaf5412f836204bc69683bd1a4904be8d4812e836b092c75941a19d6a082c7594199813a00dca7e4197a2422b12004c009170d05662f58902805b04b407b80d12d6a3a7c2b085270ee200b202ec1e31d71014e22187e52bed00d63d58e3c805b3bfc1198f0280473df411a8023132e0a4c15f82b502b201741158011202600d47f18ffd0d261ad493187671e26403c3b8925f0cd6065c80689390d1200b4379805310a21e9c401405d9d863b2476a849f0f7e3b1c769869524c61d9c3b8925f1d423b44335805d1d9e065e28885c080bb1adc02e82350d1200b4379885110b60a843d3827482b3090c7be898102b23b0c7648ecf00ba1adc1058ec724c63a84250802c82b31aec11580111ffa1dc40ef4035a0221efc8094023932e1af47be8293057e0ad40118ec302b23b1c01a868f0a4e3a943b886e90d221a4c7678ed3032a14947684195846a1ac402c86f310ba218c3c4923282b3133493185270ece1db47508ea51da23b3c016908900b1008e15a8011004605647f040238526004435e82491efa056429387711e761ba434881951e22149401141958d7a1dc492f90050f7e401c12482430a461af43b886e90cca497cbc3819501520fcc1f587b70b7625a455541958332150415541598ee21332011c02310362064429885b005a016481141559266055481385a5206105562cf82b282a33ac47d581d51eb104fe03f81e3055904de03f807d02e104a646080ea81cb1c44071c1d90ebd02be271813c813b004c2a180178026005c0fa83ef013a1fc431e83e9015e267429c919d210902be2b2809d8026152c00b81370dde004c0f7979507d207ec3f883130ae2090c80a824301ca07640f180e31a6102460ec8b62802f04dc00981ef0252005c8e88091013a541a00bc1292b26005c0728f9c802f04a40a88017015e00f400981ef03f607d429e8499023e19942a582ab13861eec88e96d4815f00f400980650a96029a00bc12903f602bc09e93fd002d02be09b81290ddd005e0a88129002607bc0fd854b027a0ecc7d285f10256149c00b85a104963d6a00bc065014e00841d98fa512063d7c7948f8f027e3c040ca8197015e08dc4048016827b04f47e08fc704163ee20a8c1fb002607bc32c8c96827b04f4113824b1f6904f67df82111f6d04de2a4801282573f1c2d08f608237187408d41298a86004a08fc62323e90456810901d044e404a072c1e303b2327a04ec1f503de004c320822f081e105401d809d06e61e749b7409d80264b241fb4091827a4742009c0912b620edc04883e507d2039404e8093013e015c009819d03ae04dc2268465112620f4a92853b0341004e04883e900aa039404e80570262045412b8013112620f4a92853b021d045604883e90126034a072c09107d20f941db80e500ae024c04f8115274e047c0ac812b02c611342c5952527f604a208fc09107d2039402b809300ea05540a8811f2a25054602b8151036a0324830816482ab4fec08a413f92065bf414c411581220fa407285f103f6090c7cd40e581220fa4072409184b2015c13783ef009a027409881fb03ea04fc2ca809104ee1bbc2ab84d8812307d40fd8595010e024404e8289073255ec22b866109ce12641078114827f04c4137804d07de48e412c805700020554abd809d027e454213bd23922a109be12c8c2b00ad096612c812d26a60092132c12d0049096605b83f6802312fc008425389820042125c4bd002101fe03f80108493179400842458bb60042121c5d9002108ce25d8010845712e40084227896e0042111c4b5002108462598010841712c400841f1898600420f1c6db0021076636a80108057428c01541839b3e060a0b2d52502c9073e16b82d0838b1adc0e2414d8c7a05320a0c62b0281071e26f80fa827704ec3c1405980b20922084c1092dd9071602e88ad04ed06ee1ec83cf0786348a0d8c3cd05862e52089c6950225003e007822a82ff199c39c40cd82fe03320d4c2d7086a115c20d407d80fa) (q (ReplayFast.packedGroup 6 0x256c04d82ab00d623cc2b084db27a605047a986bb0f75026e479851b09ad023609680330c6610dc8738517293d00ce09687f10fde2304019804b11b203aa041c12d011a203429d8635013602ca019d3530fe2230407580831e4604143f88149006502fe7a8827b0035020e3f8810b025a07dc06f874b017e1fc408587ef01063e54238808c817f0f5c05f40df8fe2020c07640b5a222063a059c643001207da041c10b0c6643bc1c684452c8e03ba006c53f088a460487386332942533c05a87db0eae009c049800d2cfa0702006c0df21ce18cc222853f12be528400680b3061e1d3c22d805301060c9a006d0e70c66111411f805712be5284a6784f502be003405490e7017a039437f8f5701ce063411c40e782d623640e940e5a6c2111470691770b0e439c2a2898f009d037e87393610c6611143fe8bd922ee1e642c387930af60bf402086fd1e6212ac3dd91fb0a8a04f2065c8f501c9026e03e927a811332e4043c0010bda06bc9da975f0c4614742dd400180021fe404480cd035e11540439813009a015c9fd82e88003000404493fb01361fbc2b0409b8002033417740898bd606bc2b293b509fa1ebc10283e905021fe2043c0870136032c0449228819b0fac04e40c58dde01fe01190de809f3e6c75780111f2d004e2a4804f002601fc9a980d280ff15342a4853f009e004c0c087db00ae01342a2820901a22aa4a0580fd020a210401988250e9e04e403f8025009a4df406240138a92153402b804f0a7e15143ab809301a607bc0668027021a18ac11f810f17b23e5406487710f320fac0098ef91f3a232475782531f2d03362a6854900ae013c29f809303de034c2a2810f1b82059406480cd01fa21043a782d70642441c412840f02720cf47cb801104463e6c0ac8f98819b015c1728dc0812f039c069404f809e15142a68221012e56542a4805711b200ca04bc54d0a92015c29f80a90a8a08ba027c54d0a92015c29f80a9034e151403e87570e9e025c06980df0182048c7ae8125009e3a9c01680812cb23a7c01380cd01924ab40c581fc809f15342a480570a7e02a406080d30a8a43e4acd804f1de504962a685490a7e1d5c02b80a901be034cb1b81a5004d048e2a6854900ae14fc05480970182069c06f80d30a8a01f40558ea701023a7c06880c91a2258dc10f4097812e048c2a484570e9e15340d3853f300e0fec7ae84570c5a1cd40e78322824715243ab809701c3541401340978a921534316853f039e1d3c02b80a90a8a01f4566956a80f301840704077831609249c3402b805601e4ad881b300ed01e603c802b0fea10e4b234079ab6206cc0d3802b00f21fd421c862b012e4cb4077c1031ef9025e0d9805700f21fd401588c101a607dc06f84290aee043c114969880f306cc01580779182034c02b80e703ed013e064810e805706cc02b802b001a015404b81a7017e107c11f846d112620f402780d30182269a027c7fd009e1fe2015c1b3012e015c02a81a7017e00ac0928267112621ec83f8077021a067c872902f0882187437f81df01de043a03bc02b0ffa01e403b80d280f3025c0d9805700aa069c05f812504ce224c41e87fd041214fc170402b8366025c0d380bf0ffa048c0699637021a18ac5ec83a3088601e40154097836608fc02b87fd03ee015404980d3034e11b44498897107a219c17081bb033a154404b8131020604fa0ddc1b300aa015c049823f08da224c41e82e101a6069c05f8a290aee0432044c4110111067e0698fb101bd067613080be82eb419401190ec82c311f402b4137833e091c120412f80ae02ac09b8eb0821306ec0974103801a0a3409840c18182034a070c623014a3c242f38e04805316f4bb04023842e038434986910052008c32d8103086e591c0ba41038cb60384348802900461a5c3498103046e05d2081c65b01c200a401186910d26040c22a81748207038401184750a96196c349869100521b940118695082204240b0810302eb14e4112416180461a4434986610cca1ec411241098b2a003c4b490f911fa0672070c02900461a5434886930dc61ff432d80e10449040e0de81af056e0eaa014c6910d261b8c37280290cb61fd43fe8439042100a6348869302c2085c2a5853d03e60424282899b03a203dc01481751e361f3478a40e192d2040a014c6930d2e152c34a86e501c23df41a2802881c31a4c34b8023046a103c20886e5056e26141d585391efa0d14070901a846b3c5c7be41f38dc61fdc10b853d0a96058437280230d2e1a5434886930cc219944b4859505561ec412c82352f723e942ce85a103e60d1401489851ec507ce0f98f8309a63aaa12cc0230d2e1a4cb6c9076846f53044f642178d221a4c371821682c31a4434986e302c2085e3fa82170ff9058601186970d221b8c11b87f7257608dc29e86e302c108de29e854b00461a5c34a86910a0a074407b853d1fae36747f884fb1e1d08d63fb92bb135907cebdc80111f0106860d0801104563ed2014cfbb1d7a00447e540238d2e0afc34a86e30dca00a42938521004607cc3fe83f30bee083c2b08629248907ce37286950d2e0afc01485270cb6008e011819583e64022014c6971efa0ad415f86950d221a4c372867f0526065432d8028845f01f47574195832a1a4434986e30dca11cc3fa821180023ce42b041958dc6) (ReplayFast.packedGroup 6 0xb5c20a915b0055002e00580458a920002005c01300161fda01fc109036100ae000844125e9002e000800b22222074015803f00960114ad1814726c1012e2f38000808b0dd401fc00125da444400983f913522074016c5f10f6a3fec0e181571ed500ae0128001005a4bb4888800b00260fe44d484ef08822074020802b007e3d4456286bb0f661e3c0a093d3133501062f881c30f6a055201fc0010fda00aca488ac4805700040578543005500b6000854300024bb4888800b00260fe44d484ef015211043f68627005600b4148863f005200fc49e821a807f064c048807d1db2092c76b402da2220fe44d480a9004a12ac000852722221104313821b02a216f48b1402b80021104a19811c804b196c000400b80021104313821b0202000400580e92229002e888801307fe00042208627043a036416b845b2262444418f831d00160ec41d5833712b601ac0a6911c8027000422082d7256a4a0c22b80d901d2004c29a80252cae436400585332cfa44741da833705cd009600080132506036488792b48027000440e906f256a054c3f890d1076e004c6838cd119ee0b3c66d40138002004c02990d122220fec1db84570fe24a0c05e92b502a641bc0d187f305ae00ac86c80fd005a00944ac8df8804b00947198e3d2c82572c099402d9c42009471f402b80024a0c06c8457256a110416b8859017d00960c5832b03c25884419401380021fc49768b6500024bb459b800125da41bc5ac881d256a054c22b87f121a20edc00987f316c644440d182d72c8224344408b3f000229cc3d1819701ad004e5848b01059e2bfa007c6ef00461ba2006c1a103290006006800102221fd2006c0010a9a015a000c001004a003c096800d009a14fc174400f804a00040068097031d00360068013004900360948000800b0014001802a800300b4007800d00020014015c03713550006006802d025a0004012854501490036006803f005a00040c7808f1cda17dc7cd400d8b361fe400080b705ea0fe4007812d00560094020800c807f00ac096823f0002063c007862d005a02dc1ff812f01d604b4afc803f00ce17c201fc12d0b3615942f493c901465704274806500c23c947c68fa91eb204140c581c4805b3abc000818f00aa0092007c12d000202dc0c7802501823d24007802d2d6a14fc040402d801e000405b803f004a063c015812d0182012c1ff8f49030a0fe4b58874f2cb2151429f802c801f0094000818f025a030405b8f49001e151487c403f804a00040c780d3016e012c1ff803f01823d2201fc021052600fc01c8047008a151403e8e9f1d663aac06480c70d1e12448a7404b8002063c060812d047e00947a5804b00723ac402ac54500f9012e00080b7025a00ac11f818f01823d2c00787391eb2012c55280690be1012e096807d22bd00ae012875700560382000c0b70001009e0f8900a8003024c132812d000208fc1f58f94800304c402a807b0126027c096823f004a1d5c025808308ca1f6c3158bd9112a009c3c288110a8a000406e85f08107012c09680d3047e4974090810e80f701ec1fb802b004a004c075407b812604b411f82ed266e040c7bf406783ba06347ac404b84ae00ac12740258ffa00949a9802504ca1ff451387fd004a0134096804b01ee034433182511e09012e15787fd004a0fa422a97a90ff900960fb87fd00960094076802b01d5012e025812d04420094155818d016e03040e58f5702fe3d22025c02503962304025825b03863d5a012c0b70396009403380c1025a1ff43fa8439010613b47a49647010209b477c807b0371020e54987f480cf019c3fe4025825a1ff43fa8033004901d60f581d680d30634075401580a604b400a800903ee01f401985450fe9019e01987f4802b00549a985e900fa1d2c0544015802a014c025d28d13ba012a00ac0530066005483793530a7601f40be824109da43c431886430a2e144c29f81170e1e57541fe8170802b014c019812d086e23049a980a900fa151403482510cc60054a4f8609210e46dc81e9740802b02a403a812d00ce09f4a678015037d01a6096935300ea023404180692d69020e460903d010502360968053015201f42a284d6810702a421b88c102e6050c23888f72b0d01a6054807d0a8a190c0298f9b00ce076c2b28f49016e03a405e8117006610dc0a3895b042a01b486c861309ca147c5208231018609a409340679f3607547ab405380a64d4c0d140538a8601f2025c04b118200cc0b180130fe9012e22a981300a6012c0968437300e41bca19978901520be44789193015648ec26e84d10b961eec1554053809604b4c03906f286602a403d8eaf038e09748a8404b8096004c08b8053026e1b5c03d8f9d0dde137c7574053886e11fa025c437118202b423f4033809600cc8888148806700cc0968633086e527c9d688c10fe2012c18780530d46037a025c7f10216019c3f7812d118202343f2804b03f23df40758103049a00cc07e843726c2439cb2391850106017c03484710581019e3f888c1025a00cc05a8437011a1f94ad080670c663d5c29585210c2603ac0c68565055502364608033025a5ac4b8587f1021618cc21b87eb011a444405a936121ce256c1c6805f00d2026c1628d1d0261026e3f887ef118204b401984370c661fac046851b02165ac49b091112e16)))) (q (q (ReplayFast.packedGroup 6 0x2bc060803b00ce07b4061403b80ce08140d6806b009a15941868310800f014c0098045002254743fb806902f60fbc846820100c2001c05d8a3b0aca15a494681c8800f0fbc219820f02f6001c04a803b00a24884abf88d4810b0794203883880e7187c06a4071841e2e1a01cc08f00722614bc8917080b7012c0514059860e0f5458e405781560194269890301e501462b2804b009a01ac9e48fa1014d00fe35d80dc806f044c0b9402b808214742c44029808214742bc4027806e44ec01591ba8043108c607401f8fee54741ff4017802e01ca00cc6b9001d005e00b822b004d005e76482271d99004601280018032005c008805700aa486c007928f0cc600042938525017245f487e801f00ca0b14164816906b211c417d401f802e004402b80550cc6000490d80b9251e1ecc00c80830959006600b801100ae015490d804d0051005e008805700aa486c007801e802300443b7803f003e0064054876f041e004400082930a4e149402d82e3016e005c02685652f420aac122808d1f1e3f247e3825300b2052c42e8f1910a6008401d88c51f09007e008813c80331dbc008804d0032007c3f280510b1d007e3b780110032007c02680410a420144309401f8ede0044057804d00821be43998699276e16540fa80e680331dbc3fb801900221dbc00f401980221dbc292851d0a4e000402680410166025404584ad12060ecc336921b2eae521c30987e50fd216542db856903d607d4357822d07620062008d1250d361464042876f00e2083c008407180aa11cc908866280231dbc3fb91252526459c863876f002200043ed87e50d36027c048816900e25d84039d01501a63b2a038d1252526459c863876f002200043ed87e50d36027c048975705c601c448186c700e63bbc82882332091024642b800f0d7e0b8c03840118d361fdc3f2809f0021021694990c702e501c6352802102d202140e58f8f1e120ddc038408582e602a41f587b51f4a3f2c7c28f4d0eea0d2446f40719d6e3f2c3468f84807f003c90d87e50d7a0134012803f0b1d017e333914c803f016c3f28025009a4a5c0a0871f0e5e007c02f803f015d017e35e80250005016e01288572eae198c3f2814100e21ec40674051804a04f401fc569000200940ba8857001e486cb6a87e50fd21654006805f007e00e4357403f857a016c1814017809a009402093d123bd004612182aa80031bbc00b80250002000e01f9001202a004476640018002024400b802527da1a6c02886630e6e01543f486fb00050146949817300a211cc3f487f680a3459c28c929302d205cc34d86ef067a484402880550fca0fdc1cf80ce8007459c001929302d205cc04c80bf07ee46840424099890e0e5a000c04d012243fc00b8099004a4a4c0b480ad02e64f7c28c869b27da010484580430dde03ac29080010b12159c07697570f6e0a940e6811481db03b4239843b07ed03b612f921106e601541fb40eb8d361be4b13890905aa1cda056c5270052589c48482d52ead0266021804121161bbc01280af0a4e1ed48b892150fee1f942ca81ed0131024600b8025015202b407680eb041e01f404840ed815a005c02680252526459c003800302d2039429385bd122103ae377814a815b02a400b86ef004a3ae47e381db015a4a4c7a74017841e431c0268025002e2614075802915aa486a075d0c70dde02f2074c04d2791005e0558017218e1bbc012820126aa019409e40e7adaa15942b3857b223a0262056cfc700223ee2039c6ff00e602b415580e51f8e16747e040e582ba07c4069c2331f7d028e035804d1c09028622e81890fed01d605980750142025400980d3014503860358a570b7e0c3206cd353012502de7938f2904963caa059c07501b20284033806b0aca02dc0f591330d8a02ca06cc0670aca02dc0f58fcc80eb036403a40df8d7a0376022800e80eb01ac033820f009a15947d093c9016e01d405340d980d6019c1078fa1247d035e7f5837906f63de2069c56500ce01ac1998f2f01e90216035808481a301ac00780c50a29030e2b280b6810b013404240c1810601c4362878e817f06dc0e4814f0175000689a800080f301e400040bd8416000205dc11f000102de9068000806300c400040b5823a0002059c0f1000102b61098000814705e4000409f8536000204dc2030001025e78f8000811f0464000408d9046000202dc05b0001020e51a800081032b14000407ba43a0002038c969000101b6842800080d718f400040698be60002033c5ed0001015e3f9800080ab1fc400040538a860002026c6590001010632b8000807f00fc7ff82531d9500fe0f881b4805b32dca298d06802714f4000400b80160004220862705fa0872005c00125da4444009802d00160a0c01f83f500e2013440e80250081013600084410c4e086c000800b009a01c4036856504790136000816d06d900b6000800b04f609e47a8801325da444422082d7103a26a41fc804d00a6184420d831b017615b4016405380022074009800b04f209ec02a87b50bce0004005844104f22074009827b00aa1ed431e91110c4e014caf685c680a7002c13c87b50026014c88883f913523d442e1800125da444478c815080ab0004976911107f226a422086272bda0004313802d0c7a17242d985ce80a744440fb404da222002c13d8f510882) (q (ReplayFast.packedGroup 6 0x83c02d40d1808a0342013c20f004d015e1078056802b005400540338066002a016c02d001501e610792028083083c020807881b7083c0cc40d7808a09fa06ac0450269034e083800a819f083c0c140cd841e5e4203ec07d001503261078f18818f29d4005402f805e002a062c20f2ca1030e10782aa8183083c2f840bfaa7a002a05dc20f130902e610792fe816f4f5400540b3a4ba002a058d069001502bea92800a815b083cb1d40a7ac0a002a052c20f0149028e063800a81430414005409f8192002a049c0451cc102360228e9c810f01146f840838266002a03fc0451c7901ee0228e2880e701140464067808a341202cc0451ba5012e0228e1e80630114647401f808a3a1a00ec0451cbd003610785f1048a002c107807d0442063475b805f1ebd002e022820f00262d64005805516ca18745b1870d000602a400e8b370f1a0f5c007800d04d50076107804500262d645b1800b00aa2d94386816115f227fc48a8813003a4b94588401d808a083c5b1800b00aa2d940098b5902c22be44ff891510e21c341f69149165a05bc0fd8b1c8017083c0058b48801f014c124400b804a083c0228b630016003602981d88017083c009801d015200c45ad85dd1f8e0114007820f00260074054803116b6177433686610cd6002c35e8073003e019c10781c706520aec00688c900b1007e009801d015217741ee8faa80170114107807316c6014c0ec820f008a004c00e80a900622d6c2ee83dd2056118c3fb800b003e01ec0254073802601ca03dc20f073e0f8c4fe80fe80970114107800b00622d6c009801d0152118c0258af9256e028407f404b841e004c00e80a916b2187c067879d2ce62cda005c20f00162cfa018c4630062012602287f68063083c02285650026007405483dd08c62d8c02980a3013e0fe404e839f00d9002e1078013003a02a423180310be2002c025856500a6083c022801316c60764124801101a24132005c045041e004c5ac8b630e222c7423180310be211241bb801d01520f7402483f900f62cdc367804b0aca2be4051800b094a2cb41478b0a80f70114107801316b22d8c3868b6480930114107801316b22d8c38686ff2a3a2d92018c20f0892004c00e80a907ba1eac0c888bb00fe00c44428881112a23fc23389f9083a1e1403d80828063083c022844916c6012403f87ab002600740548191117617741ee8b5915760e3c201823b065e09c452f8891112a0b4c40889f900621f5a041c045041e2d8c443881300a6038a03fc20f008a004c00e80a907ba2d8c08d8b588093083c0228013003a02a40c887ab08920f745b18b591176046c10780450026007405481910f56177422483dd16c601fc2338891112a220445e881115760e3c02489f907921f5c19782730da6079a03fc013003a02a422484031576221444a905880f71bfcaa680a7256e2cd2018c6d30c5d0076107801d2b622cfc1078463003a056c022820f003a0f1404984232b622d8c143807b165a297c44a8811006101ee87f801c8063014c06d401d808a083c231807f00262d645b1801d14122d9200ec045041e0104231807f0126108c5b1846b1122004c5ac8177112620f44a5807b02a6225440888971026260c58e84430c3e014c0ec80e30eba1bfc27c873f2a9a56343c2801d0be2021c59f83c50fa61e8c0188674803b41ec31d945d003a020a055c79917b60a040208681008a031436280bc8127083c231809315f1029e10790a8814701140ec824901a240aa041c1d904861f4200fc045003d01b60368082813f01340f1409d8096086204cc069066502560348f06812301146aa4029805207fa047c071190902360388c808117000c72840858096030a040c451054501fe107807b089a2d2203dc20f161501d61eb82a90bba0634200808480e7014c008406f933203f403d896d1b9101b602685bd010101ae10785650096072c03e824903b2016c0688eea80c317c4011c00303ed006610780ab017a0afc15b80610032008c22b9614804707dc05e80c50032008c10780ab056e0afc02f959505560914165831501ae3722030c20f00be17c43dd80bd041e01fc0554023841e02ac05e8023056e0afc02f90df0761014674380731c3d011e10780aa80774a741834037886a230a01ac1eb0053014c00dc01b00ea240c1d98029041e01a403288fd000617c47d2812b008a076401a4029819a0ec200dc045003603141078069000600a200dc069041e000c00d80298b961eec2f8401b80d2004c05e909f093201a47e6869f292a0334378400380d2000a004ca7f19f9000e009801b0076000c107805105560024b2880f7016210d490a92290f6a23543dd84d32271006e01d8003041e014415580530022490400d82431e01006e107803b0012060a001c003008200a41f48207040a011c0a381ab1e5e006a014c0370052014c00b40298006018401481fe80c30184293921480c301840f6806f002600ec02980be80c3000c01d8207040a011c0a3806f14760722001c053006e000a007c053001d00de030806707e6004c02980370019019e02280530ddd018626780de80770114033803b00a61594068403b80ea00ea028c3f3013900ee033805500760fbc02880611f463abc7cd8f9d233607c42b284cb246901863c2803b00ce013403681ed192d014601d83e900ce) (ReplayFast.packedGroup 5 0x406c81f7000a000406c8221049201f400380df0026000c2cd801d09b2025400c4003800a00040228070800300140008003001e014c009808f0492001c06e86bf02ea01f40e5863b001a031c634801b123e3112007c05300060114002400783b200947e34003800e07dc0018053009a0124007805300d2159404e806d0b7a03840748016801f037c01f80f8800f014c01180c1048607dc0348f9a800b000400281f701b200c2002c0010062000400a805300fa003c0e5801d000a029406680650092004c22280b5017a1b340ba96d5004a001a00ec0251d6d0056019808d266a054c0078015003a1154946980700960edc3c6807503d201cc41a856520fe025cb3a801e803b4cd40a9800f002a072c03f83cb0316114404080532bb217e40508bf1003a021c8a4804a803b0244023899700b900361ee81a8800f092400680d11f8d000600080530026082400380030037033c0354007809208240678007089a60140bb88931b3a20f406980b100de02fc0a985f900d200840c38028800f39440498d8d01960d72000c0530026006c0008027003a0924054808b006a001a00ec013004e006c000802b0152022c01b8007803a02dc4228919003a42fc003804a806f000401580a90116009c00d8035814e398a015c0010036009c0158035004e006c0008e62806b009c00080a71ca100ae03e801d003e00ac05b809f108220fc4128837010601dc050807b21460162013c01b004d00ae06b8050804f009c00180a900fa3aba013c003086a08240238079004e00ac01a8255019202f201ac003041201e400883068057449401d402781aa00da00dc05500020224045809f00d2072c22180530022553400d824300c215943cc80d1013202ac09d8f032e3200ac072401b8886014c044806900225534000808b013e08241108f010172031414e804f006a006c06d8027015a3ca427a80a1013607246788dd68113000402982091ca2027c035c0a900fa0924012802f9e0201e475b400188c6012403780bf00d2072c2218423089a039c059846920f6007c44a8811018638440718e3301120184017945d00d6378c07e8cf11a921b5c30187852a9a014c00040e38846113423488971026224c43d80b3003e039c03481cb0886181c19580610aca026402980e302ce1bfc3c280ab0699030e22680bf01664684a9d80c30c0e38ca05fc44d078a0f4405f8e332a763842073c891300901be054805307ba108c22684630166534c00f8045018101ae31d8144801701bc0054045801601140354051808a0142030c20f00c100de02280368077011401d4019808a006201cc20f0071017e107805e80b7))) (q (ReplayFast.packedGroup 3 0x14c0e5800700b600240e5800700b6017c023800307ce015c8e981cb008e018c15b80a5007a02f2004c97d00020022003c1cb00a6011c001969500820f9c90a80cd007a02ec04284592c8e015c20880bd007e0adc1d64003801a014c001800718d10036029807d049200340e580390039001e0038030801b0004673800d00a6001a006c00100cd001e03e824907ba001c00e80fb1f290016449883d015d000e029800d0182177403e801d0396000c00680c10bba004c023820900f2001c15e8209002201ac1838004801b000c0298044800b027c0518d9c80070094009801f013e014c03e82490412072c017400180a6) (q (ReplayFast.packedGroup 2 0x43da80c11f4a066c10687ab00161da2004c0032b620002002c0d90005000600980070002000c06c8ce7181633dc00280088007000c0fb40098006000400481f701b2592460540098002544c4838ca308da0f446688003000207dc06c8c0b00ce05eca9d82db0059001e011800380a60094124807d1d6e) (ReplayFast.packedGroup 0 0xa00040218002800b001c00280130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38904 : (runProg 6 (evenMask 217) (s38904,get4 s38904 0) p38904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h63 h64 h80 h88 h103 h104 h106 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s38904 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R (R Z7646 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),(R (R Z4312 u63 63) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1468 29),Z5064,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R (R Z5607 u63 63) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z161,Z3572,Z161,Z161⟩,⟨Z972,(R (R Z4512 u63 63) u127 127),Z972,Z972⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5179,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z5807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z305,Z3860,Z305,Z305⟩,⟨Z1140,Z4772,Z1140,Z1140⟩,⟨(R Z1947 u40 40),(R (R Z5306 u63 63) u127 127),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2736,(R (R Z6939 u16 16) u80 80),Z2736,Z2736⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4118 u63 63) u127 127),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1375,Z4925,Z1375,Z1375⟩,⟨(R u106 Z2175 106),Z5454,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2939 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z35,Z3392,(R (R Z7676 u24 24) u88 88),Z35⟩,⟨Z724,Z4364,Z724,Z724⟩,⟨(R u29 Z1502 29),(R (R Z5087 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R (R Z5652 u63 63) u127 127),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z187,Z3633,Z187,Z187⟩,⟨Z1003,Z4600,Z1003,Z1003⟩,⟨(R Z1791 u39 39),Z5206,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3980,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),Z4814,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5339 u63 63) u127 127),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2770,(R (R Z7068 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,⟨Z1400,Z4952,Z1400,Z1400⟩,⟨Z2199,Z5495,Z2199,Z2199⟩,⟨(R Z2994 u124 124),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,Z7748,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4404,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z5111,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2412 109),Z5708,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z251,Z3722,Z251,Z251⟩,⟨(R Z1036 u88 88),Z4702,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1834,Z5231,Z1834,Z1834⟩,⟨(R u113 Z2612 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4044,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1315,Z4849,Z1315,Z1315⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5377,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2791,(R (R Z7113 u24 24) u88 88),Z2791,Z2791⟩⟩,⟨⟨Z560,(R (R Z4187 u63 63) u127 127),Z560,Z560⟩,⟨Z1418,Z4980,Z1418,Z1418⟩,⟨Z2232,Z5526,Z2232,Z2232⟩,⟨(R u60 Z3056 60),(R (R Z7455 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z928,Z4452,Z928,Z928⟩,⟨(R Z1604 u127 127),Z5139,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2506 113),(R (R Z5749 u63 63) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z285,Z3793,Z285,Z285⟩,⟨Z1091,Z4745,Z1091,Z1091⟩,⟨Z1864,Z5263,Z1864,Z1864⟩,⟨Z2664,Z6842,Z2664,Z2664⟩⟩,⟨⟨(R Z483 u42 42),Z4071,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1345,Z4899,Z1345,Z1345⟩,⟨(R u104 Z2082 104),Z5422,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2867,(R (R Z7301 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4252 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1440,Z5027,Z1440,Z1440⟩,⟨Z2260,Z5557,Z2260,Z2260⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7568 u24 24) u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R (R Z7653 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z671,Z4322,Z671,Z671⟩,⟨(R u29 Z1474 29),Z5071,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z5619,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z173,Z3589,Z173,Z173⟩,⟨Z983,Z4534,Z983,Z983⟩,⟨Z1712,Z5185,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R (R Z5816 u63 63) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z317,Z3866,Z317,Z317⟩,⟨(R Z1145 u88 88),Z4782,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1951 104),Z5313,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2746,(R (R Z6944 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z516,Z4123,Z516,Z516⟩,⟨Z1383,Z4932,Z1383,Z1383⟩,⟨(R u106 Z2179 106),Z5460,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u60 Z2950 60),(R (R Z7409 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,Z7703,(R u1 Z39 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R (R Z4368 u63 63) u127 127),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1506 29),Z5091,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5659,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z191,Z3642,Z191,Z191⟩,⟨(R Z1010 u24 24),Z4615,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1809 103),Z5210,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2578 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3992,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1254,Z4820,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5347,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2775,(R (R Z7075 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z545,Z4154,Z545,Z545⟩,⟨Z1406,Z4962,Z1406,Z1406⟩,⟨Z2212,Z5501,Z2212,Z2212⟩,⟨(R u60 Z3007 60),(R (R Z7435 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,Z7780,(R u65 Z71 65)⟩,⟨Z901,(R (R Z4417 u63 63) u127 127),Z901,Z901⟩,⟨(R u29 Z1554 29),Z5118,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z5719,Z2435,Z2435⟩⟩,⟨⟨Z262,Z3756,Z262,Z262⟩,⟨(R Z1040 u88 88),Z4715,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1844 u40 40),Z5238,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2617 113),(R (R Z6820 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4048 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R Z4858 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5389 u63 63) u127 127),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2817,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z564,Z4210,Z564,Z564⟩,⟨(R u60 Z1422 60),Z4989,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2238,(R (R Z5531 u63 63) u127 127),Z2238,Z2238⟩,⟨(R u60 Z3066 60),(R (R Z7470 u16 16) u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3525,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z933,(R (R Z4465 u63 63) u127 127),Z933,Z933⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5147 u63 63) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z5759,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨Z1105,Z4752,Z1105,Z1105⟩,⟨(R u45 Z1880 45),Z5268,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2675 u124 124),Z6851,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u106 Z489 106),Z4084,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1353,Z4906,Z1353,Z1353⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z5430 u63 63) u127 127),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u128 (R u104 Z2874 104) 128),Z7325,(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4260,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R (R Z5046 u63 63) u127 127),Z1445,Z1445⟩,⟨(R u106 Z2270 106),(R (R Z5576 u63 63) u127 127),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3199 128),(R (R Z7576 u24 24) u88 88),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R (R Z7657 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R (R Z695 u13 13) u16 16),Z4334,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5076,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R (R Z5624 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z178,Z3614,Z178,Z178⟩,⟨Z988,(R (R Z4550 u63 63) u127 127),Z988,Z988⟩,⟨(R Z1737 u42 42),(R (R Z5192 u63 63) u127 127),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2549 113),Z5858,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨Z1160,(R (R Z4798 u63 63) u127 127),Z1160,Z1160⟩,⟨(R u104 Z1962 104),Z5321,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2750,(R (R Z6972 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z522,Z4130,Z522,Z522⟩,⟨Z1389,Z4939,Z1389,Z1389⟩,⟨(R u106 Z2184 106),Z5468,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2971 u42 42),(R (R Z7417 u16 16) u80 80),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3427,Z7716,(R u1 Z43 1)⟩,⟨(R (R Z774 u77 77) u80 80),Z4381,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u29 Z1510 29),Z5097,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2364 109),Z5675,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1018,(R (R Z4620 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1820,Z5217,Z1820,Z1820⟩,⟨(R u49 Z2588 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4005,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z4829,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2016 103),Z5359,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2780,(R (R Z7080 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z550,Z4170,Z550,Z550⟩,⟨Z1410,Z4969,Z1410,Z1410⟩,⟨Z2219,Z5510,Z2219,Z2219⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7441 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,Z7821,(R u1 Z90 1)⟩,⟨Z908,Z4422,Z908,Z908⟩,⟨(R u29 Z1565 29),(R (R Z5126 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5724 u63 63) u127 127),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z267,Z3761,Z267,Z267⟩,⟨(R u29 Z1051 29),(R (R Z4730 u63 63) u127 127),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u104 Z1851 104),(R (R Z5246 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u60 Z2637 60),(R (R Z6825 u24 24) u88 88),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z455 u77 77),Z4055,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1333,(R (R Z4867 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u104 Z2068 104),Z5410,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2829 103),(R (R Z7231 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z569,Z4220,Z569,Z569⟩,⟨(R u60 Z1426 60),(R (R Z5001 u63 63) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2242,Z5537,Z2242,Z2242⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7477 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z954,Z4469,Z954,Z954⟩,⟨(R u128 Z1639 128),Z5153,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2514 113),(R (R Z5778 u63 63) u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z294,Z3829,Z294,Z294⟩,⟨(R Z1118 u24 24),Z4757,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1906 109),Z5279,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2680 u124 124),Z6869,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,⟨Z1357,Z4915,Z1357,Z1357⟩,⟨(R u106 Z2164 106),Z5439,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 (R u104 Z2883 104) 128),Z7344,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨Z600,Z4276,Z600,Z600⟩,⟨Z1453,Z5052,Z1453,Z1453⟩,⟨(R u106 Z2279 106),(R (R Z5583 u63 63) u127 127),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u128 Z3306 128),(R (R Z7633 u24 24) u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3351,(R (R Z7669 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R Z719 u77 77) u80 80),Z4352,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1493 93),Z5082,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5645,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z183,Z3618,Z183,Z183⟩,⟨Z993,Z4584,Z993,Z993⟩,⟨Z1761,Z5199,Z1761,Z1761⟩,⟨(R u113 Z2553 113),(R (R Z5865 u63 63) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3879,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1186,Z4803,Z1186,Z1186⟩,⟨Z1969,Z5329,Z1969,Z1969⟩,⟨Z2762,(R (R Z6977 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z531,Z4138,Z531,Z531⟩,⟨Z1393,Z4943,Z1393,Z1393⟩,⟨(R u106 Z2188 106),Z5476,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2989 106),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,Z7730,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4386,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1530 93),Z5104,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z5700,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3675,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1029,(R (R Z4689 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1827,Z5222,Z1827,Z1827⟩,⟨(R u113 Z2602 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4032,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1293 93),Z4838,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),Z5367,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2784,(R (R Z7107 u24 24) u88 88),Z2784,Z2784⟩⟩,⟨⟨Z556,Z4183,Z556,Z556⟩,⟨Z1414,Z4975,Z1414,Z1414⟩,⟨Z2225,(R (R Z5520 u63 63) u127 127),Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7447 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z923,Z4434,Z923,Z923⟩,⟨(R u93 Z1582 93),Z5133,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 (R u104 Z2475 104) 128),(R (R Z5742 u63 63) u127 127),(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩⟩,⟨⟨Z281,Z3765,Z281,Z281⟩,⟨(R u93 Z1076 93),Z4734,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5254,Z1860,Z1860⟩,⟨Z2647,Z6832,Z2647,Z2647⟩⟩,⟨⟨Z465,Z4063,Z465,Z465⟩,⟨Z1341,(R (R Z4875 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u104 Z2073 104),Z5418,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7296 u16 16) u80 80),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z579,Z4246,Z579,Z579⟩,⟨Z1430,Z5012,Z1430,Z1430⟩,⟨(R u60 Z2250 60),Z5549,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7505 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨Z152,Z3540,Z152,Z152⟩,⟨Z967,Z4494,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5160,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z5788 u63 63) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z298,Z3842,Z298,Z298⟩,⟨Z1127,(R (R Z4767 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1934,Z5298,Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4107,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1368,Z4921,Z1368,Z1368⟩,⟨(R u106 Z2171 106),Z5445,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2908 49),Z7381,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z607,Z4298,Z607,Z607⟩,⟨(R Z1462 u124 124),Z5058,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2297 45),(R (R Z5597 u63 63) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R (R Z7640 u24 24) u88 88),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R (R Z7647 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z615,Z4314,Z615,Z615⟩,⟨(R u29 Z1469 29),Z5067,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z5608,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z162,Z3574,Z162,Z162⟩,⟨Z979,Z4514,Z979,Z979⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5181,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z5809,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z306,Z3861,Z306,Z306⟩,⟨(R Z1142 u88 88),Z4773,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1948 u40 40),Z5308,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2737,(R (R Z6940 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4119 u63 63) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1380,Z4927,Z1380,Z1380⟩,⟨(R u106 Z2176 106),Z5455,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2942 u125 125),(R (R Z7402 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R (R Z7678 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R (R Z4365 u63 63) u127 127),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1503 29),Z5088,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5654,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z188,Z3637,Z188,Z188⟩,⟨Z1004,Z4602,Z1004,Z1004⟩,⟨(R u103 Z1796 103),(R (R Z5207 u63 63) u127 127),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2558 113),Z6725,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z343,Z3986,Z343,Z343⟩,⟨(R Z1198 u88 88),Z4815,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5340,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2771,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,⟨Z1401,Z4953,Z1401,Z1401⟩,⟨Z2205,Z5497,Z2205,Z2205⟩,⟨Z2999,(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z7749,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4408,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1535 93),Z5113,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5712,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z255,Z3733,Z255,Z255⟩,⟨(R Z1037 u88 88),(R (R Z4707 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1838,Z5233,Z1838,Z1838⟩,⟨(R u113 Z2614 113),(R (R Z6806 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,(R (R Z4045 u63 63) u127 127),Z406,Z406⟩,⟨Z1321,Z4850,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5381 u63 63) u127 127),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2794,(R (R Z7115 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z561,(R (R Z4188 u63 63) u127 127),Z561,Z561⟩,⟨Z1419,Z4982,Z1419,Z1419⟩,⟨Z2235,Z5527,Z2235,Z2235⟩,⟨(R u60 Z3060 60),(R (R Z7456 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z930,Z4454,Z930,Z930⟩,⟨Z1606,Z5142,Z1606,Z1606⟩,⟨(R u113 Z2507 113),(R (R Z5752 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z287,Z3794,Z287,Z287⟩,⟨Z1095,Z4749,Z1095,Z1095⟩,⟨Z1868,Z5264,Z1868,Z1868⟩,⟨Z2667,Z6843,Z2667,Z2667⟩⟩,⟨⟨(R Z484 u42 42),Z4074,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1347,(R (R Z4900 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2083,Z5425,Z2083,Z2083⟩,⟨(R u128 Z2868 128),(R (R Z7304 u16 16) u80 80),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4254,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1441,(R (R Z5028 u63 63) u127 127),Z1441,Z1441⟩,⟨(R u60 Z2261 60),(R (R Z5558 u63 63) u127 127),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R (R Z7569 u24 24) u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R (R Z7654 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z692 u13 13) u16 16),Z4325,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z5072 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),Z5620,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z175,Z3591,Z175,Z175⟩,⟨Z984,Z4545,Z984,Z984⟩,⟨(R Z1733 u42 42),(R (R Z5186 u63 63) u127 127),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2530 49),Z5853,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z328,Z3868,Z328,Z328⟩,⟨Z1146,(R (R Z4783 u63 63) u127 127),Z1146,Z1146⟩,⟨(R u104 Z1954 104),Z5314,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2747,(R (R Z6947 u24 24) u88 88),Z2747,Z2747⟩⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,⟨Z1384,Z4935,Z1384,Z1384⟩,⟨(R u106 Z2180 106),Z5462,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u60 Z2957 60),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7712,(R u1 Z40 1)⟩,⟨(R (R Z771 u77 77) u80 80),Z4374,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),Z5092,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5661,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z192,Z3644,Z192,Z192⟩,⟨(R Z1014 u24 24),Z4616,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1810 103),Z5211,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2579 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z347,Z3998,Z347,Z347⟩,⟨(R u29 Z1255 29),Z4824,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5351 u63 63) u127 127),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2776,(R (R Z7076 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,⟨Z1407,(R (R Z4965 u63 63) u127 127),Z1407,Z1407⟩,⟨Z2213,(R (R Z5502 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u60 Z3009 60),(R (R Z7437 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z87,Z3463,Z7782,Z87⟩,⟨Z904,(R (R Z4418 u63 63) u127 127),Z904,Z904⟩,⟨(R u29 Z1555 29),Z5122,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5720,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z263,Z3758,Z263,Z263⟩,⟨(R Z1041 u88 88),Z4716,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1845 104),Z5242,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2626,(R (R Z6822 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z4050,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,Z4859,Z1328,Z1328⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5403,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u103 Z2819 103),(R (R Z7191 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z565,Z4214,Z565,Z565⟩,⟨(R u60 Z1423 60),(R (R Z4990 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2239,Z5532,Z2239,Z2239⟩,⟨(R u60 Z3067 60),(R (R Z7471 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3527,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z934,(R (R Z4466 u63 63) u127 127),Z934,Z934⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5148,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z5760 u63 63) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨Z1114,Z4754,Z1114,Z1114⟩,⟨(R Z1894 u39 39),Z5273,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2676 u124 124),Z6863,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,⟨Z1354,Z4907,Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 Z2877 128),(R (R Z7332 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z593,Z4262,Z593,Z593⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨(R u106 Z2272 106),Z5579,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3209 u125 125),Z7581,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R (R Z7658 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z714,Z4336,Z714,Z714⟩,⟨(R u93 Z1486 93),Z5077,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5638,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z179,Z3615,Z179,Z179⟩,⟨Z989,(R (R Z4551 u63 63) u127 127),Z989,Z989⟩,⟨(R u106 Z1749 106),Z5193,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2550 113),(R (R Z5859 u63 63) u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z332,Z3876,Z332,Z332⟩,⟨Z1164,Z4799,Z1164,Z1164⟩,⟨(R u104 Z1963 104),Z5322,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2751,(R (R Z6973 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z524,Z4132,Z524,Z524⟩,⟨Z1390,Z4940,Z1390,Z1390⟩,⟨(R u106 Z2185 106),Z5471,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2978 106),(R (R Z7421 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,Z7720,(R u1 Z44 1)⟩,⟨(R Z776 u77 77),Z4382,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1527 93),Z5098,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2365 109),(R (R Z5679 u63 63) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3660,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨Z1821,Z5218,Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4006,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1286 93),Z4833,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2019 103),Z5361,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2781,(R (R Z7083 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z551,Z4175,Z551,Z551⟩,⟨Z1411,Z4970,Z1411,Z1411⟩,⟨Z2220,Z5512,Z2220,Z2220⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7442 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7824,(R u1 Z91 1)⟩,⟨Z920,Z4426,Z920,Z920⟩,⟨(R u29 Z1567 29),Z5127,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5738,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨(R u29 Z1057 29),(R (R Z4731 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,Z5249,Z1854,Z1854⟩,⟨(R u60 Z2639 60),(R (R Z6826 u24 24) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,⟨Z1335,Z4871,Z1335,Z1335⟩,⟨(R u104 Z2069 104),(R (R Z5411 u63 63) u127 127),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u103 Z2832 103),(R (R Z7235 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z573,Z4230,Z573,Z573⟩,⟨Z1427,Z5002,Z1427,Z1427⟩,⟨Z2247,Z5538,Z2247,Z2247⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7481 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3533,Z139,Z139⟩,⟨Z959,Z4470,Z959,Z959⟩,⟨(R u128 Z1645 128),Z5155,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u113 Z2515 113),(R (R Z5782 u63 63) u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z3830,Z295,Z295⟩,⟨(R Z1119 u24 24),Z4758,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5281,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2682 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z497,Z4100,Z497,Z497⟩,⟨Z1358,Z4916,Z1358,Z1358⟩,⟨(R u106 Z2165 106),Z5441,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2893,Z7346,Z2893,Z2893⟩⟩,⟨⟨Z601,Z4278,Z601,Z601⟩,⟨Z1456,(R (R Z5053 u63 63) u127 127),Z1456,Z1456⟩,⟨(R u106 Z2281 106),(R (R Z5586 u63 63) u127 127),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 Z3310 128),(R (R Z7636 u24 24) u88 88),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3352,(R (R Z7670 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R (R Z720 u77 77) u80 80),Z4356,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5083,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2333 45),(R (R Z5646 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z184,Z3619,Z184,Z184⟩,⟨Z997,(R (R Z4586 u63 63) u127 127),Z997,Z997⟩,⟨Z1773,Z5202,Z1773,Z1773⟩,⟨(R u113 Z2554 113),(R (R Z5868 u63 63) u127 127),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3881,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1191,Z4811,Z1191,Z1191⟩,⟨Z1975,Z5330,Z1975,Z1975⟩,⟨Z2764,(R (R Z6979 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z533,Z4140,Z533,Z533⟩,⟨Z1394,Z4946,Z1394,Z1394⟩,⟨Z2189,Z5479,Z2189,Z2189⟩,⟨Z2990,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3451,Z7734,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4398,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5105,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z5701 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z244 u77 77),Z3677,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1030,(R (R Z4690 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1828,Z5224,Z1828,Z1828⟩,⟨(R u113 Z2603 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z380,Z4035,Z380,Z380⟩,⟨(R u93 Z1299 93),Z4845,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5368,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2785,(R (R Z7108 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z557,Z4184,Z557,Z557⟩,⟨Z1415,Z4977,Z1415,Z1415⟩,⟨Z2229,Z5521,Z2229,Z2229⟩,⟨(R Z3051 u127 127),(R (R Z7450 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,Z4436,Z924,Z924⟩,⟨(R u93 Z1590 93),Z5136,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u104 Z2478 104) 128),Z5745,(R u128 (R u104 Z2478 104) 128),(R u128 (R u104 Z2478 104) 128)⟩⟩,⟨⟨Z282,Z3767,Z282,Z282⟩,⟨(R u93 Z1077 93),Z4737,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1861 104),(R (R Z5257 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u60 Z2648 60),Z6833,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z470,Z4064,Z470,Z470⟩,⟨Z1342,(R (R Z4893 u63 63) u127 127),Z1342,Z1342⟩,⟨(R u104 Z2074 104),Z5419,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z7297 u16 16) u80 80),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z580,Z4248,Z580,Z580⟩,⟨(R u60 Z1431 60),Z5015,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2251,(R (R Z5550 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3158,(R (R Z7506 u24 24) u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z158,Z3564,Z158,Z158⟩,⟨Z968,Z4496,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5163,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z5802,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z299,Z3847,Z299,Z299⟩,⟨Z1128,Z4769,Z1128,Z1128⟩,⟨Z1943,Z5299,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4114,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1369,Z4922,Z1369,Z1369⟩,⟨(R u106 Z2172 106),Z5449,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2921 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z611,Z4306,Z611,Z611⟩,⟨(R Z1463 u124 124),Z5060,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2298 45),Z5602,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 (R Z3314 u127 127) 128),(R (R Z7641 u24 24) u88 88),(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R (R Z7649 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4317,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z5068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z5615,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨Z165,Z3575,Z165,Z165⟩,⟨Z980,Z4519,Z980,Z980⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5182 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z5810 u63 63) u127 127),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,Z3863,Z308,Z308⟩,⟨(R Z1143 u88 88),Z4774,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,(R (R Z5309 u63 63) u127 127),Z1949,Z1949⟩,⟨Z2742,(R (R Z6941 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z506,(R (R Z4120 u63 63) u127 127),Z506,Z506⟩,⟨Z1381,Z4928,Z1381,Z1381⟩,⟨(R u106 Z2177 106),Z5458,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2946,(R (R Z7404 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R (R Z7685 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z4366 u63 63) u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1504 29),Z5089,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z5657,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z189,Z3639,Z189,Z189⟩,⟨Z1005,Z4604,Z1005,Z1005⟩,⟨Z1800,Z5208,Z1800,Z1800⟩,⟨Z2575,(R (R Z6736 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u103 Z344 103),Z3988,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),Z4816,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5341,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2773,(R (R Z7071 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z543,Z4150,Z543,Z543⟩,⟨Z1402,Z4960,Z1402,Z1402⟩,⟨Z2209,(R (R Z5498 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u60 Z3002 60),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,Z7776,(R u65 Z69 65)⟩,⟨Z883,Z4414,Z883,Z883⟩,⟨(R u93 Z1536 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z5715,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z256,Z3735,Z256,Z256⟩,⟨(R Z1038 u88 88),(R (R Z4708 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1839 u40 40),(R (R Z5234 u63 63) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2615 113),(R (R Z6818 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4046 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z4855,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5384,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2813 u39 39) u63 63),(R (R Z7116 u24 24) u88 88),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z562,Z4194,Z562,Z562⟩,⟨(R u60 Z1420 60),Z4985,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2236,Z5528,Z2236,Z2236⟩,⟨(R u60 Z3061 60),(R (R Z7459 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z931,Z4462,Z931,Z931⟩,⟨(R (R Z1627 u16 16) u24 24),Z5143,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2508 113),Z5755,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z288,Z3801,Z288,Z288⟩,⟨Z1101,(R (R Z4750 u63 63) u127 127),Z1101,Z1101⟩,⟨Z1871,Z5266,Z1871,Z1871⟩,⟨Z2670,Z6849,Z2670,Z2670⟩⟩,⟨⟨Z486,Z4078,Z486,Z486⟩,⟨Z1348,(R (R Z4903 u63 63) u127 127),Z1348,Z1348⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5427,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u128 Z2871 128),(R (R Z7305 u16 16) u80 80),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4256,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1442,Z5042,Z1442,Z1442⟩,⟨(R u60 Z2262 60),Z5572,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u128 Z3195 128),(R (R Z7571 u24 24) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R (R Z7655 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R (R Z693 u13 13) u16 16),Z4326,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5073,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2318 109),Z5621,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z176,Z3595,Z176,Z176⟩,⟨Z985,Z4546,Z985,Z985⟩,⟨Z1735,Z5188,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5855,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z329,Z3873,Z329,Z329⟩,⟨(R Z1147 u88 88),Z4784,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,Z5315,Z1956,Z1956⟩,⟨Z2748,(R (R Z6959 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨Z519,Z4126,Z519,Z519⟩,⟨Z1385,(R (R Z4936 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u106 Z2182 106),(R (R Z5463 u63 63) u127 127),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u60 Z2959 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7713,(R u1 Z41 1)⟩,⟨(R (R Z772 u77 77) u80 80),Z4377,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1508 29),Z5093,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z5662 u63 63) u127 127),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z193,Z3649,Z193,Z193⟩,⟨(R Z1015 u24 24),(R (R Z4618 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1815,Z5213,Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z353,Z4000,Z353,Z353⟩,⟨(R u29 Z1266 29),(R (R Z4825 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5352,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2777,(R (R Z7077 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,⟨Z1408,Z4966,Z1408,Z1408⟩,⟨Z2214,(R (R Z5505 u63 63) u127 127),Z2214,Z2214⟩,⟨Z3041,(R (R Z7438 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7818,Z88⟩,⟨Z906,(R (R Z4419 u63 63) u127 127),Z906,Z906⟩,⟨(R u29 Z1556 29),Z5123,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5721,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z264,Z3759,Z264,Z264⟩,⟨Z1042,(R (R Z4719 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1847,Z5243,Z1847,Z1847⟩,⟨Z2628,(R (R Z6823 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1329,Z4862,Z1329,Z1329⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5407 u63 63) u127 127),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2820,(R (R Z7195 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z567,Z4216,Z567,Z567⟩,⟨Z1424,Z4991,Z1424,Z1424⟩,⟨Z2240,Z5533,Z2240,Z2240⟩,⟨(R u60 Z3068 60),(R (R Z7472 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z936,(R (R Z4467 u63 63) u127 127),Z936,Z936⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5151,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z5774,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z292,Z3825,Z292,Z292⟩,⟨(R Z1116 u24 24),Z4755,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5275,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2678 u124 124),Z6864,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u106 Z492 106),Z4087,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1355,Z4911,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z5434,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u104 Z2878 104),(R (R Z7336 u24 24) u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z594,Z4264,Z594,Z594⟩,⟨Z1450,Z5049,Z1450,Z1450⟩,⟨Z2275,(R (R Z5580 u63 63) u127 127),Z2275,Z2275⟩,⟨(R u128 Z3304 128),Z7598,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R (R Z7667 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z715,Z4346,Z715,Z715⟩,⟨(R u93 Z1489 93),Z5078,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z5639,Z2329,Z2329⟩⟩,⟨⟨Z181,Z3616,Z181,Z181⟩,⟨Z991,(R (R Z4552 u63 63) u127 127),Z991,Z991⟩,⟨(R u106 Z1753 106),Z5195,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2551 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3877,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1167,Z4800,Z1167,Z1167⟩,⟨(R u104 Z1965 104),(R (R Z5326 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2753,(R (R Z6975 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,⟨Z1391,Z4941,Z1391,Z1391⟩,⟨(R u106 Z2186 106),(R (R Z5472 u63 63) u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2979,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,Z7721,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4384,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5100,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2382,Z5693,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z227 65),Z3665,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1024,Z4686,Z1024,Z1024⟩,⟨Z1822,Z5220,Z1822,Z1822⟩,⟨(R u49 Z2590 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4012,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),Z4836,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2021 103),(R (R Z5362 u63 63) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2782,(R (R Z7095 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z554,Z4176,Z554,Z554⟩,⟨Z1412,Z4973,Z1412,Z1412⟩,⟨Z2222,Z5516,Z2222,Z2222⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7444 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,Z7830,(R u1 Z92 1)⟩,⟨Z921,Z4430,Z921,Z921⟩,⟨(R u93 Z1580 93),Z5129,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5739,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z275,Z3763,Z275,Z275⟩,⟨Z1065,(R (R Z4732 u63 63) u127 127),Z1065,Z1065⟩,⟨(R u104 Z1856 104),Z5252,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u60 Z2645 60),(R (R Z6827 u24 24) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z460,Z4060,Z460,Z460⟩,⟨Z1336,Z4872,Z1336,Z1336⟩,⟨(R u104 Z2070 104),(R (R Z5414 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2835 u127 127),Z7254,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z574,Z4232,Z574,Z574⟩,⟨(R u60 Z1428 60),Z5007,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2248 60),Z5540,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7489 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3534,Z141,Z141⟩,⟨Z960,Z4476,Z960,Z960⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5156 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z5784,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z296,Z3831,Z296,Z296⟩,⟨Z1120,Z4763,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5283,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2705 u61 61),(R (R Z6932 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u106 Z498 106),Z4102,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1359,Z4919,Z1359,Z1359⟩,⟨(R u106 Z2166 106),(R (R Z5442 u63 63) u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2895 49),Z7347,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,Z4280,Z605,Z605⟩,⟨Z1460,(R (R Z5056 u63 63) u127 127),Z1460,Z1460⟩,⟨(R u106 Z2283 106),Z5587,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R (R Z7637 u24 24) u88 88),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3357,(R (R Z7671 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R (R Z721 u77 77) u80 80),Z4361,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1500,Z5084,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z5648,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z185,Z3620,Z185,Z185⟩,⟨Z998,(R (R Z4587 u63 63) u127 127),Z998,Z998⟩,⟨(R Z1788 u39 39),Z5203,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z5871 u63 63) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z340,Z3938,Z340,Z340⟩,⟨(R Z1195 u88 88),(R (R Z4812 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5335,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2768,(R (R Z7041 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z536,Z4142,Z536,Z536⟩,⟨Z1395,Z4947,Z1395,Z1395⟩,⟨Z2197,(R (R Z5480 u63 63) u127 127),Z2197,Z2197⟩,⟨(R u106 Z2991 106),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3452,Z7735,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4400,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5106,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R (R Z5704 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1031,(R (R Z4691 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1832,Z5229,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u104 Z386 104),Z4036,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1304,Z4847,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5372 u63 63) u127 127),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2786,(R (R Z7111 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨Z558,(R (R Z4185 u63 63) u127 127),Z558,Z558⟩,⟨Z1416,(R (R Z4978 u63 63) u127 127),Z1416,Z1416⟩,⟨Z2230,Z5522,Z2230,Z2230⟩,⟨(R u60 Z3054 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,Z4446,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2496 49),(R (R Z5746 u63 63) u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z283,Z3773,Z283,Z283⟩,⟨(R u93 Z1082 93),Z4738,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1862 104),Z5259,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2651,Z6839,Z2651,Z2651⟩⟩,⟨⟨Z471,Z4066,Z471,Z471⟩,⟨Z1343,Z4896,Z1343,Z1343⟩,⟨(R u104 Z2075 104),Z5420,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7298 u16 16) u80 80),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4250 u63 63) u127 127),Z581,Z581⟩,⟨(R u60 Z1432 60),(R (R Z5020 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2252 60),Z5553,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7509 u24 24) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3566,Z159,Z159⟩,⟨Z969,(R (R Z4510 u63 63) u127 127),Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5164 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z5803,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1131,Z4770,Z1131,Z1131⟩,⟨(R Z1945 u40 40),(R (R Z5302 u63 63) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2731 u125 125),(R (R Z6936 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z502,Z4115,Z502,Z502⟩,⟨Z1370,Z4923,Z1370,Z1370⟩,⟨(R u106 Z2173 106),Z5452,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2928 113),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4308,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1464 u124 124),Z5062,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2299 45),Z5603,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R (R Z7643 u24 24) u88 88),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R (R Z7650 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4318,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1473 29),Z5069,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R (R Z5616 u63 63) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z172,Z3577,Z172,Z172⟩,⟨Z981,Z4529,Z981,Z981⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R (R Z5813 u63 63) u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z314,Z3864,Z314,Z314⟩,⟨(R Z1144 u88 88),Z4775,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z5312 u63 63) u127 127),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2744,(R (R Z6943 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,⟨Z1382,Z4931,Z1382,Z1382⟩,⟨(R u106 Z2178 106),Z5459,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u60 Z2947 60),(R (R Z7405 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3397,Z7698,(R u1 Z38 1)⟩,⟨(R (R Z747 u13 13) u16 16),(R (R Z4367 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1505 29),Z5090,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z5658,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z190,Z3641,Z190,Z190⟩,⟨Z1009,Z4608,Z1009,Z1009⟩,⟨(R u103 Z1808 103),Z5209,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3990,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1200,Z4817,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5343,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2774,(R (R Z7072 u16 16) u80 80),Z2774,Z2774⟩⟩,⟨⟨Z544,Z4152,Z544,Z544⟩,⟨Z1404,Z4961,Z1404,Z1404⟩,⟨Z2211,Z5499,Z2211,Z2211⟩,⟨(R u60 Z3003 60),(R (R Z7434 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z7777,(R u65 Z70 65)⟩,⟨Z894,Z4416,Z894,Z894⟩,⟨Z1553,Z5117,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5716 u63 63) u127 127),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z261,Z3741,Z261,Z261⟩,⟨Z1039,Z4714,Z1039,Z1039⟩,⟨(R Z1843 u40 40),Z5237,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2616 113),(R (R Z6819 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4047 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z4857,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5385,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u103 Z2816 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z563,Z4206,Z563,Z563⟩,⟨Z1421,Z4986,Z1421,Z1421⟩,⟨Z2237,Z5530,Z2237,Z2237⟩,⟨(R u60 Z3062 60),(R (R Z7468 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3512,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,Z4463,Z932,Z932⟩,⟨(R (R Z1628 u24 24) u64 64),Z5146,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z5757,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z289,Z3818,Z289,Z289⟩,⟨Z1102,Z4751,Z1102,Z1102⟩,⟨(R u45 Z1879 45),(R (R Z5267 u63 63) u127 127),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2673,Z6850,Z2673,Z2673⟩⟩,⟨⟨Z488,Z4083,Z488,Z488⟩,⟨Z1349,Z4904,Z1349,Z1349⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5429,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u104 Z2872 104),(R (R Z7320 u24 24) u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z590 u16 16),Z4258,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1444,Z5045,Z1444,Z1444⟩,⟨(R u106 Z2269 106),Z5573,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3198 128),(R (R Z7572 u24 24) u88 88),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R (R Z7656 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R (R Z694 u13 13) u16 16),Z4332,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),Z5075,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5623,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z177,Z3613,Z177,Z177⟩,⟨Z986,(R (R Z4549 u63 63) u127 127),Z986,Z986⟩,⟨(R Z1736 u42 42),(R (R Z5189 u63 63) u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2532 49),(R (R Z5856 u63 63) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3874,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1148,Z4790,Z1148,Z1148⟩,⟨(R u104 Z1961 104),Z5318,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2749,(R (R Z6971 u24 24) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z521,Z4128,Z521,Z521⟩,⟨Z1388,Z4938,Z1388,Z1388⟩,⟨(R u106 Z2183 106),Z5464,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2961 60),(R (R Z7416 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3422,Z7715,(R u1 Z42 1)⟩,⟨(R (R Z773 u77 77) u80 80),Z4378,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),Z5096,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2363 109),(R (R Z5671 u63 63) u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3651,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1017,(R (R Z4619 u63 63) u127 127),Z1017,Z1017⟩,⟨Z1818,Z5216,Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z354,Z4001,Z354,Z354⟩,⟨(R u29 Z1267 29),Z4828,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2015 103),Z5358,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2778,(R (R Z7079 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z548,Z4166,Z548,Z548⟩,⟨Z1409,Z4968,Z1409,Z1409⟩,⟨Z2217,(R (R Z5508 u63 63) u127 127),Z2217,Z2217⟩,⟨Z3045,(R (R Z7439 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7820,(R u1 Z89 1)⟩,⟨Z907,(R (R Z4420 u63 63) u127 127),Z907,Z907⟩,⟨(R u29 Z1564 29),Z5125,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5723,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3760,Z265,Z265⟩,⟨(R u29 Z1044 29),(R (R Z4720 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1850 104),Z5245,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 Z2633 60),(R (R Z6824 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4054,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z4866,Z1330,Z1330⟩,⟨(R u104 Z2067 104),Z5408,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u103 Z2823 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z568,Z4218,Z568,Z568⟩,⟨Z1425,Z4997,Z1425,Z1425⟩,⟨Z2241,Z5536,Z2241,Z2241⟩,⟨(R u60 Z3072 60),(R (R Z7476 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3530,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,(R (R Z4468 u63 63) u127 127),Z941,Z941⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5152,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z5775,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨(R Z1117 u24 24),Z4756,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5276 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2679 u124 124),Z6867,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u106 Z495 106),Z4088,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1356,Z4912,Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z5438,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u104 Z2880 104) 128),(R (R Z7341 u24 24) u88 88),(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨Z599,Z4270,Z599,Z599⟩,⟨Z1451,(R (R Z5050 u63 63) u127 127),Z1451,Z1451⟩,⟨Z2277,Z5582,Z2277,Z2277⟩,⟨(R u128 Z3305 128),Z7616,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3339,(R (R Z7668 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z718 u77 77) u80 80),Z4350,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1490 93),Z5079,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z5642 u63 63) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z182,Z3617,Z182,Z182⟩,⟨Z992,Z4575,Z992,Z992⟩,⟨(R u106 Z1756 106),Z5198,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2552 113),Z5864,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z334,Z3878,Z334,Z334⟩,⟨(R Z1169 u24 24),Z4802,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1966 104),Z5327,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2754,(R (R Z6976 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z530,Z4136,Z530,Z530⟩,⟨Z1392,Z4942,Z1392,Z1392⟩,⟨(R u106 Z2187 106),Z5475,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z2982 106),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,Z7724,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4385,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2383 45),(R (R Z5697 u63 63) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨Z1826,(R (R Z5221 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u49 Z2591 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4016,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),(R (R Z4837 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2022 103),Z5364,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2783,Z7100,Z2783,Z2783⟩⟩,⟨⟨Z555,Z4182,Z555,Z555⟩,⟨Z1413,Z4974,Z1413,Z1413⟩,⟨Z2223,Z5519,Z2223,Z2223⟩,⟨(R Z3049 u124 124),(R (R Z7446 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,Z7840,(R u1 Z99 1)⟩,⟨Z922,Z4432,Z922,Z922⟩,⟨(R u93 Z1581 93),Z5132,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 (R u104 Z2469 104) 128),Z5741,(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨(R u93 Z1070 93),Z4733,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1857 104),Z5253,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u60 Z2646 60),Z6829,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z462,Z4062,Z462,Z462⟩,⟨Z1337,Z4874,Z1337,Z1337⟩,⟨(R u104 Z2072 104),(R (R Z5417 u63 63) u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2840,(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z575,Z4234,Z575,Z575⟩,⟨(R u60 Z1429 60),(R (R Z5011 u63 63) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2249,(R (R Z5541 u63 63) u127 127),Z2249,Z2249⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7501 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3536,Z146,Z146⟩,⟨Z962,Z4477,Z962,Z962⟩,⟨Z1659,Z5159,Z1659,Z1659⟩,⟨(R u113 Z2517 113),(R (R Z5785 u63 63) u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z297,Z3832,Z297,Z297⟩,⟨(R Z1121 u24 24),Z4766,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,(R (R Z5284 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2708 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,⟨Z1360,(R (R Z4920 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u106 Z2170 106),Z5443,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2902 49),Z7351,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z606,Z4296,Z606,Z606⟩,⟨(R Z1461 u124 124),Z5057,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2293 u124 124),Z5593,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R (R Z7638 u24 24) u88 88),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3372,(R (R Z7673 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z722 u77 77),Z4363,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1501 29),Z5086,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z5649 u63 63) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z186,Z3632,Z186,Z186⟩,⟨Z999,(R (R Z4588 u63 63) u127 127),Z999,Z999⟩,⟨Z1789,Z5204,Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3976,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),Z4813,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5338,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2769,(R (R Z7056 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z539,Z4143,Z539,Z539⟩,⟨Z1396,(R (R Z4951 u63 63) u127 127),Z1396,Z1396⟩,⟨Z2198,Z5494,Z2198,Z2198⟩,⟨(R u106 Z2992 106),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,Z7736,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4402,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),Z5109,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5707 u63 63) u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z249,Z3719,Z249,Z249⟩,⟨Z1035,(R (R Z4692 u63 63) u127 127),Z1035,Z1035⟩,⟨Z1833,Z5230,Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4042,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1307,(R (R Z4848 u63 63) u127 127),Z1307,Z1307⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5376,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2787,(R (R Z7112 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z559,(R (R Z4186 u63 63) u127 127),Z559,Z559⟩,⟨(R u60 Z1417 60),Z4979,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2231,Z5523,Z2231,Z2231⟩,⟨(R u60 Z3055 60),(R (R Z7454 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z927,Z4450,Z927,Z927⟩,⟨(R u93 Z1593 93),Z5138,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z5748,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z284,Z3774,Z284,Z284⟩,⟨(R u93 Z1083 93),Z4741,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1863 104),Z5262,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2661,Z6841,Z2661,Z2661⟩⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,⟨Z1344,(R (R Z4897 u63 63) u127 127),Z1344,Z1344⟩,⟨(R u104 Z2076 104),Z5421,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7300 u16 16) u80 80),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z585,(R (R Z4251 u63 63) u127 127),Z585,Z585⟩,⟨(R u60 Z1433 60),Z5023,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 Z2259 60),Z5554,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7567 u24 24) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3569,Z160,Z160⟩,⟨Z971,(R (R Z4511 u63 63) u127 127),Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R (R Z5806 u63 63) u127 127),Z2522,Z2522⟩⟩,⟨⟨Z302,Z3858,Z302,Z302⟩,⟨Z1139,Z4771,Z1139,Z1139⟩,⟨(R Z1946 u40 40),Z5305,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2734,(R (R Z6937 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4117 u63 63) u127 127),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1374,Z4924,Z1374,Z1374⟩,⟨(R u106 Z2174 106),(R (R Z5453 u63 63) u127 127),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2934 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4310 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1465 u124 124),Z5063,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2302 45),Z5606,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 (R Z3316 u124 124) 128),(R (R Z7645 u24 24) u88 88),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38904 ok38904)
