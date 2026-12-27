import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s16138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896161322331974303790) (lf 57349) (lf 57349)) (lf 90673421238059478307651596) (lf 121510330671253) (lf 3522841)) (node (node (lf 900803498022609028) (lf 1071941932861472780) (lf 900803498022609028) (lf 900803498022609028)) (lf 101716973740181) (lf 6241820701) (lf 3539297)) (node (node (lf 1220629) (lf 891809493645049904) (lf 1220629) (lf 1220629)) (lf 4362575901) (lf 16577781959) (lf 95667712540696)) (node (lf 972861642219094152) (lf 15503777927) (lf 16443662517) (lf 8855301933377975222302))) (node (node (node (lf 4630618117) (lf 109963377180726) (lf 4630618117) (lf 4630618117)) (lf 91277957943850287122169870) (lf 119311441649815) (lf 3309863)) (node (node (lf 95118293082253) (lf 10403086356) (lf 95118293082253) (lf 95118293082253)) (lf 101717107859607) (lf 8657838169) (lf 83572547584016)) (node (node (lf 117110136316053) (lf 1071965573368102982) (lf 117110136316053) (lf 117110136316053)) (lf 4362592303) (lf 15906726091) (lf 7084261378811794538524)) (node (lf 103914386137229) (lf 128106595147973) (lf 16577650871) (lf 1474612))) (node (node (node (lf 1543577607) (lf 117661971955796) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 12691760790363645214744) (lf 3473723)) (node (node (lf 11745239183) (lf 11007123492) (lf 11745239183) (lf 11745239183)) (lf 1405158271937331224) (lf 7852597349) (lf 116557896908816)) (node (node (lf 118207768879251) (lf 140747421515796) (lf 118207768879251) (lf 118207768879251)) (lf 11806492703664705601592) (lf 1648379043718676526) (lf 98966515908636)) (node (lf 1315106069726666756) (lf 16040648847) (lf 1153056760913526968) (lf 131956428636256))) (node (node (node (lf 7305658333200028598407) (lf 1044920334828765192) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080969475564880044) (lf 1827037) (lf 3391829)) (node (node (lf 3288473613) (lf 891802896575283236) (lf 3288473613) (lf 3288473613)) (lf 516139) (lf 7449944167) (lf 116557896908816)) (node (node (lf 7896026205551489900678) (lf 9445795934007196483672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 125908377182341) (lf 141303419363561) (lf 7084324430306089467934)) (node (lf 126456052433063) (lf 16309199059) (lf 17248952545) (lf 105564659515436)))) (node (node (node (node (lf 1138821) (lf 100067638165556) (lf 1138821) (lf 1138821)) (lf 130303739076749) (lf 9003002018649834406036) (lf 3473693)) (node (node (lf 13624254603) (lf 698140415144149006) (lf 13624254603) (lf 13624254603)) (lf 101716973625493) (lf 14832803997) (lf 3342697)) (node (node (lf 46732801187861) (lf 891813891691561016) (lf 46732801187861) (lf 46732801187861)) (lf 12953559221) (lf 13282160193960349040712) (lf 7896071238244798824472)) (node (lf 972878684850651272) (lf 7047028807) (lf 2007221) (lf 109961766567966))) (node (node (node (lf 9463472261) (lf 7896107289032050409536) (lf 9463472261) (lf 9463472261)) (lf 7010555477762724118670) (lf 9076798002144061571222) (lf 3506477)) (node (node (lf 774704907278172292) (lf 828747553519894548) (lf 774704907278172292) (lf 774704907278172292)) (lf 7010591510958326464662) (lf 140752589668572) (lf 7379382255796850196496)) (node (node (lf 6641530511650192507012) (lf 1153040260453589080) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228243487) (lf 7584194605) (lf 95667980976156)) (node (lf 990895282651873428) (lf 972888033719779464) (lf 16577896633) (lf 109964048269376))) (node (node (node (lf 4764852231) (lf 85221547401228) (lf 4764852231) (lf 4764852231)) (lf 11216124826914795126800) (lf 14564384969) (lf 3440961)) (node (node (lf 11745222791) (lf 12349300792) (lf 11745222791) (lf 11745222791)) (lf 12416639157) (lf 7852564517) (lf 7084324422609508073488)) (node (node (lf 100615582834823) (lf 140747555733526) (lf 100615582834823) (lf 100615582834823)) (lf 869299194305118384) (lf 16175194287) (lf 105563585773596)) (node (lf 125905692565637) (lf 130856783528078) (lf 1153055660596461752) (lf 7379481350381815316524))) (node (node (node (lf 9740205143286557491204) (lf 698136016963354636) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12282405043) (lf 1827027) (lf 3424599)) (node (node (lf 97316510998665) (lf 1098968479434702884) (lf 97316510998665) (lf 97316510998665)) (lf 1548467) (lf 7449927751) (lf 6715317487938654404632)) (node (lf 48929945346069) (lf 125358554259588) (lf 1085498367919587504) (lf 8855211861385427648542)) (node (lf 3154485291) (lf 1089988771796639890) (lf 3219847) (lf 116559775957036)))) (node (node (node (node (lf 1204363) (lf 109963242962996) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 65426915254343) (lf 3408159)) (node (node (lf 24740957921293) (lf 792718756098211854) (lf 24740957921293) (lf 24740957921293)) (lf 9002857885867424759956) (lf 6510338079) (lf 3482023)) (node (node (lf 99516339626131) (lf 972885282054144068) (lf 99516339626131) (lf 99516339626131)) (lf 12685058221) (lf 1621357445551784008) (lf 109961363914776)) (node (lf 1286299) (lf 7047028805) (lf 16443547861) (lf 98967589650476))) (node (node (node (lf 10000375941) (lf 116561118134336) (lf 10000375941) (lf 10000375941)) (lf 8781505959783715618958) (lf 1777753) (lf 3244337)) (node (node (lf 9961448974183116652550) (lf 1071941933398343700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 9076653869361651826838) (lf 1892581) (lf 6346382602065745772560)) (node (node (lf 7822230220957683957892) (lf 76974940848136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819292335) (lf 16175177957) (lf 6641602571436743295004)) (node (lf 10551960982613777399830) (lf 1925323) (lf 16577798329) (lf 117661166649416))) (node (node (node (lf 11208302727) (lf 698139315229851656) (lf 11208302727) (lf 11208302727)) (lf 132503030849709) (lf 14564368537) (lf 3547567)) (node (node (lf 9346855575561) (lf 15570526312) (lf 9346855575561) (lf 9346855575561)) (lf 106115288703129) (lf 15638241445) (lf 8855220860888101011472)) (node (node (lf 118208171532435) (lf 118759604551736) (lf 118208171532435) (lf 118208171532435)) (lf 1153027620231119024) (lf 1974385) (lf 117658213859356)) (node (lf 125356406513796) (lf 925769) (lf 140753327849660) (lf 7084360466799689891884))) (node (node (node (lf 110510650499207) (lf 738675560435449868) (lf 110510650499207) (lf 110510650499207)) (lf 16308953267) (lf 1728667) (lf 3440987)) (node (node (lf 96766755192972) (lf 882796796832153638) (lf 96766755192972) (lf 96766755192972)) (lf 1564843) (lf 6912794663) (lf 86871619387416)) (node (lf 31337759285257) (lf 12027736550504451858438) (lf 16577896691) (lf 7084360459103108497438)) (node (lf 11745452171) (lf 64327403610133) (lf 3178761) (lf 98967723868206)))) (node (node (node (node (lf 1409359877) (lf 7822284278442500816950) (lf 1409359877) (lf 1409359877)) (lf 61026184060967) (lf 103367511432038939215151174) (lf 3227941)) (node (node (lf 86321394720907) (lf 1044920335231418382) (lf 86321394720907) (lf 86321394720907)) (lf 31339772698647) (lf 14967038111) (lf 3219847)) (node (node (lf 99516339658901) (lf 1107993270875504708) (lf 99516339658901) (lf 99516339658901)) (lf 1548461) (lf 15638241481) (lf 117657945423896)) (node (lf 1286173) (lf 7047159881) (lf 16577880279) (lf 1409068))) (node (node (node (lf 13221666949) (lf 8855392028460266979400) (lf 13221666949) (lf 13221666949)) (lf 62125695688749) (lf 53332287348761) (lf 3424567)) (node (node (lf 96216999387271) (lf 882790749182656534) (lf 96216999387271) (lf 96216999387271)) (lf 31339772813337) (lf 1990887) (lf 94567664025616)) (node (node (lf 47830836387863) (lf 96766418878476) (lf 47830836387863) (lf 47830836387863)) (lf 1581121) (lf 1080994218402152620) (lf 94568469331996)) (node (lf 999903581552459926) (lf 565261) (lf 16443449529) (lf 117661971955796))) (node (node (node (lf 13355835527) (lf 828747552714588168) (lf 13355835527) (lf 13355835527)) (lf 106114751766673) (lf 761939) (lf 3211591)) (node (node (lf 1140973577) (lf 747687708499165220) (lf 1140973577) (lf 1140973577)) (lf 864792845495992472) (lf 16443547845) (lf 8855301925681393827856)) (node (node (lf 6715326495144419672198) (lf 127557845188696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11953940565910847266820) (lf 7584161841) (lf 105563719991326)) (node (lf 1324114369164140550) (lf 7584096273) (lf 2105585) (lf 7896026213243641315372))) (node (node (node (lf 110511187435657) (lf 882790748511567884) (lf 110511187435657) (lf 110511187435657)) (lf 64325255864357) (lf 6510321749) (lf 3408225)) (node (node (lf 10134659219) (lf 1071947981182058534) (lf 10134659219) (lf 10134659219)) (lf 1400987) (lf 15638257831) (lf 6715389545532692463640)) (node (lf 10330573028832560988180) (lf 127008023060679) (lf 1108019665060905138) (lf 7379517371482252951582)) (node (lf 26941055082509) (lf 102762974708232082422267924) (lf 3293449) (lf 8855301942174068244526))))) (node (node (node (node (node (lf 90117) (lf 116559910174766) (lf 90117) (lf 90117)) (lf 90673421238059478307602444) (lf 134704470204565) (lf 3375389)) (node (node (lf 1006739467) (lf 1098963530625744908) (lf 1006739467) (lf 1006739467)) (lf 134702322573461) (lf 761885) (lf 3178857)) (node (node (lf 29139004497941) (lf 1044931880975925296) (lf 29139004497941) (lf 29139004497941)) (lf 4094074925) (lf 16577781927) (lf 7379508360984463310872)) (node (lf 972878684850667668) (lf 1035945575462789254) (lf 16443662549) (lf 105563719991326))) (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 97318524510351) (lf 135804116066455) (lf 3375405)) (node (node (lf 702640716170477700) (lf 9933119508) (lf 702640716170477700) (lf 702640716170477700)) (lf 135802102669479) (lf 12987084341976450695256) (lf 6346364587667236257808)) (node (node (lf 99516339626117) (lf 1098987171132375110) (lf 99516339626117) (lf 99516339626117)) (lf 4362592287) (lf 15906726059) (lf 7822131141761518780444)) (node (lf 121506572181645) (lf 128107668906183) (lf 1112522164304265398) (lf 109963377180726))) (node (node (node (lf 2617319431) (lf 131955623329876) (lf 2617319431) (lf 2617319431)) (lf 62126769446957) (lf 12691792317210304249880) (lf 3350935)) (node (node (lf 10671480971) (lf 11141341222) (lf 10671480971) (lf 10671480971)) (lf 1405158271937314840) (lf 7047258181) (lf 131951059927056)) (node (node (lf 87421443301511) (lf 7969876226739257507860) (lf 87421443301511) (lf 87421443301511)) (lf 11806492703664705601584) (lf 16175194347) (lf 100066027552796)) (node (lf 1315106070263537668) (lf 130856783528134) (lf 1153056760913395896) (lf 1835104))) (node (node (node (lf 1122313) (lf 1071941932593037320) (lf 1122313) (lf 1122313)) (lf 1080961229026328720) (lf 1810643) (lf 3424597)) (node (node (lf 3288473609) (lf 972867689868099620) (lf 3288473609) (lf 3288473609)) (lf 417835) (lf 7986815079) (lf 8855401004873196158992)) (node (node (lf 1253401) (lf 9445831973799331790956) (lf 1253401) (lf 1253401)) (lf 125358554284229) (lf 132507057856689) (lf 7379472335485979164702)) (node (lf 126455515504774) (lf 14295916691) (lf 17248952513) (lf 8855337969871575646252)))) (node (node (node (node (lf 1204357) (lf 7822284277342989189172) (lf 1204357) (lf 1204357)) (lf 6936768500368374268044) (lf 9002984002601856041108) (lf 3490077)) (node (node (lf 7453250302387237781643) (lf 10403037198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702591025301) (lf 1810589) (lf 3162479)) (node (node (lf 86321931657363) (lf 972878684984377400) (lf 86321931657363) (lf 86321931657363)) (lf 12953559213) (lf 13282160193960349040712) (lf 105563317338136)) (node (lf 1269787) (lf 4899528713) (lf 16443547861) (lf 116558836432926))) (node (node (node (lf 10000343173) (lf 8855337980866691924032) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715651750) (lf 9076770979996205891734) (lf 3457327)) (node (node (lf 774704907479523460) (lf 882790749048438804) (lf 774704907479523460) (lf 774704907479523460)) (lf 9076653869361651925158) (lf 843877) (lf 83572547584016)) (node (node (lf 7822122132367603810436) (lf 1071984265065775208) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953575607) (lf 16175177963) (lf 109961632350236)) (node (lf 990895282651873420) (lf 1044945627757707400) (lf 17249001705) (lf 117660629778496))) (node (node (node (lf 4765048839) (lf 96767426125872) (lf 4765048839) (lf 4765048839)) (lf 11216124835161333661712) (lf 119311441666201) (lf 3473729)) (node (node (lf 11745353871) (lf 13154607172) (lf 11745353871) (lf 11745353871)) (lf 106115288719513) (lf 6778560549) (lf 8855211853688846254096)) (node (node (lf 118207768879239) (lf 118758396592166) (lf 118207768879239) (lf 118207768879239)) (lf 9445602264933595545776) (lf 16040943791) (lf 7822320292945868685340)) (node (lf 98967590576260) (lf 130856783495310) (lf 140753864851676) (lf 7822203208151649861676))) (node (node (node (lf 9740205143287027277830) (lf 698139315498287116) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12148170899) (lf 1827019) (lf 3490135)) (node (node (lf 792713258540826760) (lf 1107975678689460260) (lf 792713258540826760) (lf 792713258540826760)) (lf 1548459) (lf 7449927719) (lf 7379400274593406222360)) (node (lf 31337759301641) (lf 1630279) (lf 1153054011731837104) (lf 94568603549726)) (node (lf 11745468587) (lf 1744981) (lf 3326211) (lf 8855401020266358947884)))) (node (node (node (node (lf 80273610948740) (lf 116560312827956) (lf 80273610948740) (lf 80273610948740)) (lf 8707709976289488437388) (lf 48934106488855) (lf 3440927)) (node (node (lf 1946296333) (lf 882790748645785614) (lf 1946296333) (lf 1946296333)) (lf 9002839869819446395028) (lf 6376054815) (lf 3252619)) (node (node (lf 117108525670547) (lf 1044942876092203076) (lf 117108525670547) (lf 117108525670547)) (lf 12685058205) (lf 16175145191) (lf 7896161310237346398232)) (node (lf 1302683) (lf 4899512329) (lf 16443547829) (lf 109962706092076))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 53332287348821) (lf 3391797)) (node (node (lf 87420906365067) (lf 10403102742) (lf 87420906365067) (lf 87420906365067)) (lf 9076653868811560468630) (lf 1925349) (lf 8855139796094808195088)) (node (node (lf 7822230220957885309060) (lf 96766150443016) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819292319) (lf 132507057823917) (lf 6715389547731715719196)) (node (lf 10551960982613777399822) (lf 1663115) (lf 17248985321) (lf 123158724870216))) (node (node (node (lf 13355786375) (lf 10402988040) (lf 13355786375) (lf 13355786375)) (lf 106114751783057) (lf 15101272265) (lf 3195205)) (node (node (lf 26939175854093) (lf 15838961772) (lf 26939175854093) (lf 26939175854093)) (lf 12953526453) (lf 16443613413) (lf 95667175669776)) (node (node (lf 100615985488007) (lf 140749837434936) (lf 100615985488007) (lf 100615985488007)) (lf 1153027620096901296) (lf 7584211049) (lf 131951865233436)) (node (lf 1368103) (lf 925793) (lf 134156258083004) (lf 7379508371979579588652))) (node (node (node (lf 110511187370119) (lf 747682759690207244) (lf 110511187370119) (lf 110511187370119)) (lf 1089971177462849682) (lf 1663131) (lf 3539291)) (node (node (lf 96766755192968) (lf 891803996086911014) (lf 96766755192968) (lf 96766755192968)) (lf 1564827) (lf 16040927463) (lf 100065759117336)) (node (lf 48929945329673) (lf 14430052551) (lf 16443662547) (lf 7379508364282998194206)) (node (lf 15772016811) (lf 64327135043605) (lf 3211529) (lf 7379517380278345973806)))) (node (node (node (node (lf 2483101701) (lf 8855301946572114755638) (lf 2483101701) (lf 2483101701)) (lf 61026184060943) (lf 103366625961301253300994070) (lf 3309861)) (node (node (lf 95117487743115) (lf 1071941932995690510) (lf 95117487743115) (lf 95117487743115)) (lf 65424633159703) (lf 1826975) (lf 3416479)) (node (node (lf 117108525703317) (lf 1153029267149291588) (lf 117108525703317) (lf 117108525703317)) (lf 1548445) (lf 16175145161) (lf 8855446045267516456984)) (node (lf 10478164998020038606868) (lf 5973286921) (lf 16577880247) (lf 131953073193006))) (node (node (node (lf 13221798021) (lf 116561655005256) (lf 13221798021) (lf 13221798021)) (lf 35737416622097) (lf 53332287332425) (lf 3277113)) (node (node (lf 9731956871) (lf 891797948437413910) (lf 9731956871) (lf 9731956871)) (lf 35737953558553) (lf 1990891) (lf 95667175669776)) (node (node (lf 47832447000599) (lf 140746884644876) (lf 47832447000599) (lf 47832447000599)) (lf 70922862534705) (lf 1648379043718709350) (lf 95667980976156)) (node (lf 999903581552459918) (lf 892941) (lf 17248887001) (lf 131955623329876))) (node (node (node (lf 11208417415) (lf 882790748243132424) (lf 11208417415) (lf 11208417415)) (lf 132504104607917) (lf 1007711) (lf 3227975)) (node (node (lf 3288473615) (lf 792723704772952100) (lf 3288473615) (lf 3288473615)) (lf 516157) (lf 16443547813) (lf 105562780467216)) (node (node (lf 7895918115861830975622) (lf 140751984918616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 125908377215173) (lf 8657969201) (lf 1294366)) (node (lf 100617059360903) (lf 1513271053890682896) (lf 2105569) (lf 100067101294636))) (node (node (node (lf 684626317392527492) (lf 891797947766325260) (lf 684626317392527492) (lf 684626317392527492)) (lf 64324987297813) (lf 794717) (lf 3440993)) (node (node (lf 12013707411) (lf 1098969578946330662) (lf 12013707411) (lf 12013707411)) (lf 855787295240175770) (lf 16577847527) (lf 7379472332187444281368)) (node (lf 10330573028832560971784) (lf 118210990497927) (lf 2007157) (lf 100066161770526)) (node (lf 90671650296583557193433100) (lf 102762974726248130400518164) (lf 3326217) (lf 105564793733166))))) (node (node (node (node (node (lf 1161938600137375748) (lf 117659421818926) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 130303739125901) (lf 9003002018649834406084) (lf 3391773)) (node (node (lf 9597722763) (lf 1107970729880502284) (lf 9597722763) (lf 9597722763)) (lf 103916265447589) (lf 1843421) (lf 3211625)) (node (node (lf 46731190542357) (lf 1071953478740197424) (lf 46731190542357) (lf 46731190542357)) (lf 4094074909) (lf 15503777959) (lf 98966247473176)) (node (lf 7969822186296669536392) (lf 1646665) (lf 2007269) (lf 7822320294045380313118))) (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 105015240155279) (lf 9076798002144061571270) (lf 3391789)) (node (node (lf 774698310208405636) (lf 738675560972320788) (lf 774698310208405636) (lf 774698310208405636)) (lf 100617327796375) (lf 1153045214564942040) (lf 6420151563962208682000)) (node (node (lf 117108525670533) (lf 1107994370387132486) (lf 117108525670533) (lf 117108525670533)) (lf 4228309039) (lf 1071986469458493610) (lf 86871887822876)) (node (lf 846763051944411276) (lf 128107668906181) (lf 17249001717) (lf 131953610063926))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 62125695672337) (lf 14564384981) (lf 3375425)) (node (node (lf 11745222795) (lf 11812429872) (lf 11745222795) (lf 11745222795)) (lf 106115288719541) (lf 7047258149) (lf 1179664)) (node (node (lf 100615985504407) (lf 9445705824631253565460) (lf 100615985504407) (lf 100615985504407)) (lf 11806492703664705568816) (lf 16175194343) (lf 7822284264148849655836)) (node (lf 99517413499013) (lf 122059348295822) (lf 1108019664322756792) (lf 1966192))) (node (node (node (lf 9739988966106397196292) (lf 1098963530357309448) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8855301943827497320592) (lf 1810635) (lf 3539285)) (node (node (lf 79724190736521) (lf 1044925283906158628) (lf 79724190736521) (lf 79724190736521)) (lf 94905178124558540946620442) (lf 7047274567) (lf 117657408552976)) (node (lf 13745439023113) (lf 125357748953220) (lf 141303419347121) (lf 7822194193255813709854)) (node (lf 126456052375686) (lf 16309215443) (lf 3187075) (lf 109962706092076)))) (node (node (node (node (lf 1138823) (lf 105565196386356) (lf 1138823) (lf 1138823)) (lf 8707709976289488486564) (lf 9003002018649834291348) (lf 3522845)) (node (node (lf 1155085) (lf 738675560569667598) (lf 1155085) (lf 1155085)) (lf 6936804533563976614036) (lf 1826911) (lf 3285391)) (node (node (lf 99516071190675) (lf 1071957876786708536) (lf 99516071190675) (lf 99516071190675)) (lf 12953559197) (lf 1621353597059760200) (lf 7822320290746845429784)) (node (lf 237595) (lf 57729259986953) (lf 16443547829) (lf 117658348077086))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 8781442908838841073806) (lf 9076798002144061472918) (lf 3178801)) (node (node (lf 1171471) (lf 891797948303196180) (lf 1171471) (lf 1171471)) (lf 9076653869361651925142) (lf 876645) (lf 5829873768000938803216)) (node (node (lf 7822230220957885309074) (lf 1108016360619688046) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953575599) (lf 132507057873069) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 1044953874296258696) (lf 17249001657) (lf 1572928))) (node (node (node (lf 9597689991) (lf 698134917183275016) (lf 9597689991) (lf 9597689991)) (lf 106114751783085) (lf 14564384921) (lf 3506497)) (node (node (lf 6420178585566483398790) (lf 13288824902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12953526455) (lf 15906709733) (lf 94567664025616)) (node (node (lf 118209782161559) (lf 118759067680816) (lf 118209782161559) (lf 118209782161559)) (lf 1153027620231151800) (lf 16040911023) (lf 109961632350236)) (node (lf 125356406571173) (lf 1071978770662473870) (lf 140753864851644) (lf 8855220876281263800364))) (node (node (node (lf 9740205143287027277828) (lf 698140415009931276) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 16308936883) (lf 1826971) (lf 3277145)) (node (node (lf 79724123619464) (lf 1153011674963247140) (lf 79724123619464) (lf 79724123619464)) (lf 1548443) (lf 7986798663) (lf 85772107743256)) (node (lf 48929945346057) (lf 1468229559387750471) (lf 1153054011731804336) (lf 7084333437505344225310)) (node (lf 11611234443) (lf 64327403610181) (lf 3514795) (lf 117659287601196)))) (node (node (node (node (lf 1089541) (lf 117659824472116) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 65426915254295) (lf 3178789)) (node (node (lf 3020038157) (lf 891797947900542990) (lf 3020038157) (lf 3020038157)) (lf 9002857885867424645268) (lf 1843423) (lf 3449251)) (node (node (lf 117110136283283) (lf 1071964473856475204) (lf 117110136283283) (lf 117110136283283)) (lf 1548469) (lf 132506789404873) (lf 8855392002071987912728)) (node (lf 1269907) (lf 57730333745221) (lf 16443416757) (lf 116559775957036))) (node (node (node (lf 13221601413) (lf 8855446067257749012544) (lf 13221601413) (lf 13221601413)) (lf 35737416622125) (lf 48934106603545) (lf 3522869)) (node (node (lf 9731956875) (lf 738675561106538518) (lf 9731956875) (lf 9731956875)) (lf 1515577) (lf 1990885) (lf 85771570872336)) (node (node (lf 1237015) (lf 140746616209416) (lf 1237015) (lf 1237015)) (lf 12819226783) (lf 16175177901) (lf 7379472334386467536924)) (node (lf 855771350710796430) (lf 614469) (lf 16443580633) (lf 131954818023496))) (node (node (node (lf 10134610055) (lf 738675560167014408) (lf 10134610055) (lf 10134610055)) (lf 132504104607919) (lf 14564270233) (lf 3342661)) (node (node (lf 1140973581) (lf 15973179502) (lf 1140973581) (lf 1140973581)) (lf 12416622745) (lf 15906676933) (lf 98965710602256)) (node (node (lf 118208171532423) (lf 140750642741316) (lf 118208171532423) (lf 118208171532423)) (lf 1613893) (lf 62129856913457) (lf 95668115193886)) (node (lf 1324087980348203014) (lf 794641) (lf 2105473) (lf 8855247897879028072492))) (node (node (node (lf 84122371432581) (lf 792718755963994124) (lf 84122371432581) (lf 84122371432581)) (lf 1482805) (lf 999920077649821850) (lf 3318163)) (node (node (lf 96766755176584) (lf 972868789379727398) (lf 96766755176584) (lf 96766755176584)) (lf 1466539) (lf 16577798375) (lf 116558433779736)) (node (lf 48932092846101) (lf 15503794375) (lf 16443662515) (lf 7822230222052832739358)) (node (lf 1053937981860438154) (lf 102762089264516544363790356) (lf 3227913) (lf 7896026214343152943150)))) (node (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 25841409253391) (lf 103367511432038939215052822) (lf 3162407)) (node (node (lf 86321394720901) (lf 1107970730014720014) (lf 86321394720901) (lf 86321394720901)) (lf 93694038668630720082395158) (lf 1843297) (lf 3383707)) (node (node (lf 99516071190661) (lf 972886381565771846) (lf 99516071190661) (lf 99516071190661)) (lf 1564735) (lf 1080992019110461640) (lf 131951596797976)) (node (lf 10478164998020038606860) (lf 7047028745) (lf 16577781975) (lf 1425454))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 62126769446959) (lf 53332287332377) (lf 3359035)) (node (node (lf 96217938927759) (lf 1071941933532561430) (lf 96217938927759) (lf 96217938927759)) (lf 35737953542169) (lf 133056612319460) (lf 98965710602256)) (node (node (lf 47832447049751) (lf 7969876222341210996748) (lf 47832447049751) (lf 47832447049751)) (lf 11806208975238779568176) (lf 13503521126143666995246) (lf 7379508363183486566428)) (node (lf 8191210140077751713934) (lf 13624729743) (lf 15638143161) (lf 1736788))) (node (node (node (lf 13355901063) (lf 891797947497889800) (lf 13355901063) (lf 13355901063)) (lf 132503030833297) (lf 778267) (lf 3293511)) (node (node (lf 26939175837705) (lf 828752501791981604) (lf 26939175837705) (lf 26939175837705)) (lf 499763) (lf 15369543845) (lf 109960827043856)) (node (node (lf 7896026205551489900690) (lf 140753863966836) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 117111478853765) (lf 132507192107241) (lf 6641602572536254922782)) (node (lf 127005875364007) (lf 5839167571) (lf 2105537) (lf 7822284272944942678060))) (node (node (node (lf 900803497552822404) (lf 972862741059141644) (lf 900803497552822404) (lf 900803497552822404)) (lf 93091568025198314593337364) (lf 6510321693) (lf 3490145)) (node (node (lf 14161207443) (lf 1107976778201088038) (lf 14161207443) (lf 14161207443)) (lf 4362575925) (lf 16040911047) (lf 94568200896536)) (node (lf 84122774184073) (lf 15503909063) (lf 2007283) (lf 7822284265248361283614)) (node (lf 90673421238059478307651620) (lf 117112149942421) (lf 3244303) (lf 7896107279136445759534))))) (node (node (node (node (node (lf 1106053) (lf 131953073193006) (lf 1106053) (lf 1106053)) (lf 130304007577765) (lf 8117540287063797563540) (lf 3440925)) (node (node (lf 11476770955) (lf 1153006726154289164) (lf 11476770955) (lf 11476770955)) (lf 103916265447573) (lf 1810645) (lf 3309929)) (node (node (lf 46732801155093) (lf 882806692436803640) (lf 46732801155093) (lf 46732801155093)) (lf 4094009373) (lf 9076870068535266164902) (lf 100065759117336)) (node (lf 972878684850667656) (lf 40136939708425) (lf 2007253) (lf 7896107270340352737310))) (node (node (node (lf 4630814725) (lf 131953610063926) (lf 4630814725) (lf 4630814725)) (lf 131403384938639) (lf 8191327264458147414166) (lf 3457325)) (node (node (lf 774704907479523466) (lf 747682760227078164) (lf 774704907479523466) (lf 774704907479523466)) (lf 135801968320663) (lf 1153045214564942040) (lf 6641512492847125954576)) (node (node (lf 117110136348821) (lf 1071975468972752984) (lf 117110136348821) (lf 117110136348821)) (lf 4228309023) (lf 1941613) (lf 94568469331996)) (node (lf 990878240020267148) (lf 1044953874296258756) (lf 16577896681) (lf 1490998))) (node (node (node (lf 2617368583) (lf 131955757547606) (lf 2617368583) (lf 2617368583)) (lf 62126769446929) (lf 119311441764505) (lf 3408193)) (node (node (lf 10671480967) (lf 11812167728) (lf 10671480967) (lf 10671480967)) (lf 101717107974297) (lf 7852564549) (lf 6420241635954756255760)) (node (node (lf 118208171548823) (lf 118757322850326) (lf 118208171548823) (lf 118208171548823)) (lf 11806492703664571351088) (lf 132507192058031) (lf 8855301932278463594524)) (node (lf 125906229502117) (lf 130855441318030) (lf 1153056760108089528) (lf 7084333445201925619756))) (node (node (node (lf 9740205138888510980100) (lf 1107970729612066824) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691421747) (lf 1810587) (lf 3359063)) (node (node (lf 97316511015049) (lf 1071946881670430756) (lf 97316511015049) (lf 97316511015049)) (lf 1564861) (lf 7047274535) (lf 131951059927056)) (node (lf 31337759301653) (lf 1026937276696404100) (lf 1153054011731837160) (lf 7895981169550786134046)) (node (lf 1035927981531652230) (lf 14430134419) (lf 3195139) (lf 8855392013067104190508)))) (node (node (node (node (lf 1204359) (lf 7822320306140008218676) (lf 1204359) (lf 1204359)) (lf 8707655931444491223180) (lf 1761367) (lf 3359007)) (node (node (lf 24740957888523) (lf 747682759824424974) (lf 24740957888523) (lf 24740957888523)) (lf 9002857885867424759972) (lf 6510338135) (lf 3342703)) (node (node (lf 117108257235091) (lf 891820488761327684) (lf 117108257235091) (lf 117108257235091)) (lf 1581245) (lf 1621357445551800392) (lf 8855337958876459368472)) (node (lf 253979) (lf 5973286981) (lf 16443416757) (lf 131951999451166))) (node (node (node (lf 13221568645) (lf 8265096213702441074752) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715651726) (lf 9076798001593970114710) (lf 3211569)) (node (node (lf 25840603766799) (lf 972862741596012564) (lf 25840603766799) (lf 25840603766799)) (lf 9076626847213796245654) (lf 876647) (lf 85771570872336)) (node (node (lf 7822230218758660702340) (lf 1153052356893474926) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953575583) (lf 15906726061) (lf 1277980)) (node (lf 10551960965571011592206) (lf 1044953874296242312) (lf 16577798361) (lf 116561655005256))) (node (node (node (lf 10134560903) (lf 698136016694919176) (lf 10134560903) (lf 10134560903)) (lf 97318524526737) (lf 14564368585) (lf 3522881)) (node (node (lf 1187857) (lf 14496784472) (lf 1187857) (lf 1187857)) (lf 12416639129) (lf 15638241477) (lf 7084333429808762830864)) (node (node (lf 100615985488019) (lf 134152230699056) (lf 100615985488019) (lf 100615985488019)) (lf 1153027620231151792) (lf 1080995317913796782) (lf 116558702215196)) (node (lf 125355869642884) (lf 794697) (lf 140753864720572) (lf 95669054717996))) (node (node (node (lf 84122371432583) (lf 10403020812) (lf 84122371432583) (lf 84122371432583)) (lf 12282388627) (lf 1728715) (lf 3359067)) (node (node (lf 792713258540826760) (lf 792724804284579878) (lf 792713258540826760) (lf 792713258540826760)) (lf 1564851) (lf 7986798631) (lf 86871619387416)) (node (lf 48932092846103) (lf 1468229558448218118) (lf 1153054011597586608) (lf 95668115193886)) (node (lf 15772000427) (lf 48933972254741) (lf 3547567) (lf 131952938975276)))) (node (node (node (node (lf 872488965) (lf 131953475846196) (lf 872488965) (lf 872488965)) (lf 26941189316623) (lf 65426780905495) (lf 3195173)) (node (node (lf 3020136461) (lf 972862741193359374) (lf 3020136461) (lf 3020136461)) (lf 1499191) (lf 1827031) (lf 3187075)) (node (node (lf 86321931657349) (lf 1098986071620747332) (lf 86321931657349) (lf 86321931657349)) (lf 12684992669) (lf 16175145189) (lf 116558433779736)) (node (lf 1269899) (lf 48933166948361) (lf 2023543) (lf 131952938975276))) (node (node (node (lf 11074183301) (lf 131954281152576) (lf 11074183301) (lf 11074183301)) (lf 26941189365777) (lf 53332287348809) (lf 3359031)) (node (node (lf 87420906365063) (lf 747682760361295894) (lf 87420906365063) (lf 87420906365063)) (lf 35737953558581) (lf 1925351) (lf 86871082516496)) (node (node (lf 30238650343447) (lf 82472767504396) (lf 30238650343447) (lf 30238650343447)) (lf 864796144030826654) (lf 15906676909) (lf 8855211860285916020764)) (node (lf 999886538786652302) (lf 892997) (lf 16443580601) (lf 1638472))) (node (node (node (lf 11208351879) (lf 747682759421771784) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 8265118743802991411352) (lf 3162439)) (node (node (lf 26939175854089) (lf 16510050422) (lf 26939175854089) (lf 26939175854089)) (lf 12953526425) (lf 15906676901) (lf 100065222246416)) (node (node (lf 118209782210711) (lf 118760544075846) (lf 118209782210711) (lf 118209782210711)) (lf 5704851525) (lf 7584210993) (lf 100066161770526)) (node (lf 1324114368627269638) (lf 7583899665) (lf 70926084087873) (lf 98967589650476))) (node (node (node (lf 110511187370117) (lf 828747552983023628) (lf 110511187370117) (lf 110511187370117)) (lf 31339638464533) (lf 1810525) (lf 3375457)) (node (node (lf 1543675923) (lf 1044926383417786406) (lf 1543675923) (lf 1543675923)) (lf 1466523) (lf 15638257863) (lf 1245208)) (node (lf 48932092846089) (lf 13490512007) (lf 16577880243) (lf 98966650126366)) (node (lf 1417261) (lf 102762974726248130400632852) (lf 3260681) (lf 100067235512366)))) (node (node (node (node (lf 2483134469) (lf 7896107283534492270646) (lf 2483134469) (lf 2483134469)) (lf 34637770711055) (lf 135804250415303) (lf 3227943)) (node (node (lf 95117487743109) (lf 698140415546802196) (lf 95117487743109) (lf 95117487743109)) (lf 93696104730989123407855638) (lf 8657838175) (lf 5756068777307456864272)) (node (node (lf 117108257235077) (lf 1044943975603830854) (lf 117108257235077) (lf 117108257235077)) (lf 4362592311) (lf 16040960235) (lf 6346391615862070296604)) (node (lf 85837127663780156267462668) (lf 119310502125765) (lf 16577781943) (lf 131953475846196))) (node (node (node (lf 1006706695) (lf 131954818023496) (lf 1006706695) (lf 1006706695)) (lf 62125695688721) (lf 53332287234073) (lf 3391803)) (node (node (lf 10671497359) (lf 1098963531296833558) (lf 10671497359) (lf 10671497359)) (lf 1405154423445291032) (lf 1876069) (lf 109960827043856)) (node (node (lf 87421443301523) (lf 9445705820233207054348) (lf 87421443301523) (lf 87421443301523)) (lf 96718788228421268288241712) (lf 1648379043718709294) (lf 8855247889082935050268)) (node (lf 1351717) (lf 14966907023) (lf 1153056760913527000) (lf 1753174))) (node (node (node (lf 13356032135) (lf 972862740790706184) (lf 13356032135) (lf 13356032135)) (lf 132504104607889) (lf 104576584825608356753915930) (lf 3244369)) (node (node (lf 1140957193) (lf 882795697320525860) (lf 1140957193) (lf 1140957193)) (lf 499755) (lf 9003074085041038983332) (lf 8855391997673941401616)) (node (node (lf 7896026202252887867526) (lf 9445795923012080205892) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 125907571875973) (lf 141303419363565) (lf 6715389548831227346974)) (node (lf 100067236438150) (lf 14430150867) (lf 17248952513) (lf 8855301941074556616748))) (node (node (node (lf 900803498022609030) (lf 1044920335097200652) (lf 900803498022609030) (lf 900803498022609030)) (lf 101716973740197) (lf 761941) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 882802294390292528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575917) (lf 16040911015) (lf 7379481339386699038744)) (node (lf 101715094462613) (lf 14430036103) (lf 16443662549) (lf 7896071241543333707806)) (node (lf 90673421184014633310388236) (lf 119311307415701) (lf 3424537) (lf 109962840309806))))))
set_option maxRecDepth 524288 in
private def p16138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70a4ffc4db03a127f61348331055927ee090896e93f3050407f49f789a2073a4fac66d0d0a142a4f9c6870a1d26e61ef89b893e313e426881e503c607444bc81ce8cbf08d4351452389ba073a102c5050182078a058c2270cbd021e17d82050a46021a024c04913ba086c058481f83e612f2234c46908de0f22201c46d08e60f120fac40306d1021e04381f48f0f0cbc1a747798c0a25a2288c2eb0355011e023855912e6144208ac11501fd131e26383588d071a0c3c38137103d1a0e09d81390ef11446341850f8a2212ac28749eb91c211d24f1c49b036d2616266855d0a39011e02389e28d3b139c0eb469b8986142a349c4fd07050d9626a83648ce711a423783c48cdf0264009465f89fe078a328c5050705190e2738984882301344f54401807e278a1d2c043082106ce02583a4833706340cd418f831e06ca0cec18d0339067e0c6819e8363063c0d841af831e06ba1cac39508011836328860c8c03194430040058c8600122fdc6430bf517ae34d85ea8c7f1a7431f46378d3a18da320c6930cbd117e339845e8c7f19bc22f42e58c820b922f5c63f05c900162f580048d2f064434b49dd809227721a4c32d069103fe0ca80fe834b06440d241a78322069a0d6c191035906de0c981b6837b064c0de41b5832606d24c8c05b13210f2e28083ca9317017c4c549ef827e004a29ec0b3002504ae1ca812a842712b429e420f841e0bac10949ed88ca0f222b4c5490ad127ae073807a8803009420049e9805e0e9a4d3c46108ca0f12143c4d5050d25e61988978934b267c10c89a4930b08642aa89a68257009409589850801264615389908cc311bc21745738d361982200c4c30bf10fa64bd833c81fb15cc23a80fd07d10ff620083fc81a3034403349e789ca0dba34ac01902e601a2338c0c5002519a620c845f0cd21a5433849e5854205824f1c4e70821261e26184e10aaa142a151c50305451a262fd86890a15196e34485fa8c7b26a4032441780ba105a1dfc3bf08e90f2e02e842307050f1e1e3846b0795187630e824886cf133c1ff83668bfb1a7431e82e4881b133428f855d0a710abe2d082ae8817102c231840c816302c42fe865a8d2f12240d3467588de11ac212461d8d2e1872143c03506c90a06143828105f51976145812c882f13dc1d18986874b0a6c20b83a50cea19724f0c4cd006a277e1d08364933713d41d1899a93bb13a41b749db8956195a4ecc3a10a39275e29284bc80db0044054406b80d6000403642a3854607924eac4f10cad274e3028610939f07cc17d4525876214924d5c1a102610d9e01c8366874b13c40ec4367874a0d9a276c16b053226ac0354411842e075a053c031014d0dc6276841106e119d633a86208a1319744e7850893a312ec2a749cf8cea1a1a4e6c21903ad10b626383ed06b110ae21584690859272e1ef8428939315c426c84bc8bf30fbc1ac441789da105c1b842b18cea17e2157c2af05de0ac22fec6930bf9261e2108382852b002c003815885270a5417482928d23125c1b9842482c3017c4c3415d892a12a2007c161001e0572094c323092217a207cc0f90251189e3488626938f139428643fd87fa11d24e2c51f0a9d270e061801293830cc415444b3896212cc2a746898c861a222f2c5e50d0526fe07c812e937b049c14849bb810a03324dcc49708e926ce04280a48227044c4d949b788c211941e146398d2a18e24dac4d906d212242018346936712241a341bb866a06ea0d5c191035526c60cb819101450f861f08578934707b40094657808a268a2f2c5e50cae0dba4d7c26905f526b627f84bc935707644d4c9730be11a6603386178c2e1a642f946318d2618c24d3c50b134b075c4b986828d2f1a5c31649a386de019c32b86970be1198e34a8662867f0c8419f46158c2a25d634b86568ae715cc23a402384ee131401181c28257130c1ca850c815716542e740a781f204aa004c0a7001202aa33fc33312e917a62f484a28cfb063c1938137036116462c88583097917a61a183538cfa19fc32641b9832606e21a8c4870b0e174a099c5cf0ba215c426984bc825b04b4005813281030d4c173835080ff0204003807e8bcf00142f485e6869309341a445ff8d2a17fa4d0c2a103c9267e2aa84e10a1d267626281c09337107c1c1468d84e20bea31dc68d0c75266601d8012932f13541b1468b8d2e1a2a44dc89b08e9265633686849327137401d83648cdb1a6430b408b832e022a307c68d0cd90496092860e9323140c0f2498f81f205624c6c0cb045d049634e8676823f04940898012821f043c08f80128237122408d41bb8936064c06581ba931714140f34989861a0d3a31ac30f069d17be2f786348ca71a6432949878a0a0792333c69d0ccd189634d86248cd719fc33549838322122c4c149858ca61a643424983863606aa4c0c1eb04550d26185834892ff0b44305497d83d608424bdc6470c0b1a6c30246338d3618ca4bcc26903d60c4417d4977862604641a34189824206224bac193028a06e24b9c6970c39193e2f7864e8c571a443154971832606ea4b7c3df081125b6322896b8d3a183a305c309069117b61908301031a08d41a180910c9a06740d4c5ed0c15046e0c8811b03510d1e0c881a8868b0d1c16d834492d3063423e83010335259e0c78491064606c24b2c3b10785) (ReplayFast.packedGroup 6 0x5c0718195032e26641dc8a7d121d034642983bb118a00844288195032e034443388e31332225e1dc891090cf0b944e6803f124e0f0444b40d187762314010885310a2219446083bb118a214c010885101a2038c110c865032a065c4cc8013006e0ee448a88ab133e005c34382b1044201940b1815b10cd03462a880e313e60342433c195032e22d44cc8859877222e2068c0170442034403381630082056c42c486594220b944e6861b007e0104158822102c6056c45e885987822222428c0e30aa221f4321865b10e2006c31182b10d0e154428746238c46019c0b1804110a1196e3218195032e135c4cc801310f2005401b886b0cb6188c032816310a3056c436465b8be60ac43298687043e261c34d88831102138c273851f110a21cc2b889ac8c8706540cb887b0c861394022899910f2007432d869a8cbb005c53e464390e221ec286c04514150a2e0338045119904c6239846d0785012e025864281f3020c069804880d30f040774021918a06540cb802100d2213442d899902622152034c8cb118a06540c88197133201a443884c500362a7434286870cda0ac40e1862304ea058c0b6817310da21ac01c80f880d304c406e8197032a2664034817f802e06540c9822100ce058c0bb816d0086237445a8a8711b104c6508866d153d04ae44288eb05ca2734022803f125a24941e0889c80432314010806985621a1c54e402180422a6c0348653153d01a600e84c3072a0d6421683eb119201a406e822100ce058c0958043032223ec32e88a6825704ac034c19110d6220c145812d02c605fc034804110d904ae0c8819301ba0884033816302da01140958a43025a0a2c45f412b915a279444f40219536213442c802109c6139c43382a310ad008601084c3032a0644286812b0d0a2144329866d06b210b44ec83eb10ca2154145803702612a6e54d8a9f8d0a2a762ac850e953706540cb86530cda0e542ac850f0d0e0ac454c884d10a2276442a803700252a660bb86228843147c4d6415b832a064c210815a952f130c26288ff0076236a54ac2ed08ce16d42dd85ce87770eec46940658082059403243bb877621ba549c5b511052a461ce83c1123d2a3e1c5839b123900b6016803b005e2152016c85b005a237a546c2a105292a2e1c98878951306540c9816302e2059446e88b5150f0a840ac4a858922080a32dc65b00cd2a0e10d80d304912a06540821b042e23e2540c47308da119c238888f0432226a53fc323068129f6272865693eb27d44ce4a7b832a065c00941af827206ba055c487062a02aa53cc097033929de26a84d3080929d62ec831b091629842e8857d14e129ce23e8a1482ab260c0188a5482a305440aa801294e314c429584bc94df0ccc24c8157037129b61998145036929ae24c8147036d29a624c814703711986199815303690b7e237846b0851080e0c78125824a128a0ffc20305be07fa1e6c4970cc20f32533c30701220672532c4910f05298e05d837f078d298618d85ce886b0f7421a83f68c67122c3194a558916295252fc1190525296617f823514b12976245831b0bb2173a118c48b12ed08b611882f1045929161898a4494b703042a48257045d29660f4820094af052c0c34a5586360d1a0aec48502b9294e28181e084c70cb41314a5185ae293e2ee834c949b015c0ef4a4b847207a42948097040129260b083c6948f0ecc0454a45823206924e8c4d7039d25fe196897e897312e44e84a438542016c4c7429d85ba0a72520c5870b9d280618785dd140125fe129897e947f07a411c82008c670c6c2e842e38c4a18cc1714a3d8636046a51bc54901820f221c0c0bb0a8a0e041e342e384020b8c13e49c18b12173a2f0c3b3146d14ce0ed89c08a5b14cc29684bc82bb17840ae4a3b84b228b616b8a2c9437178c50d4a39813e026c0094a37816a022a51ac6390c2528ce27f81e094630f8c07f4a2f89ae0742516c5dd010128ae1ef8426945302844c14a2786fa12f2512c5e314470b5c0404a2182420a4250fc0570025129e24a84a6895312142544a1d8a6a174250dc2d30101286619582cd0699285e1878a00942b040c0cd4a13824e0d1a500c253065a0d3a23fc30308fe025c084819e89b702f411741cd89b60732305c0a1035510262048365880a00e41b242c586560b1430541cb806e072a165c32b05960d324ecc4cb140118ae26789d881af00fc06b80648c2f05c4012861700d5068e01881310322068c23a462381c601aa2fcc4f103ad15d650080dd0d310b9600d80dd0d322842110c0df00d5076627380430d3a07641338325044218ac17244c789ce13142ac850a843f0fcc26340b180ae02c210ec4c50036139c01f85f30be219b44b9899d0386100434e81d904ce0c0c10e821f0bfa188c100439780320e5c2fc44c9899209ec032861703850a2601b828884e715d413942c386760b0a4d5c0311355268602d89a08cd3123c1ee8668942313145004a0f89ba00ec1b44a0d80ce27ce15889f2941713941c6801b0d13131434449cd898a13842aa89f51401034600b803f01a11a2634480668a83132c2fc43bf877a0efa29fc4eb13990a26268828903a109e613c8a0a895f14fc2578540941713240e14a0989d2005c06f8656940f09a41564a0580ce26a40eb4a038a0a078a500c01f03f20702012c02504ee)) (q (ReplayFast.packedGroup 6 0x15742a74005800a21bc01083b9119502c635780970d7100860ca8197005e004a00fc2f905e6065c0c980cd078208aa002c3bb118a0084002801f099a11cc17c819505da11b40cb80f501c6079c1e183c50aba10341058999044202c410983b9121e2754478421390f6275443941e7832a065c1728999073103d64628021000a007c1dd847305f20654176846d032e21341dc885b1332082c07a417f952a2a3a07ac40d0785023e473890d051222c200fc87f10c2247c07180450716005c0ca81970772244c4cc88e513b615d2002c02111a2007c1dd8005099a147c4d682f708e205842cd802d8afa15e2002c01f118a0be41798005005a279450185bd054608bc10285b701c611b4238842901ea244448c808f117103d62368471085203d41dc887c81eb03d41dc888481eb0ee4436808f882a1b92016c005005a023c2dd80d110be0e3c42d408f803e0014016808f118a0bb4179834b07b611b423983c90a0a038c068806903ce03041c9890712360cec36d40d187360e4c488408f95162132016c02d0a36231404780e3005a0e8c00282ed05e603441a580f502fe07e61dc890682ff05fc0358177119d05fe0bf85570ab624ba0bfc5f50c6206440bf833b0772246a0bfc747012e092a07ac46708da1294440887710fa221c2ab833b094220d2068c08f005a0e8c0028197032a004c00a88c501a221dc43c887d153217cc329842d0b66220a068c8c5011e038c002801f077224542ab80d1040a1b0a047c0050b6d00b600285b708da11cc1e4801f118a038c1244005832e065400f8013118a11cc17c82ed032211b417b8999074200e41058651079200b4071800501ea084c146808f0796061425684eb03f2229454480970dd5023e17682f7051a194423684710852023c4c58297029a12b427581f911c605fc45288dd0bee2a2431d86ff046a0b02275c1910e6a1f4c37d8103095f22bc0bb88a8895b0bb417b828d10e221ac43b817104ee1c0a124c08f1405084e236847113ca16c421440f5874216f4282806903ce023e06086dc800b231400f82ed05f2065c0ca8999041600b4071801300720054002887110d60e6c43e841710da01040b284c915250016236847307920e6c0028a0280d30bcc17b899b082e0ab2002c3a10ca2065c0ca899901820014473853b124e07e422686a2800b08540cb8195002600e44cc80150322155c35c81f911c6229420b88b5008203dc25786b50d1e023c002402d88da11cc1e48197032a004c1aa884d005a03840fc8a0301821b3200fc8c5032a065c07a884d10ae03840348863043213ac2ab85b71332215400f81f9049218bc316866d0d16084c0e040698c320e1403484f70959186607a884d032a065c30c899907b518661dd80690c32157428f84cd05f20bb410585388c3303d442b884d00d2231417c819505da0bcc0cb822b10c608642db89990742082c42a81f90f9116de42683db8772216a1cfc4cd05ee11c428f84bd0b6e16c42bc40f5918a038c03484f70776133407a887300860f6c1cf839910f2019c2f985f10ca625cc29f88810a3e12b41d1887d085a12f42be8882873f0f6c07a8873008623140718195032e26641cf82e51102160e03389a90a7d0f6e07a8873118a038c0348195032e0e4c1cd887910fa26641cf8367082e0b94440886b10da059428e40f587b601a427b80f4873f01a427b839f077514ee4938367082e22c40b288bc81eb0e1423982f908da0bcc0cb8193095a08ac07a83c88a3b010c31e853e895b26141dd43db918a038c03484f707761334176846705ee11c41ed84ad0a3e12f42be85790b56173a256c017083e010c03385f112e614fc1dc8914883f0ee447843db918a038c03483bb05f20654176819713320e8410583db095a010c20f88d8895b065c0ca8999002e019c2f8868b0a3a23e446c85570aea12b4255853a8a3b005c03385f112e6065c0ca89990a7e239c20fc1f90f250f6e27b839f8aba18aa034c021118a0be40ca82ed032e21fc43088f701ba0e7c49583b91226266410588e503f201a435c439f8086037400b8195032e155c10c853f0c3e188431882b10492019c0fc839311ca266448940eb81d61aea07cc87311f223cc07c888e8733005c00e887887130e241c886c904721b621c8c235047a1b2a1c4c6c70da2090c367438785920a42172c01b002e21c2110c38504420e1c095891e84430e14489812b89e61472010c3bb0256147c010838505ee11c410d84d504420e241cc885d10be13f4349841f097a0d8c2c1857884430e74010412b804206540cb812b1332086e1ce839110b504ae01088c5032e064c1ce884d10c621542aa81f91422038430c863115060924427821501eb03d406640d1922a0be4179822f1126086c3cd402181a2231442980210776062c0718221109221f42ac86430cb60dac43884c50036188c2f985f50562194c32086870a16138427188810256107c349839f078221e41ed80ef06b211e41da86690dc50886462885305ca22fc42988c501c60344110855900d21b0a110c197032a0b944cc8021112e231442980e304420b9232ec15b11710b96462885301c6008432e82e51182219443340d1918a214c01083bb01c6214400b80d1117e29f4172c47308da119c23889eb05ca2734021803f124223cc05888949193243c28688de917f) (ReplayFast.packedGroup 6 0x13242da89168003018c469804b00020e14143821b11a1000e0b181650cb9000646880030096000400e8035006200cc00f8047118a156401f83c10046130c287800703261a1434386530cda0ac41ac806700d601040b18065113e2a340ad84ae80cb036454440238326237c45584c5122a138428586850d0e19b4158802300d601944838163151a22e201fc559006a011c019803111a6029c46f88ab1126131401f80670be60ac433686870386142c13d84e309c2245c48c809f1229029e2ac8035008e00cc018806311a6064407580f3001207dc07a85f3056219b4343899d130e1a6c45284e3043e029a07ac067007e222a075c1930caa194c2fd868500ce01ac34d803f0082058c2718889113a0a9c14a40d9820e070a053c8e711d623a404fc51f0ae2134c4d640478322033c07180d911fe22441e0890509c2154c34d86850cda0564004401f803a001c0018047019e038c06c801f1121011e025801d0062001c0008003008e019c03580430082058c45388b702b605cc47a4047809600740198031006a0004001808d05621a1c02380a70086027a053c2b10d0e17cc32988d311de23c407a88a70ab2147c27e821f0d3623ec27184d311fa15c425e409f898a17cc33681c3133a0c0c15886870be225cc0c584c707361a74425855303d208740ec404791be236c46c84c30ab2139c285401d80060eec000804b0322065c05489b103ee033c00e899d0c360ac40338043118500764d880cf11a6065c0c880a9041207dc1dd88db11b2156402180dd00ce239c2f8897308020072000c0030096234c0c881970002005400d80eb0776038c2ac80a903ee082446c80dd0716011c00ec3c10545000e025806311a6000c053809f002a007400d80190322065c054820911be229426a828706d20ffc1d6409f813e038c0b885f3051505c607188d308e60644236846708e2065c33680a903ee08244ce8a7d13d5027e469851f02e200cc00381f7013e06cc336899d118106ce0d9865913ce23320d9c19703260114021803f11e6225411380cc82e300cc01880350322064c00480cf02e217cc033806b008a010c0208163121e22b447088f31176130c30b8a8d121105c6469866d02e222ac46488df0aa213140e1853904f6134c48b41718ca6130c53e88ad11c2185c10f83951212248c2dc891c814f234c0c881971202011405380eb00ce17cc158866d0d0e05640548a97138d056646981f70412267446d40eb8322065c0d940a7808a06440cb80cf014e005405140a7819e06440cb80a3019e03aa001c04b0006033c0538901008a26c400a80eb89ca064401988db001207dc0ac40a7819e0644053804509ca03ac4d88009002a00cc0fb88e702b3267430a836e81d713940c8855501d626c40048015006a00cc0fb88df098a27d2075c4e5008a17944c340a7832224844d883db00120054019890f03ee23844c389951339000e02581950322064c0758217000629f449084e10aaa0e344c384c30d0a1a1c32982b106b2019c03583eb007a01040b188bb02b20a844848171014e22b21c6c8d3032a065c487803500260e3401e8688809307dc054400391a606540cb80150006006c1c5838d0092287c151438d88e60644236846708e2065c10c89ea871706440cb821911cd0a8e0c881970432223210bc04b11a606440cb82a3036700541c540eb8096234c0c8819701d6139c0d98901042e195c1c5c01b11b6086610480a8836706cc0754217802a195a0d9c8d509ce010c4d240eb8096234c0c8819711de23cc47c85550a1a236410480330151012e00280eb042e015c1c58415009621cc4798a0911f1012e002821700ae0e2c0758415071a015401e80d309ce086400b887510f621b40d98881009613b426088770b52220a10cc4e7000a00f406980670be225cc34e838f0432195c480438f89ce034c32b8920871b001401e80d3120621fc47b892b002e160a1c5c005042e015c07580d3071e0e2c48f887f11ee005c4ea438b81d6085c1c5838f071a234c28f800500aa015c06982ed08ce0e742728657002e06cc27d842c873b03ac002803d01a624042ac839c871b001402b803d042a02e4256891f11e60e3434e44ad800a00f406984ad10fe23dc00b84f1140912b6002803d01a60e3434e88ef0ab21b0a1c6c005007a034c31082b1095a019a0d9c87f10da21cc442838d03650e2e1c584ad802e21ba1c5c0d3000a00f4075821700ae15441ce84ad0716275447b439d923e21ec00b839d141912b6272838d01a6195a216c1330853147c2af854e882b0e2c1ce891e86ef22344ee88e685470a8c4808903120a138432b421781d6100a07ac8f711f2261c47840eb800a034c03180eb042e240a075c00500b2017c069806301d603d410bc39d00b20ddc07786be81d70bcc002805905f2017c11480d300c603aa07cc0f911dd05f61bb83a880f705f403d40e581ca039c002404d809a100a0eac20713a1035e10b816b0532035c4d481d487b700d44d843cb8322065c05443bb832a065c02f8012804f132c013869903810e8622783ac87370e742738688871f0e2c54842c192da0d02151c903071a2402125c05f14050926313864a844311cc23683c881bb086430e853e81a70014462886f01a60374445804d10a5084e2ee834e83cf230c10c88d481eb226410b88f68043))) (q (q (ReplayFast.packedGroup 6 0xac617f83428557184c2ff817885530f241e383b1144d049e2c78489024d0a9e0bc82a382022952093c1270541056e14784d702b508060c5820083f707a40fd42a1888a25ba14dc4550a361722149c37d078507fe304862703fd0a2e4bd83408507120414142898286278a143c48106020a0e082819a82930524299427f8622164c29b85cc84f715241164279818e278a139c3e50b3216040b2422b8a5a275a0f1c44d085504ae1b984970785015e24b812a8037051400d82ad0a06078c02b81b483cb11340c3405180a2079210bc25103d60cd410b422780b60f32110c673084d087e529898b03be016c215421d863e0aec1a0421b8b12297210cc3150baa270210bc5491319081629a85d9003107e624b80528243163c090829283ef146c1d641f583e61492095c12b084d079e1b983c683c3052c1bd842a83b3181412081d78c8e0d0a0e7c1ef05f5071e18881c70b1a0a3a0e1c14313dd031e06389c283830ca40c741bd819219c20d9c44b030d06be0e2811d0525068652c818b8c4e1822091c9bb000e26ca088c1110246004a0c1c97b068505fe0a2803c82ef25b41a14173862626f20b8c96d031d05ae086801282cb09b42bc415b851e0a4401b81ce82b309ac00941318c0625ac0c7412b88de0f0a07dc22b01ee08ba07cc81f05f503de02b81e481eb06ac1a380311365037e06f893881db09b417d40eb858219f2072c03506d1037613f82fa8087122402140d9826a060a033c31300cd035e09e84930361034e090840a81a312f406681dd055503362cd859f0979029e2a185450979027e24b83c88083163c020408f84760e42042c30f14a1020e24981ae80db0c1450a406b860e012a00cc315003101a618b860a80cf1224509403d893600f2002c2830009000e26c800280cb00ec291405989162982029c05f0ca101361978a688097120c53c404989060fa453c404789060d044bd8a78808b06ac0aa80a480870d1c0d58085023d01061348127070d00fe2408a66807b0cd406581bc805b04dc4b34027891e11f42514025892604e40d84023817e03b2010c5df0c69007e24d801d817e25c200dc14506660aa200cc5890b99005e187832f14a1005601881a100da26aa002c0fb04e5000e01c81f48003000c0008053002a29ea000c00110a600540268017000a11cc23683c5018226c200bc19308e611b40cb83c501ca033200ac00700520012001c8530003000400a817f000606540cb801700b2004a00bc8d300060eec00084f705f20bcc114801f0441005600a8019119900560018197032a004c00a800111a6278400183bb118a0be40c882f3032e00f402c82290036086400b401b89ee007a00bc0e3002e06440cb88e7122a012401340178322065c2ab804901ba236401388f0802b006c4628019000a034c01e88d3000221ec00b80670be225cc201805711e614fc00a89208037000c4628005007a234c00084cd09ee0eec02e805913be0e6400e801b10e621b443480d710ed006e20f81f90036216200ec8d3073e088200dc0d70772224a00cc02100360e641728a0f0002006c0108017003221ac1cc836710fa011406982e5051221dc0bb806b0be225d41b8888509ea17dc307897311a600141b588c507d611042218413094221b4443805500b60074011401b8042006c46088d3000606440cb82188043000c01089b1008a033c03385f30cda234c32b84ab079607dc10481c111810086469800100421334279851f097a0bdc238802d09e6147c17684670b5604ca010c04501a6019c2fb863b0be225d44b985f3000a231400188d30002133423982f908da0bcc2338471004208bc01184f900b6195c25584e91102226c45e857501060ddc2f381d101ee078413a808f052e05ac15f402181a6001402b802080470dac07c8a810bf100864ea865709d223e200ac51f0aba13cc239846d002a153a00ec47308da10a400ac0c90789000e4628007000a00d4001801511a60004266806302620ea42ae812a802b2a540004003800e001401a800111a60be417984f7003a074c001899b082e0e8c4c2822b002a0e4c465401585ee0bcc0e982b303ce235c459829b0fe5000e02184f7006600c401a8015000e234c26680d10006008445280e300ce009c2f881f712e614fc20688b0804300d406880430066005446980210be617c432989730a7e038c011839711c6249c01381f70819008e01988d30956132c0eb88e7042a007a010c0e300cd007e28f80208007034402188d31156237c488800301c61a5428e84c90be2245448b89730a3e12f42b8891909de0e941e08892803b038c4698001000e0014019801d1186007c01a8015004600fc020817300d617cc2fb86530cda18ec01289070a822372012c007000a00d4018803308e2119c2038015004a237c1f7821f11d216cc176846d05e6119c1a584a511da0cec250882e804b09dc0128279122e16cc161891a80832444471890b0996185a012c4cb004900fe2388467000e001401a8031080e13dc46982f903220bcc1cf8161049608bc10286c10d5e041408486a1058e1af2011c007000a00c4450401f89ee001c239846d074626142de83c900d2262c06080e30db900761c98007000a00c401a88ab0006038c00e400382e6000c488401d800e0014019803511be00c44558001002a034420b88b90082) (ReplayFast.packedGroup 6 0xcc40f5822903b60c642ac8a39032a0e422acc319066207ac00085418d1a15021ccc3010bd1066e16a84ec82d30c04322864712d618144b381690335034616480d0872b10cc2ac4093888e024a152c2ef05490abe16782ae809f121c1ca402b8056013a03dc31500f5034619880d08553125c154411186260442115c0a7045503ee17780fa86570b3c1cc4021865600822a5c3230a950196090806501a50d4e1a984a284fb0b9c00f4171856e099c13e40d586020c8c248834301aa05c20c1c301030502be17f80ae8abf0dcc2af424b859e092a2c2c4330249160e11a833c85170c0414582868ab710f42ad44938916069a1cfc13b073d0aae249813905550abe0a682ae87370c141cd458192a212844a9439f84ce0e7a1bdc2b706f5024e2ca89fa80bb0254049873880ab015402e89a6884308bc210822885830b040d8457f81a6264c0904177864208d420140af864608ec0bb80ae8af304e421c81248aef02fc4f14571866a02f40da433f846a0cfa261c48f0ab5076621c802681230c0404881d9098510d621a85710049154e1b984808a8307ac2a0824f045225f42a9820a8aeb25ac4b342ab86460aac0d845718cc6184a03bc4f50aee12f2039c07700e6004a2afc6730d21078e2d0814d03c506ae4b882e70355147e29784bc826713ec2e8851f026508360f5898105ce083227ec51f09fa12f22adc479094515661ee848f0835084e18782128aaf00d4072836909b2174a1d7c2b7070d075e1d7864681b70c8c180847d033a181406d81d68aab0274337455389ae10822a6c58914bd152e12082b089b707ac26d45438ef219e22a0c1eb049e08ba29fc2fd057a0d0226dc33509b5039e07383c68a77177400c45338bc6146c2e3426384c60202296c0c10459149628d856c8a47086c1d2451d811a03c228cc3230995012e183804a8a2b04144a2450f861a14362ee8a1886a70d4c1a0450b92d6035a281c10707d913e6081817889ef16242ee805881a7163c22880d289e70c6429a85cc89e30c6450e44ef865e0dba276c58909d70c5414844e58a3615ba1f7c95b12aa0fbc4a044cf84be28921bbc30906ed12de303866307e90d3e184834e858f12c425b853880f71654163404f809e01ea266c59d08490dde2f182d306ed0a9617a82a487db04dc33e82b90555005600a83d109ca14643d48015099e133428c85a70b5e16ac0c583030b961ebc3c984850a521ecc2eb83ec8307060c4b444e98866009a00ac4cf099a145c28c85a70b5e16ac319801903160c0c2e685cb090a1ed4396879f0f761e5c3e0843b0212025c1ab8943002a24f2272c4cd0b4e16ac27243eb861a0faa1f6c3ed12c5139e38a871b08761c3a1f6c96107da257a272c30f0b99138e09b8327024913864e981b089a301b44e980248997090c15842c784d20b1c51044718b1211c2264c47d0d690f362ee83cc898f17640c543db860a066a1c1c383078d0c0e18c83da80830c4c02042ed860a29ca0fac54b03e9000617c80010a4e0bb410842e386060b8a024c307009112b618084ac898b0c8418f87f689870c1c0ce44c189221d6a257c5a30b89048616a8120895b0a2c0ce416b821a05aa255c491091e1e32252c4d906d1120e19180248383014c1e340af815e0702240c497084d036e248860312d6036c0c74383813e0e0a23ac991084908ae25e81ef045511ce183819a88e30c542e9446f87660f12052c2ef05ce0a3a008c01100160292236c48b0ba50f8e22a83ac81f70bd413480fa822b0f8c08a4047860e011a22ec53505ed08261048a5e822304441a34293892e0a4a22dc3010339110e1e786dc82d70f9c0b54441879e0f5435f40f5891603d2135c6cd0da608d436d40e386521fda06fc0e301bd0456135811482d709ac4fc4031806205aa216c60500d50a164ac84e512ad039626a80e4824b124409281b081bb0a1406e40e381c2038c49840df81be24ca214c64508b611742fe441f88c603fa101c4910646080a034c48900d1105e1c5841593a6035a209c0bf14d5100e035897b0561062e243818a83ff025c29481ff00d51006199801e8097025c294804a87ff0df421741dd83ba1534116401d89360cbc00e43eb891206aa1e0c3c1074d0f6e29b85850b990dee133832706f50d361858a1884c7098c1a642cd86560b321a5c30f06560d2a1e6c30f072d09f617e827c80c30dfc03043cb8b320f9421243c98b3216742964289818e0a2400943c3820e10d21d7c1e9060617aa1d5c30d0f0d0e9652a8155025d0bee18c82fa8747274c036439f85720a7a1cec46113d900f609a803c87370af4145806c873311342d085c686971774166c2cd06950e5e2438a40872b161c15043858b0e0e121c9c3dd07e9062e2c385ca809728fc0c5804a854b0a94114439184de0bea0e8c4d103a10e3e2bf83e0849716840a682af0496078a1c6c58b0b910e2e18284810212066a1c3c31f0681035e19380d6870b11442e1437b827a124c14f8a3503610dde12a832d069500ce108820d006627fa1b8c31513810dbe18a82d3149d0d9e196808483fb0bfc0fe4359862a056c2e9433b852200dc14742f7862a165424385d285e714541ba83aa85cb11541d7427b86e6088624b82208197032c13d42c3949208b215fc45503ed0346134858d0b0203420a9c153029e004a159c3e708e9)) (q (ReplayFast.packedGroup 6 0xbe22483730a3607dc0fa816100ae0e9c1be8411005e13542b742d9879e0b64416429384e600641b8853114e21194053829285b30cfc2ec8373025e112428d840506b60eb42df85a105b104ce0568135081604ca0b0c49906e6112428d83c502c209ea1adc58904e600642df859d14e10cfe1e98836856300641b883fd138a26da123c02b0ea509161d1867c83eb0f7c24b83730a361a441e583a706b607d405389648267125c1b981e70ce604cc217424180d61f8211fc30112d2059c53f40f78bb203da02dc5d900b508ae17f821c841b01b41154195864208d4158412f888a083426340c585fe0cfa051c4970146122c52a81550c6601641b8812f137e134c2be83e7032a0ec406281f507fd08de11b87f9048a1f1a11bc23f046e1f7a047c247011e09043e6440786e6101a20dc4b309f9015e224851b00ae07da1fcc6ab0d6e138c36b402f805e0da2105c14107f1037606e820a88170dcc4d34407892e0f1c1e28675076213ec2a74405875a17221dfc5cd077e170a1fec46308c213321d6c3a7075a00bc2524227887a20e20efc98b149a28cc0ef8a53044d0fee10884d704150fe62258552877b146c195427f85aa162400c827f077a170a049c48701250fde1ea86da86fb0e9c01783ac86f3144c2b6405793d2015a1b2c3d50d89013e222827307be0bdc02782a906f21332159c31f0ef508ae40982830e09085e11985e8809f11141ef84870632161c027836506a1055e23e84790e890546418880d07161d22061c535098d016e10b849709e20c0c27984630afa08ac053859d0a260df4283842f00b6055c0ef405786e6125c02b8151018611ba0cac19505650fa61e986e687cb0f0438382b70e090f5e1be859d08550f2621f843d10750f0615d82bd10110efe2cc82a8877b14bc0fa43af85fa0eba0a0c14b0281028e22280a2874316a402c41e188960782103c2d106de162429d8a2d040e0292039c013089a07842d680728283050400940738896004c0398a56871b1c64144c43d108105761c6815d0512211a1c7c319072d0a261c686e5090a176c14483d7107900ce2ec83190a6a00cc279438d908a0d8e1ea86e48023057c00843618afa029a152c2a510650d7e0dd878c8413122c08c858905aa11c41048492869f041c1fb42f9820e05e2156c2c913f90aa629b851e854b175c42342a1863e209214ac3230f190a2622984a681d70c8440240e18bc6096c1a740db857603aa06ac0db01c20352140c527005509562f182cc84a31764494422d86320d8c4cb84d90b9908962898a70834f0cbc0d34223889a09cc00c858905aa29c4109c59d0b8508361f085310a5607d62ce8599097907ce538856a81bf0dfc24040a386360d44244819107be01fc06f89b914ee16640514035806a26d208dc27d0235045e08c816b148a15540a5806f030100de01b8a6b022e042c0e64037828e29a4535803705de0b9c05b8347083e15520d5c499091602fc0db81ab02aa02640a841d188aa14ca0d2ca55130602640aa81a4839b02dc29e41cb94da06f429e408b837a0ccc24481b512e2053c2358555011600e20dec0b70cc100e608f869680070c6c2458557092600e4001836909aa002a087c2c9021d069e12f82128023260c0088522834b042c14441a186020af41f4806c818f19ac326403d807a106a02bc3730902015c11083e507ce15841e080a706be031a0b0c3b3074e0eb40178150822b0fe422c83fa821f09a4275403383d60944019407f81be125c2448191088a0f7c212837f00fd022e2aa851101150416085855481f312443c540f5863603d207bc5350ad5032606480f70dd6042438640f78206041c3a540c98e7a1c0c082880e818b134c051c521097900de0d281a705ce11840dc402b812e06840354015805600dc222801507c101fe4dc83b30762164423a401580fe005422285490b3216b4154856680ff11142ec85870b9100de2b184c6802b161c06f8015097629c40fa4015888a01fc222802b018a032405183bd04a2037c24b80f71396166425e801509ba102c01b846d0395005622289cb07be013c112822304aa043c00a80f9080a137c2338565071a0a0416c40f987fa0d8453d40f7888a108c1f040a38192031422281bb07be125c2128a2b0b42013c087898e8057152406f84970146030401540a387be111411680a302c20ab451540a3845a11142d08331139608bc4d082a505d60be405140df87be111424b837d099900ae06480c50056043c02740a383e60e3c07c85910a2e1712015c445005601fe2d083e08057152401580df018a0324051807e81bf03240dd83df088a125c4c980f71396037c21340f7852a263c205858f13fd037e1be84450b32108c06f840b006e06f408a81d1145e15a206fc58b0b1e08ac0e640a387be111424b8191091211d408f89b9077e101c1d88425099a272203fc1bb092e03dc0628549005601fc22286c501be0024051820d052a0f244e540f787be11140b084cd01ed00ae1ef8445092e0dcc348851b074228ac4db856d0056169415042a987be0e7453b82a888eb122408f82a088db04540de42ad82c211d202fc05f13e109c62cd827105590f8624385870bb2131c298852b0b9e16fc174851307c212f21c6c0150719057e2c38a5c80170c6c23640078016001c0af4391832a28e400041db849e) (ReplayFast.packedGroup 6 0x2524038857902761d5a038c5e304be0c341d5825508f6080412f85e3061a09541d5843f087a05b4341893500e2044c3dc4211802a084414483490e910a261a4803310660db40ec4211802a0a24108801d0e91084623d87490ea210e40108210851311ec00a849d0512069c41981d9087219e4302806d0482176412e82050a6a0e3c272880b025a115c28a428988f60a7c1e680210512076421c8679044618140b4806d05650a261448200853f1e0c3fd8169106509161f0823f8a6214ac066402184be0082108c2c10e49080641284e30f1905a6194857882cf0c0423e8491064605a4251835302ce04920fbc5dd06e1066638e85d70e1505be15c82f8805f14a412180f0802b00bc0dd8014826f0aec02340f185fe100c1708200802b03c400a81ee81e3005407883cf07aa07dc35440f1802a00bc1e782450e21028e3f085d70fdd01fe19889ae802b0d9403f85d5002a066407880a281b7152412b80c1058501fe1e9807f002a00bc050c0b90f1d01fe00a836108f600bc24880f1014205bc25183d3104e19f409b83270c2618e441b82bb01b60b7414f859700fd05be05080f1092219dc4b5867d07a6209a050c0f10922005423d802f0142128c1e985a100ff10c4060807f0abe0842050c16f064603c42488015005e19dc340896b0c9e259c0c7853f026a02b405085a1055a1e44265879e81430cc40c8831703d602842a0416f86c21eb2078c015005e02e612b8a750bb2151c1bc404f87f61082014c7830bae1e3a00ac01506c200a419f85d70f8900a6014802e802b0d84017804f01720054054c3d30f1d0056017804f002a095c24680c1015100560178361009e02e400a86790c0a08da05cc47b092200a419f80b907a605bc25140b98646124433b86790d0225ac302864f0cfa259c29f8135047e03c405c82d90a321cca05cc5a1017227f21b6c6790c0a0902158c5490a4902e615a82c914fe0bfc398404f86c200bc1b680b902ea0ac439280dd092e11ec1cd87770ef6013c15d828b0f1505d61e9878081730db41b0802f092211ec05c83d3094605d441b87530646124418080db104d05d621f84310b420df40b7c75302d30c040ba816914fe180c0b7857486fb20ac060855e8173124433b86790d0225ac302864f0cfa02e41918967031e08fc05681db0e8502e6248867712d619f423d80b907a6206a05cc6790c0a093c3a481db00da02e4406839112f10db6019802e802b11ec251855b087e03042a4801503ce1e120bac969060205a40ba8a7e81e30c8c29f87310a321cfa054ca3701e203cc1d980a8848309043a4407d80d61f8414387e88053095c060854901e603c41b68a63005201f202bc33100ad0db606081e682270c341f581130aa90da6248830a86c32804017434984a60d2c060854905850b6633b896b0cfa209a166c6770cf225ac302867d05250ac606081da848b03042a481e6844f01b403587d6841f19dc33c896b0c0a19f4099c06d101100060468000820703c407980a9805202a202bc1eb14b500be0178057019f0f4c403405780ae00bc10785d5059a1c043f880cf07aa1b4a067c3cd100610f412f81a706961dbc3fb84910a0500be23d83d50d8a04cc067810307a60f9c017878e820704cc10785d502060f9c22483730561040e099820f0baa015c08180a387a6028c3a94103820607be1e9871c82070f341878a190922040c21e8823048a204a081c49107a6205c413810307d904ce02b81a7041e17540fb8133079e1e22099c133079e1c42099c32909220f34113825f06960b64166830f026607bc1e788110a0620ea0f7c25f069607bc3a14133892204cc33e8611079e181417688108267066424882930c0625ac1e7818f036204cc410432d814e15aa100c06b012e0802185c43d0a050b6612f80f789e60c0c1b080f6859b1624139853b05a6286c53885630b3a1702160c74309c61bb2126c2ef02b5083e1268057079a089c02b820f049a11ec1e784410bbe0c3c0d3825f059a1c443c484e310410ace11b82050eed089e1e4871108761c5a108c49d09ce10fc113420f849a0f9a0f7c5dd0145072651c82a90422083c0f789a3039212f2149c74300d61f6a126c1f7049a015c1e683d30e3a10f4421424d8892015c2ee895a846f1dac035872481630f541f4405d80ba02c2111c7f709c61dba0b3c1670a8505a623e8168811f08dc067808e83eb12e420d41ab8bb2088a0b0c433098504c616a854c81bb0c8c1594033840a00ca02fc3bb00bd00061a481eb065a0934000830b01b9016e19182c080af0f3c3db805b09420f4c1e7840f06e61124098851b03ea0df41d38369097e015a098c2d907960db4224837300b6127c2ea83d30e3a1e3c15884070146205c056875302620bb2017c449005e0e8a02dc2d900b60eb41f3836d08f60f3c09785d905261c443c483c9102212440b0405b875a0b641fe805b07aa0f3c22187ff0fca06ac0bb874c87fb0eb41f3c3d3079e20fa1d6c2d907960f9c0fbc44906e6146c1d381f506fa0da426a83ad03ee17642e5856f0822102a1f3c47b07a61c742248407015a0db424b878f09222a140c7843d12d6191429f8817100e210c0ca804f0fdd0f2e224802f07aa0e8e20380bf07d10db619083230edd0d6e17f8352850b0c843694161857a0bf41a9405792ae0a144ac850906d9)))) (q (q (q (ReplayFast.packedGroup 6 0x175400a807f091618cc02c84f10a4e15ec53a821b02be15f400180b308720f3c1ea80e101c61e2435b8375019a0bcc2a280e681c70a8c15540e1857a1e82059c15f043605743f6881510820af421e81070172201411a80710c8e15cc17183b9022901fe00a8001001e175423d83cf07aa023c3df807f09061c943b587890d6e02cc09b876e81670c8401582350a4e068400c877680ff0ce423d86110c0a01fc05986cd00d61ad2059c0b3015604cc03e80db0e7502ce23d8227041a04dc3a6407f92d619143088605067202cc055813300fa1d0c03f8738816725ac32286110c0a089c39c8741057a01c2045c25d01ed01fe15d807185fe0c842c14025857a13e2007c00f00230f4c3e2400f811e00940088025001e010e0aa80710aed00e60de808b0166010c01c811f05d202742aa81531461003e012821b011e00940088015011e009400787ab08f629740af80b90af61d6440688310ff6041c1948434801f00042ea80150a1e01fc21c8a5d001e004412f80810b7203844a3407f861a057412f825514360f340714025804a1eb40d38364804b023c00085d5002a01fc3c188330482180c4b5802506520f3c1ea87fb105a1b6c09bc257056104ce18a858900320b24134815a8223062c2278244819b146c2b684e50a62029a03fc30f002a01fc02e80090a1a003c49b80e106c501fe00a84ab079a008406680e3087201fc11b878b0ef61ddc303813b0bfe05ba03fc47b00fe1844302822705261d041b4874e81c712ac3c68841104a0c2c40a40d1849a14ea066c25f143501fe06d807e815319e43028150811f00042ea853509e615f4181836504ba0cb203fc67d01c60092036c08f0711019e2cb839e80030f54000404f83e201fa016c79d032a1e62000c04f000211ec00a806d015200b42478439094619dc340896b0c9e120c03381bb0ed608ac3bd4067891e10e425186810c9e131405082bb00cd02863ed81950fed019e2478439094619ec2ff835305fe1f6c09d82a6805b028437282a1104a1fb415d82ff005a0d040668649095617fc52a80670aee04044208135087a05e2050c0a101a20f0423d802d091e10e41a981bb01b900b61508825068219144b5802d06bd028606883c108f61314050848f08720d4a068c2ff05fa1f5a050c4c5078220943f68815100a099c17f80cd075e07a4214406d809e000400a80a900da0284134819106620c4c4e7848b059203441ac40a1815211ec050848f0872128c33b868112d6193c241813302221b340ca86d2822306f4245898301320442050c3d30436211a036c0150002013c054847b00da123c21c84a30cee1a044b5864f09061b1409b80a1017a15c4045814f0749028609b876b0eee0af41a28243014104de20081338ed603b60ca876e80db02a437287ed102a01b415e80cd07a602e442340cd85fe11ec0758353087a0f4c420815f108d02a651486c480db1004255404f87aa000423d8015009e01b405487510e861ce4247843905760c7c1ad40a9860202a40ec86790d021814327821d052502a61508825026e1fb2036c72f0002005402787bf08f6123c21c84a30cf218140668226809f11ec03680a90266123c21c84a30cee1a044b586370c9e120c0b3804f0d6a1c9439d874303d60cd405e824f05760c7c09d8229070e074c14e404f894619e4302831106020674141808d038e0c7418f84c501ba1b5c41181eb017a093c0c982f701da013a0e3c30109461a04327834105761e9a0b3c48f0872059c180872e82cf128c340864f06420d042f482bb047a0814413413388f602a43a882a1104a0aec145884108ba05b2054c3c10152123c21c84a30cf218140b3831f02661d0a0b3c4a30d02193c29f835306021d02054c2a1038d01b623d806d0152123c21c872f094619e430280cc81531d440b3878d04d20ccc0c982fb03da0c440e780a880db080423d81db091e10e425186790c0a0834108824f0cee25ac241806d09b60f4c107406d8e4a01b43bb42118daa0bb435a420f8a92205c1768752841b1fc4176873a83b711ec37281c7100a0a5405e81da840311ec19081c7091e10e425186790d021814327853f0e820c041068343047a030c40b41c7902a0e6c3a8416985ea0bac14841398bb202aa066c9690202043a000c001019a0fda087c589021d033600080cc81c304ec09c877a819b0f5423d8015019a05742478439094619e42b980e109ee1b52070c43908f617741e680590dc215ec1ee834e819b0f5423d80150d6a1b940ec86790c0a01ac36683e90d6a076433c860500da1b5421c825b019a0cbc07040cd858a0fe2003c53b0b12056a000c00700020cfc00e801508f6143c1e98827108e1e3c21c84e281530b242c481c7067603340a98a068003001c0008083803a0cfa000c00708f60054255816d0872128c00086770cf21e0c14f896b0c0a020c2718241015a076c40e4001895602a400780010ef604ec2ee8948800311ec21c84a30cf218142bc816905820b3410782db044600040ce40a9895602a423d8439094619e4302816907a6201c3a9825300da0b1440b416d87a6211a089c5d914ea144c2a2856c800f084405c800680e30c6c0b640078422005403881130802007c2bb800705ce05b62ec821b072e26fc52a411388f60a7a038c47b002a097c2f1830d13120eac12a831d001e) (ReplayFast.packedGroup 6 0x19c16a85890bb20a6c1e7882880cf003c3844061802606ac00a405f8eca10ec3b1405588fa11e4391401380da004c02a82a5002a17542c4801900c6016429380a3048e20da02ac2a5002a175c2ea858900c601643f0804b0e91004e009816c808325ac06c8966802701b401883d3106e1e3c00a844d05aa05ac19085890082004c1b281af0ea6017c11980ab0296050451c805480bf0c042c482d5035e017c226818306860404322819b12d601844b38055026a019c0ac4013802608d43f74013802a0b54226878f0b120104049847b092205ac190809f0ea60c040c1834302021914323819b12d6181417a818f12ce06740568135011a291c110818506fe01d4009409f89220c84132809f129a253c06a818307e21b7a04fc6b3015e1cda020c0150b120c5402082090262122c08c800b09ae06b41638539024627141d8809e816b0f7c24b837300f20ea41ae820b076602d41e2409d813a08f411a8768813b1e0411c8760811728ec1b2406d8fe200f609d803d040e034201ec03d040a033a01ec13b00da0b542c4808b0baa027401e408b8b120b5404585d9013b0a6c1e787fe81171fec39d808b100d017e2268589062a0b5413481e30b420abc19d828f00be1712045c02f0f9d01b6118813a8083113408b403d81be1fea01dc58f05aa05cc136812700820484069803b08a20bdc16389f7095d00c6018803d00da005c3fd406d827600c60368017006200f4406406d80da00c601e8143028e007401882d5022a1d2441b847d003e02ec04e82ef060e03dc04b86290352022c0cf41478286005c01e83f6828700f427780b180021c2a04ec01d0fc1023e21c84330e2d021e2eb8816807b00f43d04023803e0bc42bb80230bc2021a036c0010e0900f6058806d013a04ec018873b019e0b5404785d506e2162401e408f811e0b5418a82050b1217642e6829b12ba265c4aa8143028e181433c84e91005051e4b483f300d61f2a0a1c80106ae1ff209dc0010e01027604e8014823f01e415f40df8bae201a058c06d01be047c058810c823f081406fc33901be08c408f813b0baa175c051801905021d4a09dc231027604fe1e98752827705dc09bc3d30fdd04ce17f823503f5047e06f81158bb206ac2c4837105aa00f614d803c81bf0ce406f85d5022a04760008198822b000407840df81be043600081ee81bf037c000821b0dd9037e00080b782ee1bf2058c311003e02c4177811d038a0b54146409d889a02da018c977148a027404c8030816f02dc08e80b7028e01d40c0406d80da0f5436a820507d101b606f8339021a154403681150da61b5411886b509920c842eb83010686191c302805d08b504561ec810d87aa1b4c1ea80df0daa08c435a86e70bb20064293802b0d99037e06f800107b21aaa06fc0010e3a037c2ea870501e3086c10280190e021bf414086ec81bf17641ea86a50d4e086c10280190d3e1a8c06f852701e103fe23e839881bf08ec32f409b84ba14d406f406182d601840378a3880c3026c0b5814103be018451c40b794d605ac0e640318386118c23081b9036e0bbc05b81cd006203fa043c075038500160028086819b030406640ef84ae152429640718c8e01c2072c0e501dd041e52a8155137e15da068c2d3061e0dbc2c480d081ef0c1c525400785a609a4187800681cf098446340e383d2065412481fc804b0bfc01240e180f206ca06fc5d9060613cc2be832c819b095c0ee854903e5032e13e8396818f122c18d8347130629d41c08104817b176405e40bf8bb204ca05ec2cf098e08fc1c240bb8b1206bc058c01f0aee0bc409f8143038628e42f040ab84e60c641eb81c90552037c2318470814f0c642268213077d023e2bf845105aa01e40c4408b8202066a030c0bb00c101fe22a817c80fb043408e801280cf01bc0c24063889a09fa02ac1ed0bc10126225827a80871054035403d8aee02fc02a839d0d26269a012ca3f04920312001c321056e099c0eb807080030054000800f0006175c19c85d508f60a9421c802509160c6c02c8371072e15ec40b8843057a041c1e182ab0cca02c401485ef080205c441340258872123c19c85d70baa11ec3a980430052009440b80ab06e2006442180b107ba0a1c05f8603073a269c333836b007a07d2012c33908f617542eb8043005210e41768607016217fc05f8025026a04ec0da8333104d010e191848309a2184440b860501560a1c42140038002003c2ea847b002a01fc02480590af629d410d815f0006010c0ae843907aa110407086e10daa019c17981070cca018c300817a80cf1b841e186d4809301fc000800f0baa11ec00a8049091e10e41e783d5011e06ec03380ab06e2162400c81330a4e14c4262807d0e721cec35a874305fe08d405f82bb0116031c19e407d867201f43018667011602fc366802b0da5022e231839d134e029c1b581650b2e107420c813b07ba208a033c0e100ce089c0458605017e191c36680710da5019e39c873b0e9a1d0419080710c8a191c31b86250ae6019c3a783dd020e0fd41db83b914b1019e227811107c2019c3a1408b844e181c30285ff0c8e022c0128135027606d418e833303421f6c11a87f681171f5c03887f0809317540ae875101662014075808b0fda00ac11a85270092006407040b384ae02f42a480cb0a4a070203fc001001e)) (q (ReplayFast.packedGroup 6 0xe2c3028647087610cc0ca87550a921e340f38788804f000c01987750eba10ec0bb877300da01e428d85d904ae0b9407284e4804701540118027009900c6001803b00ee1daa013c38b0c0a19e426084a28037000c019843108f600c401f801b0922128c33c8605008d006e21887710036181433c844d004e1dfa01fc03108f610c400180330e42124401f404780d61f741c587d08063011c018847b092210c425186790c0a1cbc1c5806b0fd1011e001802308f610c4001803b008e013607c84a30d0218340358764808f10c41c586050cf2009c226878c808b01e4079403b80061c92018c4310006008c2488323006211f401d80fe8083299401fc0a9094500ee25182330cf2181428e845a806300cc3a0402380661dda00dc72107161df2005c5d90221000e1ea86c50006002c228811b0076085400d8743079a20740bb87da8007002c08d803b042a00c419280030e7211ec1e687e1056e12b404680228007002c01d8041007e08540188083031a085419c823501ce000a020c11b0e5d00fe2ec80ca8077002c228803b007e06ec3fb801b859e006a01fc00b052e06ec3e7847b079a28f43fd873b098a0adc04b84ac801700fc02080f514d6260c18d848b008a022452a810b02aa06ec0c98033093609e407e800b0346297416389c508d101060d2803f807e010400b88308083011c23e803f009a01043f485ed10050136023803f008211f43f48091063e05fc4114041807e0104370403f8082011c0278033007e181433c816102ba01341fb404f808e01040dd803102120f5419c828504d6060a01fc38b0daa00fc3eb404780820f5435a401b8666006a020c401009e06ec020801d0062011c418404f80821d3a023c7e910460c7c15b8046808311e40dd8031009e0e2c18286050c8e19e40208161006211e403080eb00a20d0433f8145056a1234251843108760172030ca6f00620ebc050405d830e01e43d84051875e1fd40ca87d8809f00740dd84130802013c3a84041803a0104209883280830f74219848f081e063401987e1101a11fc08486030c0e198c02083cf076a0f4c416863f106e1154128404f807615dc09a87390e861d2439d82b7018a19143338395079e0dac1e9874d023e1d4a00dc145030e006c03a826f039501064188393106500ee0dd80308067014423c847d08ee010413a8033006200f400981f706e2176402e87250232124c098803b011a06fc027877c80bb1c7c01d876480a3010413a801305aa00cc00780310b12017421b843300a2176409c829b0f09014613a8033001e0174219801301a201440208031007a02743c5812105ee06fc29380e30f05017613a80d100a20104019800f091e00c401e84a30d02193c0ca878280a3010413a803300621daa020c0130462010423e847900c1010602082750066003c01e80d100a201742198061802601943a7404184ea00cc007803d01a2014402e84330026010403d810f020211cc3028647032a20c2020c05104ea00cc007803d01a20174219801300ca05dc020881880bb0ca42478125094604f433c86810c0a193c0ca874908e60404087881c80a3017413a80130066003c032840f00a1017639c82750066003c24784a30cf2181401e8329024a04f406887db021e04044b487e0809f065412481328067004c032803280830c9c09e8585106100ce0098231006606ec020876a8067004c0198041009e06ac028c7e908661fb2027c041026d00ce0208739092201040dd801308fa128c33b86790d0225ac302864f05aa1624019805d0602080c4b38969009e02b409a8101046613b40b482ef045e08a43ed84ff00a2035c0c2844d0fd901760098033092211f42518677008201743ed896b01ae1fb202ec01300821f84226897f0bba002402e893e8083010405380610376010402a83150026028c21882d50b12176404f85cd0b9213d42ae856301f6056a051c1bb002606ac25580a280c3010403080a783761c92030c04100c206ec03bc02f0f1d018602081bb02ea0d9c0094041862a004c02080a705aa16240d580bf0bb2027c2e6847b00c214ac03b8491094619dc3a8850b0e85029e020831500260b542c481ab017e176404f85cd00c214ac05280778862172403b815a813f0c542ec85890b9e118c2e685c102ca0892020c09f00821d3c009875308f20c8c17f84910486132c0948645086610ec4b58967031e04d4056875100921d32020c09f00260b5402087c480670b5418a8033021d029623e84910147128c216867880830c8c2488243099603fc0c1864508620404020409f80260f4c1ea86e712fe20da03ec1f9146d016e28d807906e60f8a027c0dd0685010e09e805a806709a40a4807d032e013a009c01304ea001c019810c8027043400080150026086c05f86f10e321bf438380430dd9024e374806b0df1022e047838c80cf1c5c2c283270e0d002e24580fd0015004e13a81bb000f004c00385d50a761624169830906de020417780a506760752030c4b50962168a003c03100da003c00980010bba0f3423d8061069a001a030c71708661bc41948125027a1c1a009c0b1000204342ec80f0801f004c030806701160ce4007406781a2004a007c00f0e310186009801505a217742c480a701a1004e036801300c2019c10d83150b1208142ec85cd0a4e1fb4015875080cf) (ReplayFast.packedGroup 5 0x11ec009870505fa0044248815f0226022c10b401d8006043400180010e021c2c376809b016d00460018025003a000c008802580021bc2008c1bb007e00c40088024807f00c40af8025006300c400080030de100c6018803b80060432018c003000200c412e8257007500c60188003002a176405940318062000c000803b8e021c2c0018001016e000c01cc0010dd900c629a800300260054000849d0186176409684e51282115c11680c912b60fbc21b8712804b000c00381068023260c046831b000601a40588039000e00041a885270e3a1c0437e83e50049000e001809b002100be0a08030801f0c8c01d400784ea001a004c275001d00060b180008007000c1e68799007e000c02080090bbe0b5c0e884550a3629d42808404801301040178047000600242ef80951275011e01786c4808300bc00185dd05ae0c3c131403f805e1102019c49109c20e2a018c2d703c900be00184cf002100b61e7882c801b00340c3401b80de01fa006ca55021605540f080730741000e1ea86c50006031c008400380360fdc00680ad003600bc00180c1006200b42488033008e180c4b5803b031d00c600d803e800700bc00d800d015a000c1fb80c1006212440258329031e184430283d30081012e1e987f880770ca43fd402f8e92006e00680ad003600ec2488323031e1844302806b003600ec06a802f0d7100ee001875a805f006c00680ad005e1244191818f0c2210b43cc402f805e006c00680c1000603b42168646803700340568003003600ec2488323031e25ac322804b07aa1ac201dc3d50d59006e00680ad00761244191818f12d61914060801b0e4d012e2a586b480370654394400d801a0fdc00d804b000603543ad404b801a1b1200dc3d50d6a003600d8011001a00fc3a4802d88fa000c53282410c0618144b5867909460f3c218882d016a20cc06b80bd10390036006872f005a05dc3cc402d8f9e01ac30286470059010e1e7872a801b004412b804504ae03bc2a48103078e00341d985050705010603587de807f000c3c1402f80061daa011c4470169006e00d88310046006c017843b086620cc02d882c80631c843b0878100961db2017c01b067d008e00d81570066000c020401b8046006c397802f0f7a0c041c586030c0a25ac323896714fe04d415a802d0bb2036c1988271019900be01987a0804f0adc021401b8046006c09f8027005e0f4c3f3838b0c0618144b5867912ce05841e781350fd609ec3f1402f827e00bc3e240278066009c1e987d4804f00cc01788168047000c018803b0046000c3c5802700060e2c21986050c8e0ebc01f805f0ece1d7c2ec83bc807f))) (q (q (ReplayFast.packedGroup 4 0x7400c8527040a162400f801305aa0a6c20783cf0fca00ac00d803c803f1624000870b05aa0a6c016401d8baa002c2c4800f00021bb416a829b0085002e3d6800f0baa007406184c7072e000429382e705d6002c37686fd0056296c380400b8f5a007406184c70baa0e5c17380bd08a20f8400f8527081e002c3cc802b0f39007e2cb800f0e86003c3a0837b003e1c9200ec00f004a00e404d847d031a023c096848f00021c5c38286fd08fe0f74084860d003a0ed4451845e804b026c00787ad0e5e11f4013851b00f20b941aa802508661ef2012c7990f7a00943d04027804e10dc219883a804f026c1e7847d081e20ec40887e507ba007400d83b700561ffa012c3dd003b042425b847e8037152407780c1038100463028070801f000437b800f0baa016418d898314aa00d4082801b07cd003e00080c70ded002e12b80ef018215241e3804500a5000e01d8003002a000438c800b04be0d2c005825f0022000c000847b079a019c38b813d02c219e4089809b0c0a024a005c0030002003c38581ef000600040088491002a1c64009870505fa009c383801d0dfa000c00a80010e32004405c86ed014a10dc045800b0e21007600180010022124400a871900261c1417e802700ae1c1a007c01d0022003c00180010e1607bc0008003002a) (ReplayFast.packedGroup 3 0x175c00580050baa0474226800f00520c8c0068753003a006c421401d89220e2c0198603026a25ac0c780ad00920f9a006c44d02aa260c52a8099020a0f3c0a0806f001a20fa00dc4870b0e062c1ef802308110046002833e801f104c005c00500020a92002c0050baa001c00a80db089a0cac157814d03c6168428d82df00f900160028015000d001604d800100121e843ce87990f5a001c1258005025e1e9c39787bd056e00441c540058baa064401b831b00b218cc4c18a55066e0012003c7bf00030f4c3e2800b099e00041bb80068003003c00584cf034e008400083cd0dda1c1437786f3082e1bd2005c5d50016)) (q (ReplayFast.packedGroup 2 0x5c260875b08f6021418e8233079a160400783db0c0625ac0d8813500220a643d280e107a21e8a008c4a11295003e08482770f2a07fc3dd400d82aa260c04c80e9005d002e0028007099e0052002c5d5000a002c00885d7001a021c10c85890032004c03182d508ca11342e4840d079e04ac41f400d8022) (q (ReplayFast.packedGroup 1 0x2c0408005000e0004004400b800a001c16987a08013094c00487a0800f001c00a800b000a001c2ea8a23001a0b5c12c844d142e0c3c165821f0e5e) (ReplayFast.packedGroup 0 0x140018000800b125400040038bb612a2000c7c306ca000c1b280050baa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16138 : (runProg 6 (evenMask 217) (s16138,get4 s16138 0) p16138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h40 h63 h80 h84 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u17 := (R (R (R (R Z4309 u20 20) u63 63) u84 84) u127 127)
  have u81 := (R (R (R (R Z4310 u20 20) u63 63) u84 84) u127 127)
  have u33 := (R (R (R (R Z4311 u20 20) u63 63) u84 84) u127 127)
  have u97 := (R (R (R (R Z4312 u20 20) u63 63) u84 84) u127 127)
  have u38 := (R (R (R (R (R Z5389 u20 20) u63 63) u84 84) u102 102) u127 127)
  have good : Claims4 f s16138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5566,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1119,Z2180,Z3439⟩,⟨⟨(R Z193 u84 84),Z6086,(R Z193 u84 84),(R Z193 u84 84)⟩,Z1336,(R u45 Z2336 45),Z3764⟩,⟨⟨Z459,Z6458,Z459,Z459⟩,(R u29 Z1503 29),(R u113 Z2615 113),(R (R Z4978 u63 63) u127 127)⟩,⟨(R Z613 u80 80),(R u103 Z1810 103),(R u124 Z2976 124),Z5264⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5671 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1172,Z2224,Z3505⟩,⟨⟨Z287,(R (R Z6174 u16 16) u80 80),Z287,Z287⟩,Z1394,(R u40 Z2452 40),(R (R Z4735 u20 20) u84 84)⟩,⟨⟨Z501,Z6586,Z501,Z501⟩,(R u29 Z1555 29),(R u113 Z2713 113),Z5062⟩,⟨Z714,Z1847,(R u124 Z3035 124),(R (R (R (R Z5351 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5842 u63 63) u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1215,(R Z2266 u60 60),Z3594⟩,⟨⟨(R u103 Z336 103),(R (R Z6294 u16 16) u80 80),(R u103 Z336 103),(R u103 Z336 103)⟩,(R (R Z1438 u20 20) u60 60),(R u49 Z2524 49),(R (R Z4792 u20 20) u84 84)⟩,⟨⟨Z542,(R (R Z7201 u16 16) u80 80),Z542,Z542⟩,(R Z1629 u16 16),(R (R Z2812 u39 39) u63 63),(R (R Z5126 u63 63) u127 127)⟩,⟨(R (R Z906 u17 17) u20 20),(R u103 Z2022 103),(R u124 Z3100 124),(R (R Z5408 u20 20) u84 84)⟩⟩,⟨⟨⟨Z139,Z6006,Z139,Z139⟩,(R Z1249 u84 84),(R u109 Z2313 109),Z3708⟩,⟨⟨(R u40 Z369 40),Z6366,(R u40 Z369 40),(R u40 Z369 40)⟩,(R u29 Z1474 29),(R u49 Z2576 49),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z563,Z7826,Z563,Z563⟩,Z1758,Z2871,Z5211⟩,⟨(R (R Z984 u81 81) u84 84),(R u109 Z2115 109),(R u124 Z3307 124),(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5597 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1140,Z2185,Z3455⟩,⟨⟨(R u65 Z227 65),Z6106,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1347,(R u109 Z2362 109),Z3800⟩,⟨⟨Z478,Z6498,Z478,Z478⟩,(R u93 Z1527 93),(R Z2649 u60 60),Z5006⟩,⟨(R Z617 u80 80),(R u40 Z1824 40),(R u126 (R u124 Z2985 124) 126),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5711,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1195,Z2238,Z3533⟩,⟨⟨(R Z298 u102 102),Z6190,(R Z298 u102 102),(R Z298 u102 102)⟩,Z1407,(R (R Z2485 u80 80) u104 104),Z4741⟩,⟨⟨Z506,Z6651,Z506,Z506⟩,(R u29 Z1567 29),(R u38 Z2750 38),(R (R Z5074 u20 20) u84 84)⟩,⟨(R Z720 u80 80),(R Z1866 u104 104),(R u124 Z3082 124),(R (R Z5363 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5879,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1224 u20 20),(R u124 Z2276 124),Z3616⟩,⟨⟨(R u103 Z345 103),(R (R Z6306 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u124 Z1443 124),(R u49 Z2531 49),Z4802⟩,⟨⟨Z546,(R (R Z7306 u16 16) u80 80),Z546,Z546⟩,(R Z1653 u80 80),(R u103 Z2823 103),(R (R Z5147 u63 63) u127 127)⟩,⟨Z928,(R (R u103 Z2027 103) u104 104),(R u124 Z3104 124),Z5421⟩⟩,⟨⟨⟨(R Z165 u20 20),Z6030,(R Z165 u20 20),(R Z165 u20 20)⟩,(R u93 Z1281 93),(R u109 Z2318 109),Z3719⟩,⟨⟨Z391,Z6390,Z391,Z391⟩,(R u93 Z1485 93),(R u49 Z2587 49),Z4909⟩,⟨Z569,(R (R Z1763 u97 97) u102 102),(R Z2889 u104 104),Z5218⟩,⟨(R u29 Z1044 29),(R Z2133 u97 97),Z3320,(R (R Z5493 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5616 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1145,Z2197,Z3462⟩,⟨⟨Z261,Z6122,Z261,Z261⟩,Z1356,(R u45 Z2386 45),Z3830⟩,⟨⟨Z491,Z6542,Z491,Z491⟩,(R u93 Z1531 93),(R (R Z2654 u20 20) u60 60),(R (R Z5020 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u40 Z1830 40),(R u126 Z2989 126),(R (R Z5314 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5737 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1199,Z2242,Z3547⟩,⟨⟨(R Z323 u39 39),Z6218,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1411,(R u113 Z2506 113),Z4753⟩,⟨⟨Z510,(R (R Z6716 u16 16) u80 80),Z510,Z510⟩,(R u93 Z1590 93),(R u126 Z2771 126),Z5089⟩,⟨(R Z747 u16 16),(R u109 (R u103 Z1911 103) 109),(R u124 Z3087 124),(R (R Z5376 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5962,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1231,(R u124 Z2284 124),Z3620⟩,⟨⟨Z354,(R (R Z6326 u16 16) u80 80),Z354,Z354⟩,Z1451,(R u113 Z2552 113),Z4822⟩,⟨⟨Z551,(R (R Z7437 u16 16) u80 80),Z551,Z551⟩,(R Z1657 u80 80),Z2840,(R (R Z5182 u63 63) u127 127)⟩,⟨(R (R Z933 u81 81) u84 84),(R u40 (R u38 Z2042 38) 40),(R u126 (R Z3208 u125 125) 126),Z5432⟩⟩,⟨⟨⟨Z174,Z6046,Z174,Z174⟩,(R u93 Z1293 93),(R u109 Z2324 109),Z3737⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6410,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u93 Z1490 93),(R u49 Z2591 49),(R (R Z4936 u63 63) u127 127)⟩,⟨Z579,(R Z1789 u33 33),(R u113 Z2921 113),Z5236⟩,⟨(R u93 Z1082 93),Z2152,Z3351,(R (R Z5520 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5656,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1155,Z2210,Z3491⟩,⟨⟨Z275,Z6146,Z275,Z275⟩,Z1368,(R u109 Z2421 109),Z3868⟩,⟨⟨Z497,Z6562,Z497,Z497⟩,(R u126 (R u93 Z1535 93) 126),(R u124 Z2668 124),(R (R Z5046 u63 63) u127 127)⟩,⟨Z671,(R u40 Z1835 40),(R u124 Z3028 124),(R (R (R (R Z5326 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5770,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1205,Z2249,Z3575⟩,⟨⟨Z332,Z6254,Z332,Z332⟩,Z1416,(R u113 Z2512 113),(R (R Z4784 u20 20) u84 84)⟩,⟨⟨Z519,(R (R Z6934 u16 16) u80 80),Z519,Z519⟩,Z1606,(R Z2783 u102 102),(R (R Z5101 u63 63) u127 127)⟩,⟨(R Z773 u80 80),(R u40 (R u38 Z1937 38) 40),(R u124 Z3094 124),(R (R Z5397 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5986,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1241,(R u45 Z2298 45),Z3644⟩,⟨⟨(R u40 Z360 40),Z6350,(R u40 Z360 40),(R u40 Z360 40)⟩,(R Z1460 u84 84),(R u113 Z2556 113),Z4855⟩,⟨⟨Z559,(R (R Z7468 u16 16) u80 80),Z559,Z559⟩,(R Z1736 u33 33),(R u40 Z2859 40),(R (R Z5197 u20 20) u84 84)⟩,⟨(R (R Z960 u17 17) u20 20),(R u40 Z2050 40),(R u126 (R u124 Z3301 124) 126),Z5448⟩⟩,⟨⟨⟨Z185,Z6062,Z185,Z185⟩,Z1322,(R u45 Z2330 45),Z3759⟩,⟨⟨(R u65 Z434 65),Z6434,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1496 93),(R u113 Z2605 113),Z4954⟩,⟨(R Z588 u16 16),Z1799,(R Z2942 u125 125),Z5248⟩,⟨Z1107,Z2160,Z3357,Z5538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5571 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1121,Z2182,Z3451⟩,⟨⟨(R u1 Z195 1),Z6090,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1343,(R u45 (R u38 Z2338 38) 45),Z3793⟩,⟨⟨Z471,Z6470,Z471,Z471⟩,(R u29 Z1505 29),(R u113 Z2616 113),Z4981⟩,⟨(R Z614 u80 80),(R Z1815 u97 97),(R u126 Z2978 126),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5692 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1177,Z2235,Z3527⟩,⟨⟨(R Z295 u102 102),(R (R Z6175 u16 16) u80 80),(R Z295 u102 102),(R Z295 u102 102)⟩,Z1395,(R Z2458 u16 16),Z4736⟩,⟨⟨Z502,Z6590,Z502,Z502⟩,(R u29 Z1556 29),(R u113 Z2714 113),Z5066⟩,⟨Z715,Z1852,(R Z3051 u127 127),(R (R Z5353 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5849 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1216,(R Z2268 u60 60),Z3613⟩,⟨⟨(R u103 Z341 103),(R (R Z6298 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,(R (R Z1439 u20 20) u60 60),(R u49 Z2525 49),(R (R Z4795 u20 20) u84 84)⟩,⟨⟨Z543,Z7250,Z543,Z543⟩,(R Z1630 u16 16),(R u103 Z2816 103),(R (R Z5137 u63 63) u127 127)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R u103 Z2024 103) u104 104),(R u124 Z3101 124),(R (R (R (R Z5411 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z141,Z6014,Z141,Z141⟩,(R Z1250 u84 84),(R u109 Z2314 109),Z3710⟩,⟨⟨(R u40 Z372 40),Z6374,(R u40 Z372 40),(R u40 Z372 40)⟩,(R u29 Z1477 29),(R u49 Z2577 49),Z4890⟩,⟨⟨Z565,Z7847,Z565,Z565⟩,(R (R Z1759 u97 97) u102 102),Z2879,Z5212⟩,⟨(R (R Z985 u81 81) u84 84),(R u109 Z2116 109),(R u124 Z3308 124),Z5469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5601,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1142,Z2186,Z3456⟩,⟨⟨Z244,(R (R Z6110 u16 16) u80 80),Z244,Z244⟩,Z1349,(R u126 (R u109 Z2365 109) 126),Z3818⟩,⟨⟨Z486,Z6506,Z486,Z486⟩,(R u93 Z1528 93),(R Z2651 u20 20),(R (R Z5011 u63 63) u127 127)⟩,⟨Z618,(R u40 Z1825 40),(R u124 Z2986 124),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5713,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1196,Z2239,Z3540⟩,⟨⟨(R Z299 u102 102),Z6194,(R Z299 u102 102),(R Z299 u102 102)⟩,Z1408,(R u49 Z2490 49),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z507,Z6658,Z507,Z507⟩,(R u93 Z1580 93),(R u126 Z2762 126),(R (R Z5078 u20 20) u84 84)⟩,⟨(R Z721 u80 80),(R Z1867 u104 104),(R u124 Z3083 124),(R (R Z5367 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5907,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1227 u20 20),Z2277,Z3617⟩,⟨⟨(R u103 Z346 103),(R (R Z6310 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1445,(R u49 Z2532 49),Z4809⟩,⟨⟨Z547,(R (R Z7416 u16 16) u80 80),Z547,Z547⟩,Z1654,(R u103 Z2829 103),Z5150⟩,⟨(R (R Z930 u81 81) u84 84),(R (R u103 Z2028 103) u104 104),(R u126 (R Z3205 u125 125) 126),Z5424⟩⟩,⟨⟨⟨(R Z166 u20 20),Z6034,(R Z166 u20 20),(R Z166 u20 20)⟩,(R u93 Z1286 93),(R u109 Z2319 109),Z3722⟩,⟨⟨(R Z400 u80 80),Z6394,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u93 Z1486 93),(R u49 Z2588 49),Z4911⟩,⟨Z573,Z1765,(R Z2890 u104 104),(R (R Z5221 u63 63) u127 127)⟩,⟨(R u93 Z1070 93),Z2136,Z3327,Z5495⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5637 u63 63) u127 127),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1147,Z2198,Z3463⟩,⟨⟨(R u38 Z262 38),Z6130,(R u38 Z262 38),(R u38 Z262 38)⟩,Z1357,(R u45 Z2395 45),Z3854⟩,⟨⟨Z492,Z6546,Z492,Z492⟩,(R u93 Z1532 93),(R u124 Z2659 124),Z5036⟩,⟨(R u109 (R u93 Z660 93) 109),(R u40 Z1831 40),(R u126 Z2990 126),(R (R Z5317 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5742 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1201,Z2243,Z3564⟩,⟨⟨Z328,(R (R Z6234 u16 16) u80 80),Z328,Z328⟩,Z1412,(R u113 Z2507 113),Z4764⟩,⟨⟨Z511,(R (R Z6781 u16 16) u80 80),Z511,Z511⟩,(R u93 Z1591 93),Z2773,Z5090⟩,⟨(R Z748 u16 16),(R u109 (R u103 Z1912 103) 109),(R u124 Z3089 124),(R (R Z5377 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5970 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u124 Z2285 124),Z3633⟩,⟨⟨Z356,(R (R Z6330 u16 16) u80 80),Z356,Z356⟩,(R u124 Z1452 124),(R u113 Z2553 113),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨Z555,(R (R Z7443 u16 16) u80 80),Z555,Z555⟩,(R Z1658 u80 80),(R u40 Z2846 40),(R (R Z5189 u63 63) u127 127)⟩,⟨Z936,(R u40 (R u38 Z2044 38) 40),(R u126 (R Z3209 u125 125) 126),Z5433⟩⟩,⟨⟨⟨Z176,Z6050,Z176,Z176⟩,(R Z1304 u81 81),(R u109 Z2326 109),Z3741⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6414,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u93 Z1491 93),(R u113 Z2602 113),(R (R Z4940 u20 20) u84 84)⟩,⟨Z580,(R u103 Z1796 103),(R u113 Z2927 113),Z5237⟩,⟨(R u93 Z1083 93),Z2156,Z3352,Z5522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5659,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1158,Z2211,Z3495⟩,⟨⟨Z276,Z6154,Z276,Z276⟩,Z1380,(R u109 (R u103 Z2423 103) 109),Z3875⟩,⟨⟨Z498,Z6566,Z498,Z498⟩,(R u126 (R u93 Z1536 93) 126),(R u124 Z2671 124),Z5047⟩,⟨(R Z694 u16 16),(R u40 Z1836 40),(R u124 Z3029 124),(R (R Z5336 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5773 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1209,Z2253,Z3585⟩,⟨⟨(R u103 Z333 103),Z6258,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1419,(R u113 Z2515 113),(R (R Z4785 u20 20) u84 84)⟩,⟨⟨Z522,(R (R Z6945 u16 16) u80 80),Z522,Z522⟩,Z1624,(R (R Z2808 u39 39) u63 63),(R (R Z5114 u63 63) u127 127)⟩,⟨(R Z774 u80 80),(R u40 (R u38 Z1940 38) 40),(R u124 Z3095 124),(R (R Z5399 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5990,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1242,(R u45 Z2304 45),Z3645⟩,⟨⟨(R u40 Z363 40),Z6354,(R u40 Z363 40),(R u40 Z363 40)⟩,(R u29 Z1468 29),(R u113 Z2557 113),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z560,(R (R Z7473 u16 16) u80 80),Z560,Z560⟩,Z1752,(R u40 Z2860 40),(R (R (R (R Z5207 u20 20) u63 63) u84 84) u127 127)⟩,⟨Z979,(R u40 (R Z2055 u39 39) 40),(R u126 (R u124 Z3302 124) 126),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6066,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1327,(R u45 (R u38 Z2331 38) 45),Z3760⟩,⟨⟨(R u65 Z440 65),Z6438,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R u93 Z1499 93) u125 125),(R u113 Z2612 113),Z4956⟩,⟨(R Z591 u16 16),Z1800,Z2946,(R (R Z5257 u63 63) u127 127)⟩,⟨Z1116,Z2162,Z3359,(R (R Z5541 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5576 u63 63) u127 127),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1131,Z2183,Z3452⟩,⟨⟨(R u65 Z221 65),Z6094,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1344,(R u126 (R u109 Z2358 109) 126),Z3794⟩,⟨⟨Z472,Z6478,Z472,Z472⟩,(R u29 Z1506 29),(R u113 Z2617 113),(R (R Z4990 u63 63) u127 127)⟩,⟨Z615,Z1818,(R u126 (R u124 Z2983 124) 126),Z5270⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5697 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2236,Z3528⟩,⟨⟨(R Z296 u102 102),Z6178,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1400,(R Z2482 u104 104),Z4737⟩,⟨⟨Z503,Z6594,Z503,Z503⟩,(R u29 Z1564 29),(R Z2731 u125 125),(R (R Z5072 u63 63) u127 127)⟩,⟨(R Z718 u80 80),Z1858,(R u124 Z3079 124),(R (R Z5359 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5856 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1217,(R u124 Z2271 124),Z3614⟩,⟨⟨(R u103 Z342 103),(R (R Z6302 u16 16) u80 80),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1440,(R u49 Z2526 49),(R (R (R (R Z4798 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z544,Z7277,Z544,Z544⟩,(R Z1631 u16 16),(R u103 Z2819 103),Z5141⟩,⟨Z926,(R (R u103 Z2025 103) u104 104),(R u124 Z3102 124),(R (R (R (R Z5414 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z6018,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1251,(R u109 Z2315 109),Z3715⟩,⟨⟨Z380,Z6378,Z380,Z380⟩,(R u29 Z1483 29),(R u49 Z2578 49),(R (R Z4893 u63 63) u127 127)⟩,⟨Z567,(R (R Z1761 u97 97) u102 102),Z2881,Z5215⟩,⟨(R (R Z986 u81 81) u84 84),(R u109 Z2121 109),Z3318,(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5607 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1143,Z2188,Z3458⟩,⟨⟨Z247,Z6114,Z247,Z247⟩,Z1354,Z2382,Z3823⟩,⟨⟨Z488,Z6518,Z488,Z488⟩,(R u93 Z1529 93),(R (R Z2652 u20 20) u60 60),Z5014⟩,⟨(R u45 (R u29 Z628 29) 45),Z1828,(R u124 Z2987 124),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5716 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1197,Z2240,Z3545⟩,⟨⟨Z300,Z6198,Z300,Z300⟩,Z1409,(R u49 Z2491 49),Z4751⟩,⟨⟨Z508,Z6694,Z508,Z508⟩,(R u93 Z1581 93),Z2764,(R (R Z5084 u20 20) u84 84)⟩,⟨Z722,(R Z1869 u104 104),(R u124 Z3085 124),(R (R (R (R Z5372 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5954,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1229,(R u124 Z2278 124),Z3618⟩,⟨⟨Z347,(R (R Z6314 u16 16) u80 80),Z347,Z347⟩,(R u124 Z1446 124),(R u113 Z2549 113),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z548,(R (R Z7427 u16 16) u80 80),Z548,Z548⟩,(R Z1655 u80 80),(R u103 Z2832 103),(R (R Z5156 u63 63) u127 127)⟩,⟨(R (R Z931 u81 81) u84 84),(R u103 Z2029 103),(R u126 (R Z3206 u125 125) 126),Z5427⟩⟩,⟨⟨⟨(R Z167 u20 20),Z6038,(R Z167 u20 20),(R Z167 u20 20)⟩,(R u93 Z1287 93),(R u109 Z2321 109),Z3729⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6398,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u93 Z1487 93),(R u49 Z2589 49),(R (R Z4920 u63 63) u127 127)⟩,⟨Z574,(R (R Z1786 u33 33) u39 39),(R Z2891 u104 104),Z5224⟩,⟨(R u93 Z1076 93),Z2150,Z3337,(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5642 u63 63) u127 127),Z35,Z35⟩,Z1148,Z2199,Z3488⟩,⟨⟨(R u38 Z263 38),Z6134,(R u38 Z263 38),(R u38 Z263 38)⟩,Z1359,(R u109 (R u103 Z2410 103) 109),Z3861⟩,⟨⟨Z495,Z6554,Z495,Z495⟩,(R u126 (R u93 Z1533 93) 126),Z2660,Z5038⟩,⟨(R u109 (R u93 Z663 93) 109),Z1832,(R u126 Z2991 126),(R (R Z5320 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5743,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1203,Z2246,Z3570⟩,⟨⟨(R u103 Z330 103),Z6238,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1413,(R u113 Z2508 113),(R (R Z4767 u63 63) u127 127)⟩,⟨⟨Z512,(R (R Z6792 u16 16) u80 80),Z512,Z512⟩,(R u93 Z1593 93),(R u126 Z2775 126),Z5092⟩,⟨(R Z771 u80 80),(R u40 (R u38 Z1925 38) 40),(R u124 Z3092 124),(R (R Z5378 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5974,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u124 Z2288 124),Z3641⟩,⟨⟨(R u40 Z357 40),(R (R Z6334 u16 16) u80 80),(R u40 Z357 40),(R u40 Z357 40)⟩,(R u124 Z1455 124),(R u113 Z2554 113),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z556,(R (R Z7452 u16 16) u80 80),Z556,Z556⟩,Z1712,Z2847,(R (R Z5194 u20 20) u84 84)⟩,⟨(R (R Z957 u17 17) u20 20),(R u40 (R u38 Z2045 38) 40),Z3264,Z5439⟩⟩,⟨⟨⟨Z178,Z6054,Z178,Z178⟩,Z1307,(R (R u109 Z2328 109) u125 125),Z3756⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6422,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u93 Z1493 93),(R u113 Z2603 113),(R (R Z4945 u20 20) u84 84)⟩,⟨Z581,(R u103 Z1797 103),(R u113 Z2928 113),Z5240⟩,⟨(R Z1091 u81 81),Z2158,Z3353,Z5526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5662 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1160,Z2214,Z3498⟩,⟨⟨Z284,Z6162,Z284,Z284⟩,Z1381,Z2435,Z3881⟩,⟨⟨Z499,Z6574,Z499,Z499⟩,Z1553,(R Z2677 u84 84),(R (R Z5053 u63 63) u127 127)⟩,⟨(R Z695 u16 16),(R u40 Z1837 40),(R u124 Z3033 124),(R (R (R (R Z5339 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5778 u63 63) u127 127),Z88,Z88⟩,Z1210,Z2255,Z3589⟩,⟨⟨Z334,Z6278,Z334,Z334⟩,Z1425,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4786 u20 20) u84 84)⟩,⟨⟨Z531,Z6994,Z531,Z531⟩,(R Z1627 u16 16),(R Z2810 u39 39),Z5117⟩,⟨Z776,(R u103 Z2016 103),(R u124 Z3098 124),(R (R (R (R Z5402 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1243,(R u45 Z2305 45),Z3649⟩,⟨⟨Z365,Z6358,Z365,Z365⟩,(R u29 Z1469 29),(R u113 Z2558 113),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z561,(R (R Z7487 u16 16) u80 80),Z561,Z561⟩,Z1753,Z2867,Z5209⟩,⟨Z980,(R u45 Z2084 45),(R u126 (R u124 Z3303 124) 126),Z5457⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6074,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1330,(R u45 Z2333 45),Z3762⟩,⟨⟨(R u65 Z447 65),Z6442,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u29 Z1501 29),(R u113 Z2613 113),(R (R Z4965 u63 63) u127 127)⟩,⟨Z593,(R u103 Z1808 103),(R u126 (R u124 Z2973 124) 126),Z5261⟩,⟨Z1117,Z2171,Z3385,Z5545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5583 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1134,Z2184,Z3454⟩,⟨⟨(R u65 Z226 65),Z6098,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1345,(R u126 (R u109 Z2361 109) 126),Z3799⟩,⟨⟨Z475,Z6494,Z475,Z475⟩,(R u29 Z1508 29),Z2626,(R (R Z5001 u63 63) u127 127)⟩,⟨(R Z616 u80 80),Z1822,(R u126 (R u124 Z2984 124) 126),Z5271⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5704 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1193,Z2237,Z3531⟩,⟨⟨(R Z297 u102 102),Z6182,(R Z297 u102 102),(R Z297 u102 102)⟩,Z1406,(R Z2484 u80 80),Z4738⟩,⟨⟨Z504,Z6638,Z504,Z504⟩,(R u29 Z1565 29),Z2734,(R (R Z5073 u20 20) u84 84)⟩,⟨(R Z719 u80 80),(R Z1865 u104 104),(R u124 Z3080 124),(R (R (R (R Z5362 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5859 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1221,Z2272,Z3615⟩,⟨⟨(R u103 Z344 103),(R (R Z6303 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1442,(R u49 Z2530 49),Z4799⟩,⟨⟨Z545,(R (R Z7300 u16 16) u80 80),Z545,Z545⟩,(R Z1632 u16 16),Z2820,Z5144⟩,⟨Z927,(R (R u103 Z2026 103) u104 104),(R u124 Z3103 124),Z5420⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6022,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u29 Z1255 29),(R u109 Z2317 109),Z3716⟩,⟨⟨Z385,Z6386,Z385,Z385⟩,(R u93 Z1484 93),(R u49 Z2579 49),(R (R Z4900 u63 63) u127 127)⟩,⟨Z568,(R Z1762 u97 97),(R Z2887 u104 104),Z5216⟩,⟨(R Z988 u81 81),(R u109 Z2122 109),Z3319,Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5610,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1144,Z2189,Z3460⟩,⟨⟨Z255,Z6118,Z255,Z255⟩,Z1355,(R u45 Z2383 45),Z3825⟩,⟨⟨Z489,Z6534,Z489,Z489⟩,(R u126 (R u93 Z1530 93) 126),(R (R Z2653 u20 20) u60 60),Z5017⟩,⟨(R u45 (R u29 Z634 29) 45),(R u40 Z1829 40),(R u124 Z2988 124),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5733,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1198,Z2241,Z3546⟩,⟨⟨Z308,Z6206,Z308,Z308⟩,Z1410,(R u49 Z2495 49),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z509,Z6698,Z509,Z509⟩,(R u93 Z1582 93),(R u126 Z2769 126),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩,⟨(R Z746 u16 16),(R Z1870 u104 104),(R u124 Z3086 124),(R (R Z5375 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5958,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1230,(R u124 Z2282 124),Z3619⟩,⟨⟨Z353,(R (R Z6322 u16 16) u80 80),Z353,Z353⟩,(R u124 Z1449 124),(R u113 Z2551 113),Z4815⟩,⟨⟨Z550,(R (R Z7431 u16 16) u80 80),Z550,Z550⟩,(R Z1656 u80 80),(R Z2835 u127 127),(R (R Z5177 u63 63) u127 127)⟩,⟨(R (R Z932 u81 81) u84 84),(R u40 (R u38 Z2041 38) 40),(R u126 (R Z3207 u125 125) 126),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨Z172,(R (R Z6042 u16 16) u80 80),Z172,Z172⟩,(R u93 Z1292 93),(R u109 Z2322 109),Z3733⟩,⟨⟨(R Z402 u104 104),Z6402,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u93 Z1489 93),(R u49 Z2590 49),(R (R Z4921 u20 20) u84 84)⟩,⟨Z575,(R (R Z1788 u33 33) u39 39),(R Z2892 u104 104),(R (R Z5234 u63 63) u127 127)⟩,⟨(R u93 Z1077 93),Z2151,Z3339,(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5649 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1154,Z2209,Z3489⟩,⟨⟨(R u38 Z267 38),Z6142,(R u38 Z267 38),(R u38 Z267 38)⟩,Z1360,(R u109 (R u103 Z2419 103) 109),Z3866⟩,⟨⟨Z496,Z6558,Z496,Z496⟩,(R u93 Z1534 93),(R u124 Z2665 124),(R (R Z5041 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1833,Z2999,(R (R Z5323 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5749 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1204,Z2247,Z3572⟩,⟨⟨Z331,Z6242,Z331,Z331⟩,Z1414,(R u113 Z2511 113),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z518,(R (R Z6917 u16 16) u80 80),Z518,Z518⟩,(R Z1604 u127 127),(R u126 Z2778 126),Z5098⟩,⟨(R Z772 u80 80),(R u40 (R u38 Z1936 38) 40),(R u124 Z3093 124),(R (R (R (R Z5381 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5978,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1237,Z2290,Z3642⟩,⟨⟨Z359,(R (R Z6342 u16 16) u80 80),Z359,Z359⟩,(R u124 Z1458 124),(R u113 Z2555 113),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨Z557,(R (R Z7454 u16 16) u80 80),Z557,Z557⟩,(R u38 Z1723 38),(R u40 Z2850 40),(R (R Z5196 u20 20) u84 84)⟩,⟨(R (R Z959 u17 17) u20 20),(R u40 Z2049 40),Z3284,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,Z6058,Z182,Z182⟩,Z1321,Z2329,Z3758⟩,⟨⟨(R u1 Z408 1),Z6426,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1494 93),(R u113 Z2604 113),(R (R (R (R Z4951 u20 20) u63 63) u84 84) u127 127)⟩,⟨Z585,(R u103 Z1798 103),(R u113 Z2934 113),(R (R Z5246 u63 63) u127 127)⟩,⟨Z1095,Z2159,Z3355,(R (R Z5531 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5666,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1165,Z2223,Z3501⟩,⟨⟨Z285,Z6170,Z285,Z285⟩,Z1383,(R u40 Z2443 40),Z4733⟩,⟨⟨Z500,Z6578,Z500,Z500⟩,(R u29 Z1554 29),(R u113 Z2708 113),Z5058⟩,⟨Z696,Z1846,(R u124 Z3034 124),(R (R Z5348 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5785 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1211,Z2260,Z3591⟩,⟨⟨(R u103 Z335 103),Z6282,(R u103 Z335 103),(R u103 Z335 103)⟩,(R (R Z1437 u20 20) u60 60),Z2522,(R (R Z4789 u20 20) u84 84)⟩,⟨⟨Z539,Z7021,Z539,Z539⟩,Z1628,(R (R Z2811 u39 39) u63 63),Z5123⟩,⟨Z883,(R u103 Z2021 103),(R u124 Z3099 124),(R (R (R (R Z5407 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6002,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1247,(R u45 Z2312 45),Z3691⟩,⟨⟨(R u40 Z366 40),Z6362,(R u40 Z366 40),(R u40 Z366 40)⟩,(R u29 Z1470 29),Z2574,Z4885⟩,⟨⟨Z562,Z7762,Z562,Z562⟩,Z1754,Z2868,Z5210⟩,⟨(R (R Z983 u81 81) u84 84),(R u109 Z2110 109),(R u126 Z3305 126),Z5460⟩⟩,⟨⟨⟨(R Z192 u84 84),Z6078,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1335,(R u45 (R u38 Z2334 38) 45),Z3763⟩,⟨⟨Z455,Z6454,Z455,Z455⟩,(R u29 Z1502 29),(R u113 Z2614 113),Z4969⟩,⟨Z594,(R u103 Z1809 103),(R u124 Z2975 124),Z5262⟩,⟨Z1118,Z2177,Z3434,(R (R Z5550 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16138 ok16138)
