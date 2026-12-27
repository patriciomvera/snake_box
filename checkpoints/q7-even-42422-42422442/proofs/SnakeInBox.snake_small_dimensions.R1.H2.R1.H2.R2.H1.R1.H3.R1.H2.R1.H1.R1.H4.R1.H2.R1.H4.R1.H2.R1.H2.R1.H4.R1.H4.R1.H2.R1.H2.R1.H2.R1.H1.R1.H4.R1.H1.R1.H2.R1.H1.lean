import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326231) (lf 8707745986390446866446) (lf 57349)) (node (lf 57727649128485) (lf 16107044899) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 7896026214343152943150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477))) (node (node (lf 4899282953) (lf 3408225) (lf 9076843001849941131286) (lf 4899282953)) (node (lf 8781505959783715651750) (lf 6641602571436743295004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758931085) (lf 9371864833728054919240) (lf 13758931085) (lf 13758931085)) (node (lf 110016824881924623227781164) (lf 972885282054144068) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 47832447000599) (lf 900809545872900120) (lf 9076626843361478115376) (lf 47832447000599)) (node (lf 93694038668630720082395158) (lf 900819985864507422) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415303) (lf 1130533257969762312) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896979) (lf 7969633025762309292040) (lf 7986896979) (lf 7986896979))) (node (node (lf 4362330141) (lf 138551552344104) (lf 9003056061838852423768) (lf 4362330141)) (node (lf 8389107765) (lf 1008911876090232872) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 1153006726288506894) (lf 15101305037) (lf 15101305037)) (node (lf 70927023792239) (lf 7969633027961332547596) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1597575) (lf 3326247) (lf 1044925280483049492) (lf 1597575)) (node (lf 8633859947400709554314) (lf 8264843990133075312664) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 1130522264866586662) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888523) (lf 3244397) (lf 7969822192339821985828) (lf 24740957888523)) (node (lf 3288703017) (lf 8265006121918684200988) (lf 3288703017) (lf 3288703017)) (node (lf 13624729743) (lf 9298113888429124780108) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574827) (lf 1130531063107223622) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7896026202252887867526) (lf 918841536836894748) (lf 9002983982254581809200) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 963886874261880862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 747682759690207244) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104664330421) (lf 8707601867903835865096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 319523) (lf 11544059948) (lf 9076897092324469669996) (lf 319523)) (node (lf 4362592303) (lf 1008922871206674472) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 127553751547924) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841377) (lf 6494001588452941152268) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630683653) (lf 3522875) (lf 1098986069003108372) (lf 4630683653)) (node (lf 103915728511117) (lf 8264952076524132401176) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 105565330604086) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227529) (lf 1130511270421233712) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 9076843009546522525732) (lf 7527046286980775231620)) (node (lf 131954281685164) (lf 9371954881531346681884) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430150867) (lf 138553498501216) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202605) (lf 1062977065811017832) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 48929945329673) (lf 105564055535646) (lf 7969885253729721565240) (lf 48929945329673)) (node (lf 106115288703129) (lf 1144052852273938462) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905638600) (lf 1071941932861472780) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 9445525674049088651272) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229436549) (lf 1144014371850010678) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362543153) (lf 7527055302971760164908) (lf 4362543153) (lf 4362543153)) (node (lf 827459) (lf 1130500273559961622) (lf 827459) (lf 827459)) (node (lf 141304224555201) (lf 8560172032700990390284) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2617434119) (lf 3293511) (lf 7969732112650693017622) (lf 2617434119)) (node (lf 61026049777679) (lf 864776894657314844) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 139650191573046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1130511270958104632) (lf 1925227) (lf 1925227))) (node (node (lf 401417) (lf 3441021) (lf 8707691956389057855526) (lf 401417)) (node (lf 93091568025198314593337364) (lf 1080958476085461022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 1130493675550572552) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194345) (lf 1153059509154873452) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269787) (lf 109962102112296) (lf 8707836088069808390212) (lf 1269787)) (node (lf 1564843) (lf 1080959575597105192) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130500273023090702) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 8707836055084459556872) (lf 2072701) (lf 2072701))) (node (node (lf 1035927981531652258) (lf 13691543628) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620096901296) (lf 7822320301741961707564) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 1153059503383511062) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 9076473702282449567758) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548871) (lf 3473695) (lf 8707836058382994440206) (lf 548871)) (node (lf 31339370061833) (lf 1135039060579942512) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 8265006131814288850990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1130538757407031332) (lf 15906676901) (lf 15906676901))) (node (node (lf 83572078723204) (lf 3195235) (lf 7231871364596804927524) (lf 83572078723204)) (node (lf 8781505959233624260750) (lf 8264916049926136627228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 9298113886230101524552) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1062957274601717828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84022336846697872777953286) (lf 10939990040) (lf 8560172052492199690288) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 918839882200645662) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 675614712372822024) (lf 16577880275) (lf 16577880275))) (node (node (lf 532511) (lf 783720904101576748) (lf 8781713156148537688168) (lf 532511)) (node (lf 12953559221) (lf 1144019866924613672) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 90170355646484) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 1098955282677137420) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1044926379994693652) (lf 1335443)) (node (lf 59926672416781) (lf 83565568311320) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 8855355988668131672116) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167751181) (lf 3162479) (lf 9445561718239270469668) (lf 5167751181)) (node (lf 4362477609) (lf 109961632350236) (lf 4362477609) (lf 4362477609)) (node (lf 1679561) (lf 131955086458956) (lf 1679561) (lf 1679561)) (node (lf 140203907735787) (lf 1130537660177088582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1677910037) (lf 1008895937198424092) (lf 8781695110963702595632) (lf 1677910037)) (node (lf 35737953558581) (lf 1135023662652096542) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691760790363645214744) (lf 828747552983023628) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1135041812513849524) (lf 6789149491433807593480) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1368227) (lf 864786796906020910) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 14362001448) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 130852286480404) (lf 1843297) (lf 1843297)) (node (lf 70927023611969) (lf 7969786150348663422988) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 1062958370958917652) (lf 13221568645)) (node (lf 130303739076749) (lf 7822320290746845429784) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125705) (lf 112162400469046) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282160193960349040680) (lf 1130522265537675312) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3154370575) (lf 3211639) (lf 9076897052742051069988) (lf 3154370575)) (node (lf 12148170899) (lf 139648446742556) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 139654889193596) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202545) (lf 1099005862830047336) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5973155865) (lf 123156241842206) (lf 9002983986652628320312) (lf 5973155865)) (node (lf 516157) (lf 918828887084204072) (lf 516157) (lf 516157)) (node (lf 761931) (lf 1107970729880502284) (lf 761931) (lf 761931)) (node (lf 1144050111280365750) (lf 7305793433487435923464) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1026919682161262724) (lf 13087801408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691389105) (lf 7527082324569524437036) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 1130512368188047382) (lf 1892581) (lf 1892581)) (node (lf 1157564759124213952) (lf 8707754992490189996044) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 6789194535126662774806) (lf 10134560903)) (node (lf 91277957943850287122169870) (lf 10469228572) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1925323) (lf 112163071557696) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 1130522266074546232) (lf 15906726059) (lf 15906726059))) (node (node (lf 945853788618670227) (lf 3359103) (lf 7969885243834116915238) (lf 945853788618670227)) (node (lf 846777897163571364) (lf 864786790262095902) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1098997070630109380) (lf 1130500272620437512) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303419347177) (lf 1130538762373087342) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269907) (lf 123151745089571) (lf 9076843027138708570180) (lf 1269907)) (node (lf 1466523) (lf 819754091852234792) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1130512367651176462) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419804) (lf 8781695088973470040072) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 26940786663461) (lf 963886881576763476) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1130500274499485732) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 6494001589552452780046) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 9076861011850404134926) (lf 1106053)) (node (lf 1400875) (lf 17046986878) (lf 1400875) (lf 1400875)) (node (lf 12027736542807803314182) (lf 8855446057362144362542) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 1130500274633703462) (lf 1892455) (lf 1892455))) (node (node (lf 109961364447366) (lf 3178857) (lf 9002758795676143108132) (lf 109961364447366)) (node (lf 3288719405) (lf 7822230220953321111580) (lf 3288719405) (lf 3288719405)) (node (lf 1958091) (lf 123158724870216) (lf 1958091) (lf 1958091)) (node (lf 130307497500845) (lf 1130537660042870852) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118207768879251) (lf 107212853018652) (lf 7969885249331675054128) (lf 118207768879251)) (node (lf 135802102669479) (lf 12885426206) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1153059502443986952) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 1062924286098046984) (lf 2007157) (lf 2007157))) (node (node (lf 6509797401) (lf 900814494413422636) (lf 9003083092232709718120) (lf 6509797401)) (node (lf 12685058221) (lf 1080973869248479272) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 96767425511444) (lf 16980353181) (lf 16980353181)) (node (lf 141304358887647) (lf 8559964867118130970636) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3424565) (lf 1153018270220419092) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 10200793112) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745221) (lf 8855446060660679245876) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3309935) (lf 7969885242734605287460) (lf 95118293049477)) (node (lf 91882494649641645491191848) (lf 9298077833243826683932) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1974473) (lf 131955623329876) (lf 1974473) (lf 1974473)) (node (lf 16175194287) (lf 1130531064315183192) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910025) (lf 1134996726765027356) (lf 9076861030542101807152) (lf 1677910025)) (node (lf 35737953542185) (lf 15033171998) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764505) (lf 891797947766325260) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023543) (lf 9002758780282980319240) (lf 2023543) (lf 2023543))) (node (node (lf 29140078370853) (lf 1135002774548742190) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 1144037459110920232) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 135250333057044) (lf 15101305049) (lf 15101305049)) (node (lf 70926084087873) (lf 9076590794773249785868) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1062968266563715092) (lf 1105927)) (node (lf 8707709976289488486540) (lf 7896161310237346398232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13490495625) (lf 117659958689846) (lf 13490495625) (lf 13490495625)) (node (lf 13282160193960214593576) (lf 1130533260654116912) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 122893) (lf 3309943) (lf 8560081975002093977638) (lf 122893)) (node (lf 16308920467) (lf 105557411561502) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084153393) (lf 1153049058358591592) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 119309428007063) (lf 138549404860446) (lf 9445795916415010439224) (lf 119309428007063)) (node (lf 417835) (lf 1080958476085461032) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 85221680775182) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 9002893888271801679880) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952419553314) (lf 963880284506996808) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 141300197728441) (lf 98967589650476) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 1130531059885998102) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 9076770938758344933388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 9445525681745670045718) (lf 11208351879)) (node (lf 105015240155303) (lf 810733698323644444) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 117660629778496) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1130533261190987832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 8707908129171172032550) (lf 83417800140907063963435012)) (node (lf 1098981675319574692) (lf 1135002771930857502) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426915254343) (lf 1130511267736879112) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347121) (lf 1153059509691744372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120956816408716) (lf 131948912074792) (lf 8707836089169320017990) (lf 120956816408716)) (node (lf 2056347) (lf 12080021544) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130531059349127182) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 8781713103371979554824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31339370061863) (lf 1080981571400237142) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 117659287601196) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 891802896575283236) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 7969786151448175050766) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1062931982679457812) (lf 1597573)) (node (lf 15772000427) (lf 6346382606463792283672) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 131953073193006) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 1130511269750145062) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 3309929) (lf 8707655926492527198244) (lf 11476770955)) (node (lf 4362477615) (lf 7822239228152575868956) (lf 4362477615) (lf 4362477615)) (node (lf 1630351) (lf 138551887888456) (lf 1630351) (lf 1630351)) (node (lf 9298240007368015970476) (lf 1153059506470518852) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782145159) (lf 864780749122306076) (lf 9076689893756261417008) (lf 118209782145159)) (node (lf 135801968320663) (lf 1008918473160097822) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 137998104690700) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781667380) (lf 6493992579054663139336) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 532505) (lf 1008900885470511148) (lf 9445831971600308535400) (lf 532505)) (node (lf 16980091053) (lf 954875276826345512) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 107762541953044) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099197104318) (lf 7231862344203410636812) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 1044936275599491092) (lf 1409392645)) (node (lf 130304007577771) (lf 10200875032) (lf 130304007577771) (lf 130304007577771)) (node (lf 12101532535098123517960) (lf 9298239976024551850036) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15503777959) (lf 1153059504457252902) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 3457393) (lf 8707836070477622345764) (lf 774704907278172292)) (node (lf 132504104607917) (lf 117658213859356) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079629) (lf 131955757547606) (lf 16175079629) (lf 16175079629)) (node (lf 17114718383) (lf 1130534362850115672) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677893641) (lf 13086556190) (lf 9445840948013237714992) (lf 1677893641)) (node (lf 11511056563710483300376) (lf 1135039055815114782) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 123709622493385) (lf 1044920335097200652) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975031351) (lf 7969786148149640167432) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274414894044026257412) (lf 1008905283517022260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 16912449576) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 738675561106538518) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358904033) (lf 9002839847275296391180) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 1108013059601661972) (lf 4764803079)) (node (lf 26941189316623) (lf 138548666662936) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638143177) (lf 9298167919530025418806) (lf 15638143177) (lf 15638143177)) (node (lf 1080992019110461640) (lf 1107982275759226928) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 401423) (lf 3219847) (lf 9445525690541763067942) (lf 401423)) (node (lf 31339638464533) (lf 327710) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 137997836255240) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 1099008061853302892) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118759605084310) (lf 95668450738216) (lf 8707755023276515573828) (lf 118759605084310)) (node (lf 1548459) (lf 819750793317302312) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 1130493675953225742) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 8707754990291166740488) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 1135017070347386952) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445602264933595545776) (lf 8265006130714777223212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 1098963531296833558) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 8781713105571002810380) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3342681) (lf 7969885235038023893014) (lf 13356032135)) (node (lf 131403519221903) (lf 954848888546983964) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285601103884) (lf 138551351017536) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630630988) (lf 1130538758749208632) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840616371656237060) (lf 734172511369134104) (lf 9076861025044543668262) (lf 83418980840616371656237060)) (node (lf 65424767508519) (lf 1080962874132037662) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1130522262853320712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175145137) (lf 9002641686692668473352) (lf 16175145137) (lf 16175145137))) (node (node (lf 34636696838159) (lf 548904) (lf 9076843028238220197958) (lf 34636696838159)) (node (lf 4362575917) (lf 1008906378532012072) (lf 4362575917) (lf 4362575917)) (node (lf 8389369941) (lf 1130534357884059662) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345131196) (lf 9445804897225986129928) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57728185999399) (lf 15033720928) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 1044925283906158628) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 7969822180245194080270) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 7969885230639977381902) (lf 155653)) (node (lf 31338833158153) (lf 16107462768) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 8264961095818015064110) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241445) (lf 1130534359360454692) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 9076861016248450646038) (lf 79791760605869319544422404)) (node (lf 8781442908838841073806) (lf 7379472334386467536924) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832738445) (lf 7896161336625625464904) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 1130522266879852612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 30238650327059) (lf 900827138058944536) (lf 9445561724836340236336) (lf 30238650327059)) (node (lf 93696104730989123407855654) (lf 963870381587218462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441649815) (lf 1071941932593037320) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896691) (lf 8559928836122088685576) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509813789) (lf 139646432772131) (lf 9076843038133824847960) (lf 6509813789)) (node (lf 4094009373) (lf 1080969471201902632) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1153059502846640142) (lf 16980386013) (lf 16980386013)) (node (lf 69826975227999) (lf 8559928838321111941132) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1204363) (lf 3375405) (lf 882796790993436692) (lf 1204363)) (node (lf 1417261) (lf 8855139800492854706200) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217674763) (lf 3260781) (lf 8560118002699601379364) (lf 42334217674763)) (node (lf 62125695672361) (lf 105563585773596) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966907023) (lf 8855446073854818779212) (lf 14966907023) (lf 14966907023)) (node (lf 69826572574767) (lf 1062958374113345606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 963870386017198214) (lf 954870333855924252) (lf 9076770958549554233392) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 1008922871206674462) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332425) (lf 1130494775330652172) (lf 53332287332425) (lf 53332287332425)) (node (lf 134705544077493) (lf 9002749773083725561864) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 352291) (lf 13087637548) (lf 9445831973799331790956) (lf 352291)) (node (lf 4362592287) (lf 1080980466318344232) (lf 4362592287) (lf 4362592287)) (node (lf 1827031) (lf 138004279394324) (lf 1827031) (lf 1827031)) (node (lf 70927023841345) (lf 8707610877302113878028) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 1107993268392067092) (lf 4630814725)) (node (lf 130304812916909) (lf 98966247473176) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 7896107283534492270646) (lf 15638012103) (lf 15638012103)) (node (lf 57731139051561) (lf 891809493645049904) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 918828892453707908) (lf 3309941) (lf 9445777891021384646692) (lf 918828892453707908)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 139653010145376) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946225) (lf 1130533264412213352) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48932092846101) (lf 107215269134366) (lf 8560181064089500958776) (lf 48932092846101)) (node (lf 105565532897460) (lf 783720896249823272) (lf 105565532897460) (lf 105565532897460)) (node (lf 1008925627905638552) (lf 1130534357749841932) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140204310323383) (lf 7969822176946659196936) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 810742502000967812) (lf 1008911880586788928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 70922862534705) (lf 8264925065921484406828) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 1130504671606538262) (lf 942183) (lf 942183)) (node (lf 141303419248833) (lf 8707745985290935238668) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 9076536757075279380502) (lf 4764917767)) (node (lf 91276186993368266130636814) (lf 918820090991067164) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663051) (lf 8855337980866691924032) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 891813891691561016) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3473789) (lf 9445561719338782097446) (lf 1543675923)) (node (lf 101716973740197) (lf 11543085086) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 747682759421771784) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074417) (lf 1099009161364930670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 237595) (lf 109964249595944) (lf 9445705851019532632132) (lf 237595)) (node (lf 1564827) (lf 11677319208) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 828747553117241358) (lf 1728715) (lf 1728715)) (node (lf 70926889558125) (lf 9002983960264349253640) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1035923583015338118) (lf 1135019267223158860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 6125057700878335901710) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 8707908115977032499214) (lf 286739)) (node (lf 57728186064937) (lf 1144046259834699888) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8855301942174068244526) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1153011674963247140) (lf 16443547845) (lf 16443547845))) (node (node (lf 900803497552822404) (lf 3228003) (lf 7969741127546529169444) (lf 900803497552822404)) (node (lf 1450033) (lf 8855211860285916020764) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 8855401035659521736776) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091565) (lf 1130533261996294212) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84023517438318590189256710) (lf 89620666892316) (lf 8707746005082144538672) (lf 84023517438318590189256710)) (node (lf 105015777091751) (lf 954868679756480542) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1107970729612066824) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 828737101985120264) (lf 16577880243) (lf 16577880243))) (node (node (lf 794655) (lf 783720897659125804) (lf 9003074085033454960744) (lf 794655)) (node (lf 12953559213) (lf 954873077803057192) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 137999715434516) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 6493929530858903093260) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1098969576328445972) (lf 1597587)) (node (lf 59926403915789) (lf 774702701744472088) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745223) (lf 9298077846437966217268) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3211631) (lf 7305793448880598712356) (lf 42334217805837)) (node (lf 62126769446953) (lf 7822338307344378200092) (lf 62126769446953) (lf 62126769446953)) (node (lf 1843405) (lf 117661971955796) (lf 1843405) (lf 1843405)) (node (lf 16175194343) (lf 1130538759688732742) (lf 16175194343) (lf 16175194343))) (node (node (lf 13745439023113) (lf 1008913529384468508) (lf 9003056039848619868208) (lf 13745439023113)) (node (lf 31339772813353) (lf 14362001438) (lf 31339772813353) (lf 31339772813353)) (node (lf 12691792317210304249880) (lf 1130504670935449612) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1103514964915290292) (lf 7969741112153366380552) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400995) (lf 1008901984982138926) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 1080987063388209192) (lf 8523341879) (lf 8523341879)) (node (lf 12987084341976450695256) (lf 138004682096660) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 70926889525345) (lf 8560081960708442816524) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 1098987168514752532) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 7896107267041817853976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128106595147913) (lf 8265096208204882935862) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 1044931880975925296) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11745222791) (lf 3228023) (lf 9445831934216913190948) (lf 11745222791)) (node (lf 16308936883) (lf 94560953106462) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 137997836312584) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084186217) (lf 1130537662458789992) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 48932092846089) (lf 123158389325854) (lf 8707908139066776682552) (lf 48932092846089)) (node (lf 499755) (lf 954857684640038952) (lf 499755) (lf 499755)) (node (lf 778315) (lf 1130538755796418572) (lf 778315) (lf 778315)) (node (lf 1144050111280234678) (lf 7969876220142187741192) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 7822230229749414133804) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 972862741730230294) (lf 1925349) (lf 1925349)) (node (lf 9482770506746634698944) (lf 9076689873965052117004) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11208302727) (lf 3391829) (lf 7305703369191469744150) (lf 11208302727)) (node (lf 91277957943850287122137102) (lf 1134992876326076444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663115) (lf 9371864829330008408128) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 1044936279022436408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 3383707) (lf 8560181054193896308774) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 1008901980485435422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 828747552714588168) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175177961) (lf 1153059509289091182) (lf 16175177961) (lf 16175177961))) (node (node (lf 1269899) (lf 123156241842216) (lf 9076861041537218084932) (lf 1269899)) (node (lf 2056371) (lf 900818886352863272) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 972862741193359374) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658419772) (lf 9003056017858387312648) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338833174565) (lf 14228414548) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 828752501791981604) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 8560036925811680657422) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 9445804900524521013262) (lf 1138821)) (node (lf 3154485291) (lf 17047249022) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 828753601303609382) (lf 7449944167) (lf 7449944167))) (node (node (lf 109961364447364) (lf 3211625) (lf 9445480653445977653284) (lf 109961364447364)) (node (lf 62125695688749) (lf 8264952078723155656732) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663119) (lf 131954818023496) (lf 1663119) (lf 1663119)) (node (lf 9298240007368016167116) (lf 1107993270875504708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 100615582834823) (lf 774708756574732316) (lf 8560181059691454447664) (lf 100615582834823)) (node (lf 135802102669463) (lf 1135012667535654942) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 698136016963354636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329415253) (lf 7969669054559328321544) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 532509) (lf 918828892922937388) (lf 9076870068527682142312) (lf 532509)) (node (lf 12685058205) (lf 13422362664) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 138000520839188) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099734106334) (lf 9076473701182937939980) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 882806686598234132) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 900803493189976088) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166948361) (lf 123157382692916) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1107976778201088038) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 3342703) (lf 8560181053094384680996) (lf 112710479093893)) (node (lf 106114751783085) (lf 8265096193911231774748) (lf 106114751783085) (lf 106114751783085)) (node (lf 1974497) (lf 139652204838996) (lf 1974497) (lf 1974497)) (node (lf 17114718443) (lf 1062968269717995608) (lf 17114718443) (lf 17114718443))) (node (node (lf 5972893719) (lf 1135014318951071772) (lf 9445795912016963928112) (lf 5972893719)) (node (lf 31339638497305) (lf 1135030259721961502) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509769) (lf 1130512367516958732) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260759) (lf 6789194527430081380360) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 88255274414894044227608610) (lf 1144009973803499566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575607) (lf 16107044904) (lf 12953575607) (lf 12953575607)) (node (lf 141302345474265) (lf 138005219033108) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002353) (lf 7231952416195958210572) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1108004263508508692) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 123155503644696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 9371909859828724056118) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 1071953478740197424) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288457229) (lf 3342711) (lf 8707655927592038826022) (lf 3288457229)) (node (lf 8929043885775664726162) (lf 109955994943518) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 698136016694919176) (lf 64327403610133) (lf 64327403610133)) (node (lf 13577380161132323242032) (lf 1153059508886437992) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 119309428007049) (lf 138551552344094) (lf 9445804923614265196600) (lf 119309428007049)) (node (lf 94905178124558540946620442) (lf 11543085096) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 698140415144149006) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 9445615746041636225032) (lf 2056315) (lf 2056315))) (node (node (lf 88859811084653856798556166) (lf 1080973874818842696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 141300197728433) (lf 9297969755648862617644) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925351) (lf 1062934734277804054) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 8707908114877520871436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 7969822184643240591382) (lf 13355835527)) (node (lf 97318524477583) (lf 819740897712603164) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601153092) (lf 8855446067257749012544) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930605) (lf 1071957876786708536) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980732527781374738436) (lf 3539327) (lf 9003056034351061729318) (lf 83418980732527781374738436)) (node (lf 1098981675520925860) (lf 864790088797028382) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106488855) (lf 891797947497889800) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177905) (lf 1153059509825962102) (lf 16175177905) (lf 16175177905))) (node (node (lf 120958896808090) (lf 131954482479144) (lf 9445705852119044259910) (lf 120958896808090)) (node (lf 9224227824150015983770) (lf 864791188308672552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 1062934733740933134) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 9003074032256896827400) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26940786663433) (lf 14362632278) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943860034904130) (lf 8855446056262632734764) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 1130512369127571492) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 8560081961807954444302) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 882795691481792532) (lf 1138823)) (node (lf 11745452171) (lf 7084252369413516525592) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 891803996086911014) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3342697) (lf 9002803831672416895012) (lf 11476787339)) (node (lf 62126769446959) (lf 8264961085922410414108) (lf 62126769446959) (lf 62126769446959)) (node (lf 1958111) (lf 139651399532616) (lf 1958111) (lf 1958111)) (node (lf 9298226494919463764140) (lf 972886381565771846) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 819738705199775878) (lf 878307490923020316) (lf 9445624775231123537968) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 1080976068271767582) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 698140415009931276) (lf 53332287348821) (lf 53332287348821)) (node (lf 13724904574675183108148) (lf 6789140484234552836104) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 794649) (lf 1008913530458210348) (lf 9445840978799563292776) (lf 794649)) (node (lf 16980091037) (lf 1008918473160097832) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 138001863180308) (lf 8523603999) (lf 8523603999)) (node (lf 9408965512754617893054) (lf 7969732107153134878732) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3277113) (lf 891820483057057812) (lf 2483134469)) (node (lf 103915728511141) (lf 8264916047727113371672) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512069) (lf 138550545711156) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 828759098861748272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 3482023) (lf 9076770951952484466724) (lf 918820095354028164)) (node (lf 131953275027628) (lf 8855446047466539712540) (lf 131953275027628) (lf 131953275027628)) (node (lf 16175079625) (lf 139652339056726) (lf 16175079625) (lf 16175079625)) (node (lf 9372026984762366017710) (lf 1130537661385048152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3825410069) (lf 94568939094046) (lf 7305793459875714990136) (lf 3825410069)) (node (lf 106115288719541) (lf 1144046255204073502) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493337) (lf 1130531059214909452) (lf 123709622493337) (lf 123709622493337)) (node (lf 13798732086116386390102) (lf 8560081958509419560968) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99517413499013) (lf 12080930868) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 17046683688) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 747682760361295894) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 9445561705045130936332) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1543626759) (lf 3211591) (lf 1108015258624950292) (lf 1543626759)) (node (lf 61026184060967) (lf 139648178307096) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270217) (lf 9371954895824997842998) (lf 14564270217) (lf 14564270217)) (node (lf 128108541542600) (lf 1130538758212337712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 106505) (lf 3375485) (lf 7231952430489609371686) (lf 106505)) (node (lf 64325255864357) (lf 783720896249823262) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 698140414741495816) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194349) (lf 1130537662727225452) (lf 16175194349) (lf 16175194349))) (node (node (lf 972878684850667656) (lf 107214061027368) (lf 9076689904751377694788) (lf 972878684850667656)) (node (lf 1548443) (lf 864786790262095912) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 9002902895471056437256) (lf 2089211) (lf 2089211))) (node (node (lf 127005875364007) (lf 1144024269602144328) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 8855301941074556616748) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1130537656955863062) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3359067) (lf 8560181045397803286550) (lf 1122313)) (node (lf 96218744414351) (lf 1008892084880736284) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 139650862661696) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630956) (lf 1153059505665212472) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1237015) (lf 878287699444989976) (lf 9445804913718660546598) (lf 1237015)) (node (lf 65424767508503) (lf 12080021534) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 1044920334828765192) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248952497) (lf 6051171642093026263048) (lf 17248952497) (lf 17248952497))) (node (node (lf 86441664369572064459407374) (lf 1597480) (lf 9076861042636729712710) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 1080963973643681832) (lf 8389140541) (lf 8389140541)) (node (lf 8389369933) (lf 1098963530759962638) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 9076897037348888281096) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241161) (lf 15033983072) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 131952938975276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1130531060825522212) (lf 6778560549) (lf 6778560549)) (node (lf 3162391) (lf 7305793436785970806798) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155655) (lf 3408159) (lf 8560181040999756775438) (lf 155655)) (node (lf 57728185999397) (lf 16107724912) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 100067235512366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3514795) (lf 6494001601647080685604) (lf 110511187370119)) (node (lf 8781505959783715651726) (lf 7527046286976412385308) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15906480269) (lf 8855392028460266979400) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873069) (lf 1044942876092203076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47830836371475) (lf 954852741401444376) (lf 7305793455477668479024) (lf 47830836371475)) (node (lf 93696104730988573316399126) (lf 1008906378532012062) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415255) (lf 1130534357481406472) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662547) (lf 8707502788712033533960) (lf 16443662547) (lf 16443662547))) (node (node (lf 253977) (lf 139648916504616) (lf 8781713147352444665944) (lf 253977)) (node (lf 8389107757) (lf 12885426216) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 85222217662484) (lf 15101304989) (lf 15101304989)) (node (lf 69826975227967) (lf 8707502790911056789516) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1335435) (lf 3391789) (lf 891803990382395412) (lf 1335435)) (node (lf 26941055082509) (lf 85772107743256) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 109963242962996) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020136461) (lf 3309933) (lf 8707691955289546227748) (lf 3020136461)) (node (lf 4362477613) (lf 9371810766343270563868) (lf 4362477613) (lf 4362477613)) (node (lf 16040648847) (lf 123158993305676) (lf 16040648847) (lf 16040648847)) (node (lf 110621361578709332567834670) (lf 1130533262130511942) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 963870385950048390) (lf 963856087935901724) (lf 9445705840024416354352) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 1080980466318344222) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103971162662587912732344344) (lf 792718755963994124) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1135041812513980628) (lf 9445471630853560107016) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 417827) (lf 1135014320024813612) (lf 9445840980998586548332) (lf 417827)) (node (lf 8523358271) (lf 14227767336) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 129752774836244) (lf 17114587351) (lf 17114587351)) (node (lf 70927023743073) (lf 6789194529629104635916) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 972886377069330452) (lf 9463472261)) (node (lf 130304007577741) (lf 8265006119719660945432) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512009) (lf 109963377180726) (lf 13490512009) (lf 13490512009)) (node (lf 62129453998121) (lf 1130512369932877872) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3342709) (lf 9003074047650059616292) (lf 1171471)) (node (lf 3691421747) (lf 9298239962830412316700) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 138554572243056) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202601) (lf 1071984265065775208) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410057) (lf 109962102112286) (lf 9002902921859335503928) (lf 3825410057)) (node (lf 101717040857240) (lf 810742494416699432) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 1098963530625744908) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310192311) (lf 8560117987306438590472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026919682631049378) (lf 1008913531800387648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8657575993) (lf 8855220876281263800364) (lf 8657575993) (lf 8657575993)) (node (lf 942147) (lf 882790749182656534) (lf 942147) (lf 942147)) (node (lf 1157564759124345056) (lf 7969885229540465754124) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 6494001593950499291158) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 1008892084880654364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 109964048269376) (lf 1679563) (lf 1679563)) (node (lf 16040960235) (lf 1130512370469748792) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 3506557) (lf 7305793449980110340134) (lf 12013723795)) (node (lf 103916265447589) (lf 1135001672419213342) (lf 103916265447589) (lf 103916265447589)) (node (lf 990910679573217476) (lf 1130494775062216712) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 17248952559) (lf 1130537662861443182) (lf 17248952559) (lf 17248952559))) (node (node (lf 253979) (lf 112163272884264) (lf 8707908145663846449220) (lf 253979)) (node (lf 2056383) (lf 1135002771930857512) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 882790748645785614) (lf 2056403) (lf 2056403)) (node (lf 68727329366109) (lf 9445705818034183798792) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 9371846803936382615596) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 6493992582353198022670) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 9003056021156922195982) (lf 548883)) (node (lf 57727649128457) (lf 16912769148) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504451858498) (lf 105564793733166) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1153059504323035172) (lf 16443547813) (lf 16443547813))) (node (node (lf 109960357789828) (lf 3309923) (lf 8560036937906308562980) (lf 109960357789828)) (node (lf 26941189365801) (lf 94568469331996) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 117661166649416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1071964473856475204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84023517546404981246148614) (lf 107212852936732) (lf 9002893910262034235440) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 1008911876090232862) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1130538755527983112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 972852292208459784) (lf 16309182643) (lf 16309182643))) (node (node (lf 6510092319) (lf 878297596391964716) (lf 9076861061328427384936) (lf 6510092319)) (node (lf 12953559197) (lf 963880277192015912) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 91269867290644) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 7305586270103599759372) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 1062946276330831892) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 864774695634059288) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933166964745) (lf 8265096207105371308084) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049483) (lf 3244399) (lf 8560172045895129923620) (lf 95118293049483)) (node (lf 7583703081) (lf 8855355975473992138780) (lf 7583703081) (lf 7583703081)) (node (lf 1974477) (lf 9371909876321398472788) (lf 1974477) (lf 1974477)) (node (lf 17114734831) (lf 1153059506604736582) (lf 17114734831) (lf 17114734831))) (node (node (lf 31337759301653) (lf 1080953531236483100) (lf 9445777897618454413360) (lf 31337759301653)) (node (lf 31339772813337) (lf 1135024762163740702) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509781) (lf 882790748511567884) (lf 123709622509781) (lf 123709622509781)) (node (lf 9298262528114529304756) (lf 8560036922513145774088) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1466531) (lf 1080959579020197934) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 15033172008) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 134150821412884) (lf 15101321433) (lf 15101321433)) (node (lf 70926889525313) (lf 8707655913298387664908) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 1107994367903711252) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 7896125281440327368728) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564270277) (lf 116560447045686) (lf 14564270277) (lf 14564270277)) (node (lf 13282128667113555558440) (lf 1130531061630828592) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95667109314694) (lf 3252619) (lf 6789194543922755797030) (lf 95667109314694)) (node (lf 12282388627) (lf 95660598951966) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 138004279394331) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1108013062084804712) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462601) (lf 1335326) (lf 9003056044246666379320) (lf 101715094462601)) (node (lf 516147) (lf 963864884028997672) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1153006726154289164) (lf 778267) (lf 778267)) (node (lf 1112522164304265398) (lf 8560172030501967134728) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 8264952087519248678956) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990885) (lf 1130522263792844822) (lf 1990885) (lf 1990885)) (node (lf 1157564758318907584) (lf 8560262104693537964044) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13355786375) (lf 3424597) (lf 7969786155846221561878) (lf 13355786375)) (node (lf 97318524510375) (lf 1144000075715035164) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772246155) (lf 8265096213702441074752) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 1130531062167699512) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3408255) (lf 8560262118987189125158) (lf 46732801155093)) (node (lf 1098981675520925874) (lf 1080959575597105182) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1098999269854716100) (lf 1130504670667014152) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 132507057856689) (lf 1130538762775740532) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946329101) (lf 131948911853603) (lf 9445795923012080205892) (lf 1946329101)) (node (lf 1400987) (lf 954862082686615592) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130522263255973902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658288700) (lf 9076842994153359736840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 22542605918217) (lf 14228676692) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 8265096202707324796972) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1130504672546062372) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 9445480641351349747726) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 9076897040647423164430) (lf 1204357)) (node (lf 11745468587) (lf 1144052856904466556) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 9298167915131978907694) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 1006739467) (lf 3228009) (lf 6789194542823244169252) (lf 1006739467)) (node (lf 35737416622121) (lf 8855247889082935050268) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827015) (lf 9298239987019668127816) (lf 1827015) (lf 1827015)) (node (lf 9298240007368016167084) (lf 1130538759554515012) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 118207768879239) (lf 878296495806578716) (lf 8707755012281399296048) (lf 118207768879239)) (node (lf 135801968418983) (lf 1144019866924613662) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061472918) (lf 1130481581190922252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 8707538817509052563464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 794653) (lf 918841537910636588) (lf 9445804950002544263272) (lf 794653)) (node (lf 16980091061) (lf 1135017065582231592) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 101165472088084) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 6493992581253686394892) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 891813885987192852) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 954846689523728408) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259970569) (lf 9298167918430513791028) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 3375473) (lf 9076689887159191650340) (lf 112711552835717)) (node (lf 132503030849709) (lf 8855392004271011168284) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101173961) (lf 9372081013107238862932) (lf 15101173961) (lf 15101173961)) (node (lf 17114718439) (lf 1130533263338471512) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759301641) (lf 1144003926019784732) (lf 9445804919216218685488) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 1144037459110920222) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 123709622509721) (lf 972862741059141644) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975260727) (lf 7231916385199915925512) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274378863047984037892) (lf 954862087988478004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 1135039055815114792) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 140747891277844) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 7969822179145682452492) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1543577607) (lf 3293509) (lf 1062977062656868372) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 9298167903037351002136) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 8855446061760190873654) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 1130534360165761072) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 122889) (lf 3449251) (lf 9002803832771928522790) (lf 122889)) (node (lf 1482805) (lf 112155286634526) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132188991536) (lf 1071986464089030764) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 101165338640520) (lf 139648916504606) (lf 7969885260326791331908) (lf 101165338640520)) (node (lf 1564861) (lf 1135001672419213352) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1130485979371716622) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 7969885227341442498568) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120682653817520134) (lf 13423108168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197695665) (lf 8264961094718503436332) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 1130533258909286422) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 9003056020057410568204) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 7305793441184017317910) (lf 11208417415)) (node (lf 131403519221927) (lf 864776894657396764) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124496039062568972) (lf 123158187999296) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722466349) (lf 1130534360702631992) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840616371656237074) (lf 109962102112323) (lf 9445777892120896274470) (lf 83418980840616371656237074)) (node (lf 1499191) (lf 954862082686615582) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1130512367248523272) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952553) (lf 8559919828922833928200) (lf 17248952553) (lf 17248952553))) (node (node (lf 990895282651873420) (lf 327715) (lf 8707908146763358076998) (lf 990895282651873420)) (node (lf 1548349) (lf 900819985864507432) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1130533258372415502) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653533) (lf 9076861008551869251592) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57727649128487) (lf 14362894422) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926090784102505085681668) (lf 123156845821996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 972867689868099620) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 8707655914397899292686) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 891802890870751252) (lf 1204359)) (node (lf 15772016811) (lf 7822122132363240767512) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 100067638165556) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3178861) (lf 9445525689442251440164) (lf 1155085)) (node (lf 7583703087) (lf 100066027552796) (lf 7583703087) (lf 7583703087)) (node (lf 1958031) (lf 8265096220299510841420) (lf 1958031) (lf 1958031)) (node (lf 9298240007367613317292) (lf 1130522267014070342) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963853893275631750) (lf 900809546141335580) (lf 8560262124484747264048) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 13690830878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 738675560435449868) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101521842143284) (lf 7969732104954111623176) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 794689) (lf 1080958479508570156) (lf 9076870070726705397868) (lf 794689)) (node (lf 1564735) (lf 13690830888) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 138001997414420) (lf 15101321431) (lf 15101321431)) (node (lf 2105473) (lf 8560027917512914272268) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 1044942872669356052) (lf 4630618117)) (node (lf 97318390243469) (lf 94568200896536) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595147973) (lf 139650057355316) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1130504673351368752) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3178869) (lf 8707908128071660404772) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 123155772080156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429390024) (lf 131956428636256) (lf 131956429390024) (lf 131956429390024)) (node (lf 1974385) (lf 1130538760896692312) (lf 1974385) (lf 1974385))) (node (node (lf 5972893717) (lf 95668450738206) (lf 8560172056890246201400) (lf 5972893717)) (node (lf 101717107974297) (lf 16912449566) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307448473) (lf 1062934733606715404) (lf 119311307448473) (lf 119311307448473)) (node (lf 13798700558169410289718) (lf 8707655911099364409352) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 1144052852273938472) (lf 17114325167) (lf 17114325167)) (node (lf 876645) (lf 1130494776001740822) (lf 876645) (lf 876645)) (node (lf 141304358772929) (lf 7305793435686459179020) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2617368583) (lf 3227975) (lf 1153055653616320532) (lf 2617368583)) (node (lf 61026184060943) (lf 85764591566876) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012041) (lf 131953610063926) (lf 15638012041) (lf 15638012041)) (node (lf 131957033582792) (lf 1153059505128341552) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 3288440841) (lf 3391869) (lf 7969822193439333613606) (lf 3288440841)) (node (lf 64325255864341) (lf 918828887084204062) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 1130485978969063432) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107185) (lf 1108015261108060268) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 972878684850667656) (lf 107215269134376) (lf 9445624786226239815748) (lf 972878684850667656)) (node (lf 2056381) (lf 900815587817930792) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130494775464869902) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 9445624753240890982408) (lf 2056435) (lf 2056435))) (node (node (lf 127005875298439) (lf 1080976071694614604) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231151792) (lf 105564659515436) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 1107970730551590934) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 9076861010750892507148) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 8560262110191096102934) (lf 2751668233)) (node (lf 131403384938639) (lf 10469310492) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 7822338331533634011208) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016382146554406048989228) (lf 891820488761327684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17044108140563) (lf 107212584501272) (lf 8560118009296671146032) (lf 17044108140563)) (node (lf 65424633258023) (lf 1144013269854748702) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445818464107210014896) (lf 6124958618387998687240) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2080612377) (lf 138546786926627) (lf 9076897071433748742214) (lf 2080612377)) (node (lf 4094074925) (lf 12214255656) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 1130537656418992142) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 5534662810227242549260) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31339370061861) (lf 1135030262339436640) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747322053) (lf 139649520484396) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733)) (node (lf 3211543) (lf 7969876223440722624526) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286727) (lf 3440927) (lf 8560262105793049591822) (lf 286727)) (node (lf 57727112224777) (lf 1135039058432458864) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 7379562416274619760686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 3162467) (lf 6789149506826970382372) (lf 110511187370117)) (node (lf 8781505959783715618958) (lf 7895981168451274506268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 116561655005256) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1130531062973005892) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47832447049751) (lf 954870333587488792) (lf 7969876242132420296752) (lf 47832447049751)) (node (lf 101717107957927) (lf 12214255646) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1098963530357309448) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662515) (lf 9002650693891923230728) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509813785) (lf 139651063988264) (lf 9076861052532334362712) (lf 6509813785)) (node (lf 8389107741) (lf 1135012667535654952) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 137998775795732) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747966) (lf 1044912086343385100) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597579) (lf 3457325) (lf 972868784883023892) (lf 1597579)) (node (lf 59926672416805) (lf 9297861658262689251352) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 8265060178308352278580) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167620109) (lf 3342701) (lf 9002839860469435924516) (lf 5167620109)) (node (lf 7583703085) (lf 7896107269240841109532) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770662473870) (lf 9298167931624653324364) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13503521126143666995246) (lf 1130534361642156102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1253401) (lf 963877533110681628) (lf 8707908134668730171440) (lf 1253401)) (node (lf 1515577) (lf 14227767326) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565912) (lf 1130500272888872972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1135041812513980596) (lf 6494001586253917896712) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1351843) (lf 819750794189783086) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1135023662652096552) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 138004547862548) (lf 2089183) (lf 2089183)) (node (lf 70927023743041) (lf 7305703363693911605260) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 1044943972181000212) (lf 11074084997)) (node (lf 103915460010125) (lf 105563317338136) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107668906183) (lf 8265060179407863906358) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960349040712) (lf 972874286937866288) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2080497675) (lf 3162487) (lf 9076861023945032040484) (lf 2080497675)) (node (lf 12282405043) (lf 138548935098396) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 139654083887216) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913457) (lf 1130534363923857512) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5972893705) (lf 117653515821086) (lf 8560262128882793775160) (lf 5972893705)) (node (lf 105565532881048) (lf 864785690750451752) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627771322520) (lf 1130537656284774412) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1144050111280365782) (lf 8707691939896383438856) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1026915284114751620) (lf 12886237248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96718788228421268288241712) (lf 95669054717996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 106994141370981130044981282) (lf 1130511268676403222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124345024) (lf 8560181039900245147660) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9076545764274534137878) (lf 9597689991)) (node (lf 91277957880799342247591950) (lf 1080949679992324124) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 972878684984377400) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3539325) (lf 8560172046994641551398) (lf 14161207443)) (node (lf 134702591025317) (lf 819750793317302302) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716114) (lf 792718755695558664) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16175194289) (lf 1108016360619688046) (lf 16175194289) (lf 16175194289))) (node (node (lf 1286299) (lf 116553870016547) (lf 9003056050843736145988) (lf 1286299)) (node (lf 1466539) (lf 1144009971319816232) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1130511268139532302) (lf 1728667) (lf 1728667)) (node (lf 68727329366077) (lf 8707908112678497615880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8486322024707295297670) (lf 963886874261880867) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 792723704772952100) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 9002749776382260445198) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 9076842997451894620174) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 16913031292) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 8265060175009817395246) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 792724804284579878) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803497552822404) (lf 3342691) (lf 8707610890496253411364) (lf 900803497552822404)) (node (lf 35737416622125) (lf 8264925057125391384604) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663175) (lf 8855446071655795523656) (lf 1663175) (lf 1663175)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615582834835) (lf 89620666974236) (lf 9445615768031868780592) (lf 100615582834835)) (node (lf 101717107859607) (lf 1080969471201902622) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1153006725885853704) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 1044909887320129544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237593) (lf 864785697394393132) (lf 9445795942803289505896) (lf 237593)) (node (lf 16980123837) (lf 1008916274136809512) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 137999849668628) (lf 14832738461) (lf 14832738461)) (node (lf 141304358953199) (lf 7969669056758351577100) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1098975073886666772) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1080947480969068568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259986953) (lf 116560312827956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1098969578946330662) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093899) (lf 3285391) (lf 9076680879959936892964) (lf 112710479093899)) (node (lf 7583834161) (lf 112160655638556) (lf 7583834161) (lf 7583834161)) (node (lf 1843401) (lf 123159530176596) (lf 1843401) (lf 1843401)) (node (lf 140203907735727) (lf 1044953871208480856) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 48929945346069) (lf 10940022812) (lf 8781713125362212110384) (lf 48929945346069)) (node (lf 35737953558569) (lf 1080987063388209182) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 1130511268005314572) (lf 119311441764553) (lf 119311441764553)) (node (lf 1135041811574325428) (lf 8707610875103090622472) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1351717) (lf 11678277678) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1135030259721961512) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 138005084798996) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 9002803818478277361676) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 1044953867785797652) (lf 13221798021)) (node (lf 8707655931444491223180) (lf 8265060162915189489688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638012101) (lf 8855401025763917086774) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960348811304) (lf 1062946279485440048) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739465) (lf 3277175) (lf 7305703377987562766374) (lf 1006739465)) (node (lf 16308953267) (lf 100059182333982) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 698134917183275016) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186161) (lf 1130538761970434152) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 119307280507017) (lf 1597470) (lf 9076861034940148318264) (lf 119307280507017)) (node (lf 516139) (lf 1008900880973791272) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 1153059502712422412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050110474928310) (lf 8707745983091911983112) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30239724216359) (lf 963880282359513160) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115557171377) (lf 8855247897879028072492) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 1044920335768289302) (lf 1876163) (lf 1876163)) (node (lf 1157563658807279808) (lf 8707836057283482812428) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 9076590800270807924758) (lf 10134610055)) (node (lf 131403519221931) (lf 774704900767809564) (lf 131403519221931) (lf 131403519221931)) (node (lf 1679437) (lf 116561118134336) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1062950677531951160) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801187861) (lf 3473791) (lf 8707836071577133973542) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 11677319198) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761367) (lf 882790748243132424) (lf 1761367) (lf 1761367)) (node (lf 17248952557) (lf 1153055655428358260) (lf 17248952557) (lf 17248952557))) (node (node (lf 103364630364300) (lf 131952334995496) (lf 8560262136579375169606) (lf 103364630364300)) (node (lf 2056363) (lf 1008905279020367912) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1044920335231418382) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 9445777875628221857800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57727112241189) (lf 1135023667417153620) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 8855392013067104190508) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 882795697320525860) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 6789194530728616263694) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 972859988789870612) (lf 1335429)) (node (lf 11611234443) (lf 702645106767003672) (lf 11611234443) (lf 11611234443)) (node (lf 14430052551) (lf 9371954891426951331886) (lf 14430052551) (lf 14430052551)) (node (lf 7047274567) (lf 882796796832153638) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3260777) (lf 8560081973902582349860) (lf 9597722763)) (node (lf 3288719401) (lf 98966515908636) (lf 3288719401) (lf 3288719401)) (node (lf 1958087) (lf 9372026963314640552008) (lf 1958087) (lf 1958087)) (node (lf 8855504637150434525356) (lf 1153029267149291588) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782161559) (lf 783715955829489692) (lf 9002902917461288992816) (lf 118209782161559)) (node (lf 135802505322663) (lf 13422362654) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 85221546557452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 6125057697579801018376) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6510092317) (lf 963864884028997667) (lf 9076897090125446414440) (lf 6510092317)) (node (lf 12684992669) (lf 1144024264971190312) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 138001057775636) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099733975230) (lf 6789140486433576091660) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3178809) (lf 972878680487821332) (lf 4630585349)) (node (lf 97318390292645) (lf 1008889885857480728) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745161) (lf 131953475846196) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1153012774474874918) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 3408241) (lf 8560262117887677497380) (lf 112711552966797)) (node (lf 132504104607919) (lf 116558702215196) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174915785) (lf 123159664394326) (lf 16174915785) (lf 16174915785)) (node (lf 16040911023) (lf 1071975468972752984) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346057) (lf 10939072542) (lf 9076897059339120836656) (lf 48929945346057)) (node (lf 11511025036863824265240) (lf 16107044894) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441666201) (lf 1130522263121756172) (lf 119311441666201) (lf 119311441666201)) (node (lf 69826975162423) (lf 7305703361494888349704) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88255274414891845003001860) (lf 954870335466537012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 1144046255204073512) (lf 17114341567) (lf 17114341567)) (node (lf 17248821465) (lf 140754333728788) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002305) (lf 8560117989505461846028) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 1099005860212703252) (lf 2617319431)) (node (lf 1433647) (lf 131951596797976) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 123157516910646) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033582820) (lf 1130537658700693552) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3288457225) (lf 3187075) (lf 9076590809066900946982) (lf 3288457225)) (node (lf 64325255864371) (lf 123151745089566) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632900) (lf 85221278121992) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1130534364192292972) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118757524684936) (lf 94568939094056) (lf 8560181070686570725444) (lf 118757524684936)) (node (lf 1548467) (lf 810743593928343592) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 738675560569667598) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 8560181037701221892104) (lf 1040507) (lf 1040507))) (node (node (lf 88859811120685952352403462) (lf 13423370312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 869299194305118384) (lf 7527136367765052981292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 9076842996352382992396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3293529) (lf 8707745990788493377558) (lf 13355901063)) (node (lf 105015240155279) (lf 918820090991149084) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285601153036) (lf 131954281152576) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 1130537659237564472) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 131954482479139) (lf 9003074048749571244070) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 1008905279020367902) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 972862740790706184) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314353) (lf 8707493781512778776584) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 2080563215) (lf 1335336) (lf 9003056051943247773766) (lf 2080563215)) (node (lf 4362575925) (lf 963870381587218472) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 1071941932995690510) (lf 6241820749) (lf 6241820749)) (node (lf 141304224653501) (lf 9445795890026731372552) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 31338833174537) (lf 1144031961552699427) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 9298167914032467279916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1130522264732368932) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 9002803819577788989454) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 972867685371379732) (lf 1335431)) (node (lf 15771984011) (lf 7895909108658213191704) (lf 15771984011) (lf 15771984011)) (node (lf 15503777927) (lf 8265006135112823734324) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 972868789379727398) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489035) (lf 3195245) (lf 7231952429390097743908) (lf 5167489035)) (node (lf 35737416605737) (lf 7527136358968959959068) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040681671) (lf 116561923440716) (lf 16040681671) (lf 16040681671)) (node (lf 1957999) (lf 1044943975603830854) (lf 1957999) (lf 1957999))) (node (node (lf 963870386017198226) (lf 900827138327379996) (lf 8707836077074692112432) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 1135019264605519902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1130493675819008012) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104664576181) (lf 8560027915313891016712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 303139) (lf 1080971124496269356) (lf 9445804952201567518828) (lf 303139)) (node (lf 4362592311) (lf 1135019264605519912) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 138003205521428) (lf 1843423) (lf 1843423)) (node (lf 70927023841393) (lf 9002749775282748817420) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 1062957271447273492) (lf 2483200005)) (node (lf 130304007577765) (lf 8264925054926368129048) (lf 130304007577765) (lf 130304007577765)) (node (lf 110514274869385) (lf 8265006136212335362102) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273269289) (lf 882802294390292528) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 918828892453707914) (lf 3195253) (lf 9003056033251550101540) (lf 918828892453707914)) (node (lf 131954281685166) (lf 9298167905236374257692) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 9298240000213807661152) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 1153059507812696152) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759285257) (lf 100066497314846) (lf 9002893914660080746552) (lf 31337759285257)) (node (lf 106115288719513) (lf 17046683678) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 1130533258238197772) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310421687) (lf 9002803816279254106120) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692565637) (lf 12215148598) (lf 125905692565637) (lf 125905692565637)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 792718756635082774) (lf 942181) (lf 942181)) (node (lf 141304224686273) (lf 7969876222341210996748) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764852231) (lf 3260743) (lf 7305649325995941199894) (lf 4764852231)) (node (lf 61026049810471) (lf 774704900767727644) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 138550679928886) (lf 128107668906121) (lf 128107668906121)) (node (lf 131957033566408) (lf 882806692436803640) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 401421) (lf 3416479) (lf 8560118003799113007142) (lf 401421)) (node (lf 64324987297813) (lf 1008900880973791262) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 738675560167014408) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 1130538762238869612) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118759605084296) (lf 109955994943523) (lf 8560262135479863541828) (lf 118759605084296)) (node (lf 1564851) (lf 1008901980485435432) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 792718756098211854) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 8560262102494514708488) (lf 2056427) (lf 2056427))) (node (node (lf 819750800901554310) (lf 1080976073842098252) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1153027620231119024) (lf 7527172396562072010796) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 1130538756467507222) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 9076897039547911536652) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899151881) (lf 3375457) (lf 9003056025554968707094) (lf 4899151881)) (node (lf 7010555477762724118670) (lf 6420241642551826022428) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906480325) (lf 112163608428616) (lf 15906480325) (lf 15906480325)) (node (lf 110016824881924623630434348) (lf 1130512371275055172) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 30238650343447) (lf 774708756306296856) (lf 9002839867066505691184) (lf 30238650343447)) (node (lf 65424633159703) (lf 864791188308672542) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 1062934733338279944) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 6493893499862860808200) (lf 7986913395) (lf 7986913395))) (node (node (lf 253981) (lf 138549404860456) (lf 8707908156658962727000) (lf 253981)) (node (lf 4094074909) (lf 900825483422728232) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 1130538755930636302) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 7305550241306580729868) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26940786647049) (lf 1144037461594194016) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713432342661) (lf 8264952088618760306734) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645)) (node (lf 3277079) (lf 8560172033800502018062) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p34980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f43f65243829e490a191c63500da1082190c32106be0c8a962c04524694b0e2ff865aa47f067c91f52c18e4a0b2c34e52b583424ad295fc121002a022a95ec1a105f207e40ea925d0c9d4aee2f085d52573140c21052b7802a004408d5267834207dc0e9926701054ad630c806103a94ace0d080e3025a0bdc0ea92b1821a20743ffc8af0ffd0bce22f809085df0bcc1ab82eea55f168c20b850ca3db01e48f652ad8b16139a955c5a70d5a1e4a8fdc3bd23f52ef622786010ca9048e09187af0f522ef2091cbaf0f462ec208fc123003a047a397c1a70096070a394c715156d1a7639785cd0e511a6634e85cb0d314aa622d85b8a54f1d542bd80a9247219dc11992a591c6209e45d8826a547185c32652a18c1e072a94fc703253b182c393529b82da2b0a94cc3b906354a5e2e485cb0d754a56421889aa5271934948c7d3112106d60cf803b045606d2947c09701994a262d1856ca46b025c05e474f8eb61d643e4474b8e9617543a741e78c6e079a517d289033628b2511d235031e288c0bf8a2e88f30ed423c4a2591aa28940bf8a3091ab06140c78a68909723cc420c35310962102419c8d510654a36317878f0e914a2e0c2818f14c94a26516818516614a1e3a487470632143a942c3130a1d2986516818503322c42516ca310316294a0bac16702e9286e1da86ba942f286c0cc81890326285a50dca61143605fc5164a61830a063c5304a2194424a0e0ce819515454a065228abd031e294a93fc097017549f60b58167017549ee44988bf91b222fa10bc1ab042e00b293cc2f903a949de1da83d6a4eb1fa43e9c7d310b21042939c01f0bc949c6312841187ca1042937c3e500ca104a936c813118322bc460526b858e0dca934c1a90c661792933d1c10fd1499607384fd0995498e46c87ea905f233441752618c96497e0e9925da3822242416c8d71059496e42c88d70fd1496610a827ea4af39dc16c8dae90db23544364ab5956a05fc592525587ce11540248406a4a717943ae87090ad92aee55d817f165d49463138656a49f0e2c17383d5049549361d083c68ed315d43b443f787c60fda925c80d2493235c42c524785f22dd2922c19f0369490e034808a8ed31d543b45241a482336c0948cd6a48304e40988d848ed71d541c0876a8e0b1d74382856ca47f0b642f7803f036d48f62f684310c9920de0d0806105ee074c061c3371032235c41b409b842a026c06640bf817e004c0615239870a19dc3b7477d8eb60edc2d087bd0f2e18bc1c785830efa19941f045498b4248e223cc21505660a1223ac4750a9211e291dc5710a4616aa8dcc57b0ce246e291cc75b0f7a48de1db8798a46b288c0c28a66a46732f43cf8cc2948b066c0ca818b142d28869198a2103262912919c18f03322a822c6c58d0ef90f863ac877b0efa1c0c30285e487bf069c023860d05ce0722049c3e106aa0f7a048c093002202423ebc06901211f5600787d70fa948368db887ea3ab0acc8ea4009801200049065231877a1e6a917c601080148b636386130c9d48ae2f781b4a45306a4914481787d2205a914c30f03c91fde40a80f10fbf1f7c3fb52278df2110c32e44e18a02108226ec4dd09c215b2912c1a90c5a078a911c3191491488630986c50c9d483e04d827b019946b60048001241d0b3e16783729073203c41c48758f021b1466347db8fb621d42944aafa35a2abc0548a8c8f371d6c3cd483b915e20ea90ec3e72439487e1f381a7009e00b290ec4090952101a8efd2190c990016002800123bd1fce46c87f29153235c45448c38fbe230a24ac48f092a14242b6521b9af235dc2b65219901e224a90bc60f009e101290ac87d10a9484e37c82bea3bf03dc8ef8528901f2364407521189de14a2524c7030e99205e281844108411fe62688a488fc71f8c40b42718fc61fe2136c27104da0dca907c5ed0c9a47741fc520d8a5247841fc520b915e21d2904c499092e0a12903c55706e5481631b81e481cb039408d5203872e47f2900c4991c8547fe10a8284a3fb162c0b951e982ce47a28fdc75b0b4e1ae43cc51f9835218e40f351f7871e0f728f3c16723cd47d642987f5915e1fd2450c8cd114147ce3818724a3bf477c3f951f18eb21df28f7c8d9109d47b631c81e4904b237c41251eb91ba22028edc16723b547a62c791e7871a05d28f2c85510fa20528e7c38b239d478e29491e1909e477e46c8872a35f163c8d751db8b22476a3cac75b0f29477642788d91125476e1cd8174a3b3199434a48b991721b4a418c83111aa23828ebc2150501197e2e487488cbb19742e4865e91d318bc3a448b991d223ac45a47e58fca22e28e5c383239547561c583d6a3670d048d951d386ce0a228e8c1ab035a0dca8e7c21504a147163aa91c4908b21141e348f187d60fb42b646d591e21b528e6c6730465472e2be86730edd4726163821507220dca422c8dd1089471e1c98172a38b15f43b651c3901a470646b8818909323cc1e387e78fce2122443c7d3110e171a8dfc8ef105722ec41551bd84d222d4414c8eb105146ee26084e6a3731b4c3b788f1916e237646f88dc900723ac401480b91e2221440551b791d623a28dac357063946ce1c483d6a363171c44888d7110d46be0b380b7072e05d28d6c0a5014e2faa8d5c39b235316440b9c16702e5469e335836d0ad9) (ReplayFast.packedGroup 6 0x472a3b6c7550ed910561f284148edf1d543b7478b8eae1e2a43dc43126f1210e44288828fc3210c3f047ef90861fba3eec87d0fb921de43e887690c321f44304869917621a2432c8bb10c90d4e46f835290cf237c433454f91d6153a41fc8af119d1f4646b87d08b8f22342e347d99116171a2a7c87b0a9d0d4e41f8352801f1f6400747d18fa2003a3eec7dd001d1f863f0800ea5a71dcc30292d2a70b176c34a532d82ce4cb298bc05f262d4aee03b92ba85e7054c17952f380ca4bca191c3e906454c3e216930ea543069c95041b58bea06d2932c3ed24c94aae3ad92aaa4e30194938458d8eb2163291fc205247d47561da91d4a46f1d6c91b522f87ce48ba914c0752451205e03b8816a41f01c490740e982d203a2387c75d0e1d08860d582208f271d6c3c947978eb61e5a3ccc75b0f31078e0d481e283c306a40f0416f82ce05ba0b8c16702e1072e0d381ca8393069c0e441c5834e07120e3c1a7038d077e0d481de88070f9c201440987ce1022335c75f0cd51dee3ac877a8ef31d643bc442187d21082169c1ad05a5132e1f684ca8387069c0e1477f8eb21dfa8e2c387238910161f3840488030f9c200431980ea0c6246cc5a711b1232631a88c8a5e301d4978531f80e24c7a8fcc07923f1485e1f39216a7071204202538186ce0d8418e537f805a175c0f1440d8c2e0f9496d840ca6df1304286520588624dba3ebc14d0fad075630c81a1240a075212ac06b035209cc0f1424f849e0d6412a537d8a2a4784295537b8d7e191a966c43125994de602092cca4c307d493053778c2a4814965485988920fa428083229033199434944898c0e1222080c1a10c2e0f94951889111ae206442c810103a947261dc91c8a6eb1b1c323537380d64bf2410c8431041234e10588d291a307e4468525f83ea0684916825b24bd4d5e0fa9356a6bf18bc9af52618342096c3639260a6e3012422a9242a523185c948536f808248f48ee92cca56b07e495a525d83f249e4902d25d0c990c660d4831924094db696b864aa6d71f5442d536983520c4431b81e083cb06a40f281e3060e09b297ec1a925f921ae46f886aa59b0f8c2f692cca6cf13c4646535987ca4d6296ed2dd0e8d4d960d0826103a50fe61f183f8a6c717ac326536183420752468c1a10c3223420f3c27503cd4bb60d0931704c24bb29afc78f0e8d079e03a81a90632079a9aec617082147b60d491eca6b700cc0a08082a6b313cc20953578da2193a96ac1a125a947b618791eca6ab17b430986c70c954d4e2f592a2a5fb18dc97e46678cce15b29a8c76319894ace8ee92a2a52b4a543f748d98d7248c2469c6cd0c95233693180829197038c097810c911f20842e38843111d111e03b84468947128c2b648c987d201dc2858420915b198c35388ad119a232c39e488980c24aca400c58709cd002e30d86630e7a232446988d91086222440085c700160432371c6e30cb14d3e09f82dd2695227e46c889ea69b17dc26a871aa69707dc17c80c324f14d2646688aca68f08a42f9847126414ac602c812b01c60bfc27b92b125e54d163538821108622ca41ec8eb107a0d4a97fc62b25fd4d0e1db87bb07b94d06071812f09a2010407b533f8282134c29452ef834207cc97741018202104a99ec7030e8d4cee2fe86650dae1a5a99cc5bb08214cde3f7884310c6103e1f2840ea66b0bdc979533390b2235c4388528a5d7019497592f289db06a48f644e989d2154c27652eba5d62082998c8550e354cbe1c5824a8dbf1b7c92840f3807a038c268816d01e5101e1f38406a65b162c0b8532b8c52195a982c5630aba1432427c84f11b20194982482d905a2062984c45726114ca602084d101c60fe4086884d0ff7235c3fd412186260482468c2f703a912261f3804d091117062e085bf0b7613dc96482fb10c2234439e532784ae1a9a93cc1a124f14c9612d8b66a647213c26888d910e614aa990c6630cf94ae6277874a888f18ac1f4844725714c7e1399224a63b175c2ec802ca6370f9417f92c925e64b7e96f88608913122c202447d891211f42b652ff8c024bfa270c3e90c52111c27053198c3a1a9a98bc61d08214c5646c884f0a291cee278886111a21cea989c11702b94c4602c8410a61f016497447078e0e0dca18bc6ed0cad0c5618a831706e50c361868372a61b236444485c691a321f446848c38352079242ac8c310a9231e46b88c6a61718ac21e93098c02196a983c76319914c1642d9270a607068402b92798c4649e2980c6650d2d4bfe21e8654a5fb0c440f252fb87c600dc1fc52f98f02326a97bc78117754b469688692a4c7498c42752f5806e1452979c1a10c4a0752978c62d24514bbe12c81d2a5db218496f81d2a5d7210c4319270a5d30f9431084f108254b9e0a980909137226c41052b585ee0b7406192b4a5cb0044010860b09be101a971d1ef10b54b863a5874d0c5e152296fc87d103d4b6643092d90c8d1f4e3e9884ca5bb176c35d44ff8bd2193227ec4ff09fa15b296dd2d70c994b6643e8898a5af492444852d584b6074a969c69525a3176c392451587c617dc26783f88a27144c2ad8514a59f130428852cd89a20fe292ac60b09be4952965c2ff2569226e421889b0c91042e1f2841302161ffc42f4a4b826e13cc52552c98c4213dc20952c7a546016444c80830fdb)) (q (ReplayFast.packedGroup 6 0x5dc2138109231a1ff430187d5038e025411e8fdc8fef108c04f90110fee431c90b848125dd1fde82d8423256a4b9c8a7925523420b74024809f2022017401f85f903d606dc40691c12806463430087f724723f72a01c0a311a201a484152b58846461c95a918d085610c48bd916b00da012404653ff892e467295ad1870846027c80892b522d610948bd806d27fb023402292ef81a23f7295ac6f90846027c808805d0342416c024860127ee48e432c806d00d23f74308917b2106025401c83e501c613cc3f08863082948ae2d1850c8907203c0db40f380da4fb204fc06727ea019c95a842327fa453c97790f9013e02240a9814d20b6461c841922b10b64ffc42987f501e63f74241918d089645ec3129358a7ff4ff48a78067013e022482d8153230e21ec9ff918ca4574ff48a78067013e02240a6908302a6461c82d92b5084647bc3f9922b01e63f7204fd2ef21f24ad4211809f005e011c863905b0bf607bc8c6845f0896461c8bd84d1109e0fe2977d3fd229e4ad42118067263e0954139918d0c72077c2f6917b05ea0c3c84192ef0112500600980cca5df018c1f1815320b6461c27992eea7fb4ad404f80671dbe3b749fe90c7008e4ffc8c681f921f2095413985c903be071c0e482c7047608dc1b983b309620afa9ffc45d25691f7e3ef8852a56b027c0338091011a00bc0238045218e416c7ee85fb256a4fec8a793fd840a07ac8c6931f21f14fee0a987d7230e420c26880f323ea0fe295ac067013e023402390c701224ad48c6931f21f207ac8a78153230e4fe621293e6a56b0814218914f02a6461a051c0490116049c92a814f2569027e03380a3013e45ac02484550119027e051809f005e011c02290c720b63f742fd845b0fef02449738127029e453c84182d902da038c3fb81b6a7df1fd440940a380ce461c82d93ef231a4c7c87c93f722d60104268809f008e01148638fdd0bf64fe404881270146453c16c81b710261f7e3fa816d01f1028e2fd84d100820f8c0d087d72106038c03080f30fe21f7c3fa87d1102a214c92280a307f54fe6211844b07f2213c8bd409f80ce0234211809ea7ef012422b808ca7df4fbc8c3905b00ce48149fad16b27e70124228808ca7e311448b5409f80ce027c8c693eb88ba02329f1c32706420bdc5bb522b808213441fa83f908de17ec962823d218d027e9f583e3090617b47ee803d27c6461c0a9814f20b6453c84180e3245643e40d0806111a2206c8f787d5013e0fda915d3e3230e116c91553ef8c22186412a90f8a7c74f8c8bd806727db111404653e38c2e4f8a9f5c06701114fa6222917aa56b420c82d92b523414f961c993b38b1e05ca241c097008a4ecc9f290c7047a1cbc05e80b90726120c0b953e580ce07bc9f253b380ce01149d9808ca7cf12648bd53b380ce108c222845122f645ac9d993b727cb43e4139928ea76717b49d953e3a40a416a9f0c4a523394f7e30c81fb03a54f7602b81fb26b54f6e3e787c507961e6a831c62500ca096c9c5427d84fa4d1a830d06109e6418a084c0e3025a04229acc06326b1488e31b9222907f1bfc28a873d107e214a9ecc33f07ad4f5e16382e8a7ab1cf441f8896843b08742f253d3a3ba16ea9e8c8930c8d4f3e96c8410a79b0974353505f8ba61a4a328c65120bd4f2e8ee8646911b07c444653c98c4e17f436b8656a78f163c9d353c58bfe494299cc4d1025e14a2438c04109a214ac439887123de492499c83f8a787095c15d53c18bfa195a36ec2450dba0aea9dfc3d505814ef63038692a77717ac3235323a64621ea9dcc57f09c94ede9249270a5b7185c20885ed25b54ed62f6864ca767224495153b18bee0fe29d7c25903a54eb61aa8324a757180420253a98c52196a9d3c38d02e54e960208514a0c713dc85d5061a0c213c483153a389a24e529d0c06b01194cf6314933ca69f4d3c851908703ea42529cfc58f02e14b8e97184128fa7185c3e950b580d64d2a328c4f309ea42d2327c4050806182c27345bb8ca216ec327539d9122191a37bc6f70cb94e6e036931aa73337c46f9856c801f1ffc0075397a6c21f7440f5395a72217b4020889323de0fe29c9c05d04b218640e953918bda192a9c7d2df25e54e3602f9382a7174d4c93853898bd619429c3c60708094e0e938862504b24d4a9bcc7c301254d5e2c28170a6a7218c41081d2a69f4d3c84b81f121194d3e0fc820b21094d2e13a93478c66078a078c0f10fea003a99ac5fd0ca94ca631c8420a63718ac21052ef825e4ca2943c637250d042e031810aa57f01bc95f52bd8c324af2933c05724cd4b1e21792c6a3731d548dc52618c324982469c5e911a5497e30c925ea5db18649ab525d8c32497296ec62f25b94b2630e92eca54f015c9a540f3827a03ca525c42d1495170603185c0a5170e1495351a78ebe469a8e6c385239948e61f39382a45701c404651cb808a0222475c42b26a51b8e31386e291bf015c9a748d78d864d1a467c05725dd22ee032931a915f0f94964488d80ca4cd2445c19f245522160cd928a91071d5491c477d8efa15223b8c7550ee106ce0cf81b28373067c0dc41b7833e06da1f9c3e307e50fd61f183f487f70f8c1fd417b82ca05ea0ebc1a103ad104e1f2841283a706840e941d1834207423c3c7570f0d1e363ab878c8f131d5c3c4487d8eaa) (ReplayFast.packedGroup 6 0x490c1904447801e44c404790f903e20c9c2238321a1060c8417b8b7c888f028c8c6800f2262023c87c81f104f6111c8bd8065257e40449d7881b101e4f848b59243218e416c9f4c04105b206da921c45f008e490a9f0d37104f54afe051918d04f6111c8bd845f001e44c404790f903e20194034827b029e003c898808b005e011c02290c71fba0894922880d2382492497982f5257e13bc20a445580c20bdc9b040a3801e44c404790f903e209ec30c80a322f611249f493e10c9222448e0939308aa404403084a5210646740a7850304b6074417a92bea7c309ec2f685eb234b45ac92a91a088ab18649c981d32022096c9f040a3811e43e430c800f226207c413d8065281645ac92a8455234217ac051940300ce470480888910c921af436891a50b6e12f424080d31fb9502e04790f900ca1864007913103e217b421392928673018c96d408f801e44c419c918d0416023c82d8b7105ba0b648d090c7008e4eee30681c88673023c13d800f22623b7c76e845f281618b486392c320b607f48d082df16e1023e13d941d011e463422f862d2585023e13d941d24aa45ac16a806b064e003c898820b0bda4eec8638047283245ec21392a3112e20ec19c941f011d0ce60079131024e0f0419c53bb8bda003c898804327f206dc8bd880f27d2224c9dd8648a83b0c9ca0e82eea7f3010c21393f9036d120e2418892a83f116c13d541d808e01ac13d845b0119506e22d9242a833011c03584490c7213b492181e3058e0ee418f54178aa21442a0ac11101d1504e0349411829a023aa05c04700d64fb2a02c603038d4fee40788930c954fe6407889325454a262609288a7e3215c3f181b684f7461c007913104f64fe48bd93fb27e2431ca02802f009201148b5905b1fba10942688225280d50168c3827b27f245ec9f89405231a003c898940b084610948b586012472037c7ee540ba30e09ec9fc917b27e250148c690c7281617eca09540ba80a4634a0590c6a81f13441fc540ba7f601a4a07916b0086504442b87e3036e02240a6940aa827503c8b5541180860fe4268905aa81f01a49fb540ba29e0b6482d5405a18e4fec30b842b0bde501495a914f0c9a224c407923f20b550160079131005e0124022916b20b63f74268822528194fc69fc917b04f6461ca02918d0c2e011c9fd8069011a416c90293f0a80b011c13d806927d54fee034800f22623b7c76e9405218e011c95a914f041607c49fd5405840207a40fe918d21f24bc48a753f984f6461c0079131280a00bc0248047008a45ac863905b1fba1344112940b27f207f4048814d229d4fe6112940727f2034c808540d840210c4a03540b801e44c4211844b280e08048c6540990760ce2a02c27b088a4ff6034808ca7eb0b6491f883906714fa636393fea777184c9ff4247848e070a22bc045011909ee13d8456a74b45ac300923888af4ff4808427ba80a3f740229083230e003c8988067011a108c13d90f900c211148bd84f30c4a104c42d886310c247bc4108899111a453c82d928f04ae074c0f493bb218e46341ef845723424e948b5427b80ce50147ee8045011a4fa4033827d233a50147ee8045011a108c04b9083230e003c76f8edd00c613cc30e841310b621848f7889927ea463422b93ed0c5a45ac86381e30bf6010c1fb827b08de02f493f839704994fd68ce8067001e44c436393bb27224fd2a03c5fb248a47941fc53bb80ce003c898820b03ea08048a790f9218e09f41ef919d23421b1c9dd5405801e037c89853fd801e036489853fba31a43e49f6c62d0c06230c0f181c92392071a913c60f039103ce1c583d7013f0d84128400f81e643e4035800f27e645ac04f9187086210948c680f1a44e45ea04fc09f2022003c21180f321f201ac04680451fba025402390c7033e4fcc8b583e30122049c017905b25ce053c8a7908305b205b402d80e301e1003e0078fdd013e0344808536b8df21962007c09f202203cc87c90b5233a003c8bd931710b647bc035905b008a023422e845b08a246348c3887b22d51fde30781c6801f03cc87c806b001e3f74086c04527d9003e07990f909da0bd4035905b013e404404a8039088a4ca4046809109de01240238127022e45ac863908307c6067c02d80e3001e0432079c0f3231a11743fb47fb847a071a3fbc7f700d2027c9fe90108fef03cc8c687fb230e1fdc82d908326d645ec036862b08964fdc2108091011a45ac2d1802f008e01142688511218e3f7426085fb17164fec0f5914ea6d7416c3fd9187025e038c3fb809f20221894580c4f302ee042a079c7fb230e1fdc82d8619160207e40f7914f218e0f7c02391a109a603cc8bd92b5210604bc977d35909e64cca8efc0e3012a00e48ef52b580d2053404451df87ca4dac9ac4b018c321fec8c387f7013e404482d8b01218e011c902916b0c1e071c11e92ee9603186402e803f0bde2c0444582230c9a22448e081d304ae098415d86e723392c0630c91de8ff7116c3fd47fd808e070a3fdc7f7039a027c80892e7229e02440a79083064205dc17b8b008fef108c04887fd218e1fdc8b585fb08464ad4973914f03d6416c02082d9036e20343fd809f202201740a7908302ee0bdc08447fda0b61fdc8b5804107c6108c95a92e7229e027c808805d0342011c046924300da420c8bd80e305ee))) (q (q (ReplayFast.packedGroup 6 0x10742534283850e0d8414148838ae6510c44154b389661f1aa58cc2506523112a57c11502b952b62c291c6a8bb0e6c0b9458d8736476c242858ca89b5134a2e8b16a9570edc3de94a0a923160ca4854a98c6e0782945c21305224a2aa28c4c901d1513658b944d28a1529e1da82baa94b0e3c3e09420a89b2c5c0bf8b17289a4e9c554544d8b0a5132a51c38f23e11e362cd83b10e721e32a50c38906820f6aa4fc07103bd5276464932906394a6694c88e0a9370ec42cd878aa93316842dc5497876e1edc1ed54958c12071aa49c7c10ef647c4a01c60528061a5aa48c7c123e1523e2bd876ea91b4a943b7548b8526511a3c6c1070f1a202c0bd5489907a208c1175487a13a44cca42c609038950c62bf9430a9070e340b754738ce60e1443e80a528e5520630686090efd51fe1da82b707b951f620584a6a8f719dc2bd8770a8f30e6c8f854778af6220aa3ac39b23f951ce9528234a8e31c54170529990da1362344c1d925311a1634486850bc94936198924ca7b30ecc9ec546f87021c543b6544191721b4c2a59441116d51b635191b8a8d70ae49a142ab86620aac1e354698c5a1952a33c6a30f150b861c082e10ed951964198806a8c7182c20254618c660782a2fd30d10b551760c48c648d631ac4140545b898a03a2a2cc1ed21a1515e1258609039151561db838b0f6e0f748ed8591048a47c2a1cc38b056650e2a29c4c10a1d0c0e0e78302a8a3062c648544f8b3a14d42dc544d82fe2aa2a25c58502e55126038802ca88f1a8c45c54278b9a509aa22c59f0b7120d64158834a887239442185aa917322e43c5544190ce11da418c73919710b8641882e0a87f0d9c126543d86c20932a1dc3b70f7a0f72562c677158950e61da83dca86f16149d354358e721e22a19c2c5107950c62ce852d0b7150be30681c4a85b401c0bb907ca857092c10c8692a853181439394278bb61a4aa12c6030389508e0e281c30b9200440f1542187660cfc1ed525b80ae10b4312808324b6104aa0fc4d10a56482c0208853281d50760a184d10082478c1fc539b808e071a966c44b273520e676f82db1071404631281d2801f003c24e9010919b00dc0a588cd0a29498e019935b24c64b329d8c4d527615066307844d247109f6038827ca817186432654038bb61caa52dc2f702ee2b3a52bca5714b21e7c52d51a18c4e46829f3c0330866503a921c04b038d079630781e4a3931b845de51a18dc219528c6c4590ca9461e0f191c9118545ee0268402a2d717bc05144098c1e013c2045011a8064042898c0370105431e2ed85cb0e55420e2f7905b8c2619327eec27305753dd617381c883cb013c20340f1a3ba0fda007c00f24863f72007c0f1231a07940078f752262108c2178437086a45ec8c3916b009a12048ce92170806179c2e4860b218e133440b91a1006a416c84182df0256038c9d2d3a5036d44c6a01901122624f9aa01c00f01aa3dd29ffc26127bd467621d9238a26346740078f7500b203c48c686130822003c7ba805903ca218c3f79131010604e482d5131801e3dd4019905a81e3003c7ba80f101c244c29f7c601089e48e60269238894717e405144a18942128a96ac61f25a93b7e16d8edea7c317fc32a50f98bf60fda76fc5f9036d03c60078f7501e2036c7ee4467889e196213bc4670cd509b63158658848f0b1c18f40f1801e3dd4078802f006a091c86340f19dbe1be49f081e5233a003c7ba80f121f2187c9f787e90106108c13b917b0c56126432c90110c060984863826d03a54fbe8ce861f27c207948e0924903a60984808849922f609dc20840f19dbe1be49f081e5233a003c7ba931f20224fb404187e924924c5c07853ed8846197241cc839066d4f860078f7500ae014c87c931f202149d693a8082a74b4fbc07b514f89a2501a76fc6f9001e3dd495f8147230d09ee9db87e884db003c7ba8035103e1fb4041827704da45ea13bc00f1eea09ec214804d22d509b60078f75093209b2120c6010443114c32d41e5801e3dd476f8edd0442004413b918d24863f7402590c703da07fc10190f92262453c31681e5079e090437c82c0a6db180c32d52bf88b21972921c00f01b63dd213bc0110026003c7ba81fb041a081c87c9131218e012c7ee800f1eea033c80882730199088611082771fb90c2e316865a860f1be432e42e58c72078a13bc00f1eea3b7c76e80cf202209dc8c681fb041e083410390f9229e44c4863807104e6077c0f18307061617240e481c705ca484e11b837284ef003c7ba8edf1dba490c898931f21f207b40fb90c7229e180c0e481c7047608dc171837304ee0f249095243801e3dd476f8edd03e607fc87c90c700e24fb213dc00f1eea108c21493a48443003c7ba8221218e07b487c81ff2262081c8c6800f1eea4c7c136c0d5202108860078f7504f6453c11090f903f607cc136427b801e3dd4104820f04db44c48c68247847a5012110c00f1eea3b7c76e8221226208348c686030c5a195c258865a8443091c11e81c70e5e17242e582e303ca09b400d81e104420c2c1b9424785ca091a007c27b001e453c8d2c153088f116c0484321872605ba047d36d0821003e04790f9001e189430f93ff22f5003e0078446814700ec1129244801f09ec00790c70bf217ec8d2400f814646340079131011e43e40f8832704f6) (ReplayFast.packedGroup 6 0x13ac30d48a58be61b34100888b101e224c24b8d31084e185c32547e381ba06e424e80d71a2517d6238843507ed06e6233801700320d6c1b682510ad615841b185590ace469c4c682810bea06e40ff820d041222941b485671a3a34e469486030c5a4bf43f148a581ba06e244ec8a5242a0fda3f1c5e529861c3a0dcc5f506da0d8c4c682810ab215842b58567234e119c00b801906d206e43f183ef15b608040fe8cfb19d618b430092fd0bca1c3c22792c28fc706e4667835b06da0944233898d11621b0c331825719de235c44e88a9263253120dcc467008e35342ac856b009212341ad836d04a20d8c4c682810bea22c40b385610ace06e456d8d2d040207f47428e5f26e64bc41798e931b8a3a0428884f5150e029c5f341b986da0d8c4c68467008e35342ac856b0092123436186630bea0a0412b802f06b609442b085670372347446b889d11521a9c30e9209273106e6361835b0ab20da42b3820103fa06e42388d391a2e34a422e862d25860bcc6a284e705e2186e26a82df179506e62f9866302ce2a1433e889d114a229c45492150fc61a9c1fd81b90c22186c07788c31b2a0c446d848b18ad6059c2ac8d411a0608a4024848d1d1a36a423894d08beb2634233802f11622f0456d82270bea491440688a929a6340c0248e8ca9a7095c1b683630cc61b0c353861d298a01249048e7ca98b0db41b1920919e52f061ad836d04a2095c1b182850ad615641f7848d1782531433186c329a6333c46b889d241222a498c8cf2a9a7011ca64c0df1a39531668180471c012f062f9802f044e49144068811115222845e094d51a812f0633186c30d4e235c30e94c495b72b6c027804919bd2b6e67780471bdd22c64c68467005e22c46a68adb0bea491440688a906da0d8c12b80dd1a82482433186c30d4e187469848b186da0d8c4c6828504ae05a40b5921f01ba35045e092090cc61b0c698861d00b21a9c20888611161531e18792b6978334b421494c495b7037468e4a7f82d2049c09f812b1bd636e4187811a931b263453f816b01a62b6c0668cd295b703744c6ca7f06b60db41288467131a531c6a68d1d199e07fc1ad836d04a205aca648b4294ff0d6c1b6825108ce2634a638d4d1782059c4c98d1304ba29fc0bf8ada978315642b58467009212341ad836d04a22634a638d4d02d6534c5e081b51022228446b80d3019a35925e0c04902d637bc2388bc104ba03346ab54d38092535c6f7847129a5535e024820103d2534c2388e85244a385aa69c2971781531e6a6856b0ab2350470094d31a0601242468e8d08e22d2410081e9298d534e0b381ff14de534c6d454d588e22d22a69c16d1a81486e24c921a931b0d6c1b682510ad605a40b3855902d6487c246898d1d1a35046d48471045253460b68a84a98f38ac9128ec4931b15642b5816b02d2487c2468467008e0d6c1b682510cc61b0ca688d2d199e17cc4c68d2103c618443168d39041a531a4c6c1f31319534611494d108e22f0414b8b48a9a303746775345902e2676280831e931b096c30f805712434d140e9446786b60db412894cf08ce0d6c1b6825102d20d8c0b589211a9a263414081a9134600b24c6cd4d131a264c2b581690ac205ac4ce81a9005a0fa425354c984ba03346894d4d9a9a532469e4d4d844a08a46fe499d933a097412c8e2a933b15ac2b085590ace356c12d921a932705ac066492188ce0d6c1b682510ad605a41b1855902d6393c6928e531bce264c115848d07ce00b40d482811c1e263413086df819a357a233c35b06da09442b581690ab205ac36f8e4f1a4a24846f3822b132612341f3802d0352383c2ec85d112ae07bc72586e108cd264e6f3822b02d205ac4c984711c7e0f9c01681a90ba2383c202845119ce07b44ab49219a4a393c1ad836d04a215ac0b481670ab205ac0d3921f005a123471f8471132a029449046df86b60db412894cf06c60d6c1b682510dbe127413f8d4d0ad605a42ac816b29a208a44ce898d005a0f9c246899308e2385c12c8d64a9a334846898d1d04b2089c4c6499d86c60d6c1b682510dbe127413f8d4d04522634a6884ad133953460b382291226029c4c9499d853a2672a67c16902d6071c0d385cf0059264e0b4816b1326265401654cba99607a40ff8ce2a997378c0f98cdea7f74fec10081f51bc54fee6fc81e91c45353669e849d122b034c6b946df8ad605a42ac816b035200b41f385cf091a1b7c69e8915038e37f248ac167044a245236fc5590ad60f9c24683e92996089c2fa8995299e34b469880430dbe34e43668617084e08049fd888a8dbf15642b583e7091a089c4ca94cf0b9e1b844cf86cf0dbe3532a67c2270b9e0f9c01d8471299e3a14370899f0d9e1b7c74b54cf844e0fa41f38e7d0bea1b3430b82011116533640788930c91532e2e78167299608a448ac995014e2452a65c1c71a3926360b4816b131a262401654c9844e3472a63c16b02d2487c696802f008e333c68b8435272a192c26a88991a8a1fb430694c7027e530c69454c78106035c02c8d13298b1264698533389e24ccc97454c385ce0712a60c3ed07d2143aa5fc6070c0a138aa5ec1ab035209faa5dc4c10a5e139211ac5d50b921caa118c235069608c2a5cc53109c94c0636d9300a96f0e6c3bd54798b2251e2a5acf21217a07ec84742878b46)) (q (ReplayFast.packedGroup 6 0x37469884991209186e30d80a1199e340c66f86c70c2617bc10094cd22d5186e04780a102d205ac90f88ff199e33bc2138cf30932186a47fc16b02d2487c050843501ba34b2047c0a111fe023c06e89069247014c02a8d6b102e354a483c0a1124e05ac0b4921f1a5a0284106861326aa241c4488d3124924c42047c0a111fe023c3638923124f249c6a0443f8c0e10fa493c49d1209248e05080dd11fd023e05088ff01ba023a48ec44d08fe245626f8400811f02841068d1d0bde241c698861700b2023a483c4990142241606b80dd1a252406258944c91ff028406f8cce914f019493047db840245aa36fc4971cf910fe23f930087ff01642094221892e33ca07ec66524d1028669288a70442392c48a80a11c7634940dc836d06b60ffc07e81a70352092c6f38e0f007617bc102861911fe258432689571126224405591ef17820fdc721843f1c7d03f648a80a11a4a1b7c1ad836307ae03f236fc2211c9624540dc944d07ff10c4525931c81fb059c50b851902d2059c2ac856702d6021c01683e71c7e3644272816d09a2248a050c9150442392c69281b902d2059c0b580a107fe4c7436f8e5901fa36fc3ed925b26e6383c6c8816d11fe00b41f4892709e6390a47fc167034e243c47cc1ef1bcd23d61f383e908c11f6e69282211c9602840dc891507fe4c7407e85190ac2159c287841728991b7e28c8e4b02d2059c2b0856702d61cc436f8d9102da1f6c092850d07d200b40d381a91bce383c0f7890e8fb705346738167061e383c0fd8a7c8dbf392c0b4816b1b7e1b7c01681a70352379c70785ef03de4dda36fc12707ce0fa471f8e4300c64ccc2688d9087ff028448a85190442392c69285610ace287c70792fd1cb20ffc6df85110dbe108c21593291c851b7e27a86df0fb6339c043944c8fb7469c0b4816b040e379c90f8e3f1b224f9c8f093388dbf469c3ed918c87ff14640b485610ace0406187812523da143207ec14d114d028648a82211c9606e40b480a1023a046c17a830f0626383c72c80fd149a1b7c8d381d5231a015c4498ce723de365207ec5670a324c74957944c814324540b4816b1b7e0ffc07e83e7014200b40d48e0e81fb14640b485590ace05ac71f8d9109ca13440978907120a00b2050cdbf00c208847258619037224541ff931d1a4a0db40b4835b02ce05ac1f3921f005a092c6f3803b0bde07bc05080fd026e339c21f81011c8503f647f80a511f1028603081a102ce240447a891d1322251405080fd01fe4e5a98ec423086238fc958c60716d10ffe48a82211c9634941ff8e0f143f287c526c4370862339c525c0491c7d287e36f8619234e349432687db912647bc6ca88a68dbf07bc0fd8de7008e339a1ffcdbf1c960ffc02493731b2a38fc6c88e5910a610c4268812f09ea1f6a1ffc3ff1c860db41b18ce724121b7a1ffcdbf0a32392c0b385610ace102c30b842b09e64d64287885b23de365467381371496287c23083ff014e29326cac0491c7e21ec6c849158442392c6ca8d2525624c74673842f12294c760248e3f084e48040688d5ea63305a4281811ca563391c6a6925b914e34928d3c5ed0bde38fc0278de6a31b18543264d959c8e088472581b9187638fc0b581691b2a00b469283e91c86391c2138d4d114d36561108d2506da0d6c0d3824b1c96069c6f381a91c1e07bc0b38bbc9a9b116ca264c3b8c0e11345b4c47f0809088611087e316d206e25f3c6eb0cad2f2e02c820317952f7e0fb8bcb8296020a5e0c1a91c1e019431281a71bce05a48e0924926b24ba42098dbf1cb213bc092831305ea38ec0f592f2977b255c052890e8fc705a40b5931c844306e4692836d06c6088467387e316d31bac9e04b45895219623f1c6270c5a0a0436f4221844206e43f18e4708be2a1e375865c8fc738fc6c885590ace146426884e50a3217f42b085670dd6117432c862b0c52390c72c850d084a13c4641445388ba196220ac5fd0dd64632110c1b90bfa013c0248de719ce364411087e3082a114a541cc3b0f4630f220acd9119ce1844316862b0c52383c7218e5900ae4ac46df88b109de2a0c0a892b705ea4bcc40f886108291b7e0b580cf0dbd2a0e72c8e0f1b22379c1ad836306d238ec174831d05b20be45b448b182d20d8c1b4811d024a054418e47e39b220124673802f1c8e0504229862d0c5618a47078e431cb2119e278925a88a71bac5de443d8dd61962110c5610ace080c0f68e3b1c1e4bf4978862d118639646df82f500aa0884723851109ea232c3ff885f261e390c21e931a86171804229830a8373119c0dc8d250fc622c471f498d8d7e192248ace430932033c6af48b18092229a3f1c1b91a4a393c23387e30456379c02388a781b6339a3f1c5590ad60fbc24681b91a4a393c238835b06da09445f541b988ce00bc1ad836d04a215ac2ac81b91a7a1f8c2468e89114e33fc0238d4d1bfa3694458891508ba116c7608eb309a2503248acea3008e059c48a8a83014e2f7a48acda51bfa0d6c1b48425084e3acc76082f31cde0ba40fe82d9168922c60dc8d3d09322452453c1b901ba34f2452c4991ae51f8e69e804901ba33fa30dc0d319a506e61ad836d04a2119c0dc87e301be00bc6678049008e34b46a68d1d114a34e430d862708ba1b849f0461b9a2e3474696835b0ab20da42b38d4505e2) (q (ReplayFast.packedGroup 6 0x1642278ec10c2e1134759842302d215842ac856702d606e46fe921f009e183c6d2811f272e083c03880751cde35cc6e9850f1eea13cc8ef8ed909ce134c4f3411f8256114467f844d1d6636940a081b91bfa183c027816b02d2487c018843b1d4601642278ec10c2e108c04187e90fda4704924889907fe4d6447584ef1ba63b6403a8e2725e60bd47ba815f023d06e6095845119fe00c46d2812b08a233fc2278ec1040e17bc21d8ea3089a3acc0a092c6825706e400889271d1251341858e2729ae35cc039806700de3a8c67f8dd3085e10b47608eb327de18049728d3d080e369476c94d900621334071812b1bfa07b42fc82df274953669f7836d06b61fdca648250a9af249c7448c2301a234f29e0cc231a794dae0bb8acc861751344938e89037201e40358ea319fe10bc2168ec106163aca493d44d124e33fc21a842908663b047518eb3299206e40398d7301ae393a4c4c60326d5249e0dc80110ad60db41ad856100ce01ac03680691ae63a8c21384251d823acc4938603280a262412886e38dc6129a4c4d3c101b2393a493cdd302ee389c1b183691bfa0bcc737831b03d6196617b8ace8373196476089271a7a06e4a6b8e89131253640688d72a9b305ac24e80cd09323b541398ea30c26389c213806526a607ec0f78cff008e37f24c4d4d71d12249c0dc86591d8205ac4c48499019a3a8c1398617084e389c032935303f6023467f4989a9ae3a244938d3d0cb23b041b6816906b605aca268427086a3a8c67f83e9092e00b471d82531ae606a4713836d02ce0d8c76a828904c2245c0528988a9af536467f94d70119536632c8ec102d605a490f8dfd07ce535c01681a91c4e07bc30c89270372015ca6c8d7309323a8c2179352a9b3249c0678d3ca6a705ac9a954d782d605a490f8dfd0cb23b040248cff040e249c0dc8d3d29ae3a8c30b842f00b2033c6b99353819a095c139841126a6389aa6bc04919fe249c69e8499019e35caa6ac60b1229249e32c8ec118463a24493804519fe533e21a944c924f196476094cf1d46125c76a861307d2308c74485ed02d2059c0b580b9281a00b424c82231c4e069c6b98dfd00ba098402181ef124d53468e19244a99f196476094cf2899308e0268c22a99f10bc2138cff1d120114611c48124f92d5e1b6835b02ce05ac05d80bf0096093232cd4d10cb2115c67f4659a9a24fbc74486591c4e015c6118b571d4610a4312927115a6218c41081d304ae03249478d7296af389c611836d02d20d6c1b1836902d60fa424c84970c5635cc76a828904c22564016804b258637f46d28ed905e20b7c5ab4c2383e607b47278dfd009608f4a674659a9a24fbc744836d06b60d8c2ac83690ace18b40f194d507d24824a0686f9009619646fe8da50bfe3b6417884eb05be1354611808116d95356a6893ef1d12531475154d388521042a68c3070371532637c92bea98b10a4a26540d82d205ac0d480790059249e4939244a783012c0b3816b047a02e271dc16902d638ea9cbce2703f63b029bbc5e903f6192a1c3c57d070e1dba988c91100da02440a98990a4b710d421b8e8085cb01e41724ec59c02081c76251e1a3c2383c1068e22a3c307cc0fd8e4a9d3733cc21588ff187633da6a0c31b03e22d6617b8b589a6323fc67d4b69907a21fa581cb0301923002050c08f0142349406d80d119ce019c6af40a181c2037c06c8ccf00ce344a047c1b9011e24440504acba89a26465658991084e10c474d4acb9cfa3a142158e8093234c4474f49398b9e174401649118c0e01242288b6881432644050836d06b60d8c48881a70352092c9fd8957127208945658993093a0a02565c1a91a420d8ca5e8d1304b2256249cc167121e069c0528d1c9223023c0508911008e5324047891106b60db4023824b12722b2c0508d31044a345a698c93906b60db40478911008e092c92d80a102ce350469691e1010e51342138d310932036468951e19a5a15642b3809108b6139469a813d09a228d2565c167159605fc5374d41844a350249cc08f1222011c92d80a10402478468e49119322023c050816902ce05ac01685cf122202241548939123605fc4a1531d899e27b249cc7e306b60d8c8d993d90392230c9fd49119272059c0bf8910a6231094757525b932234e48f0c0df0141264604781b90ad60db42b083630bfa1bac22e86590c4e18b43158990a34f011ca67516b8dd2195a72cc16902d60f9c024802c9c77069c023802c9b2b0db41b1816b019a12941404d4182da29ba526ce8d1b5239cc9d894c31dc5241e9d485108c3712646b7408f811e186c4834915889a245230dca4d0c3615ac2b08d410c56129a6a0ca4d0c3606e437585fd143e2f062218658968b1f8c32a4a4d86da06e437585fd0c360d8c4c989450501292e1ad836307ad287e2b58561094d26461408993094d25163168656924f470c0e9461b83721b6c30d8945124d25864b0842d08523a024b0ce7d08663a6a4a2c5fd2602189c5a24927811e241e0508d3901ba33ea36fc0190bc9186e04780a10c361b7c06e8d38920b1184a2646df8c4e06e436d835b06da092c30486568c37023c0dc86db06b60db4125860924a233ea047c1b906da05a41ad816b011e186c36f921f049610fa36fc49711fe10d421786de91ff33cc2138cee8c37023c050861b085e) (ReplayFast.packedGroup 6 0x4bc0858b0108a624e4a268d1b0de60afc160827319fd24e6735806b0352396472f836306d224e421884ed1cde399c692c5031339346e222836306b60f6c37890b50ad6158468d8273094d346e035816b019a0aec67fccff1ac5114e2fe86ed0c5a114a580c12f1c4e042c1ad8363025639ac3768b011ac6346c16083db08ba1bda68dc06702d60334376816723aa4fac50b80870cb933fe12280d11a512c06085812f02ce05ac0688d29008a2b2e12280b8825f04bc0088a8790e2028249cce6b1cc6109c72f49298c1209240e3412f811e011468d816902d624e401681a9125204ba49cc36302160d6c1eb8906925724e40c0818d125524e648d81831389241e0b389069253117422b4197928624340cb894a83b737e40f58e22825704ac10281f91bc504ae6f581ef1c25042e2b085670256054c0a681db021606a497e8e590a22110c4949329159524a60d4816902ce05ac04387e3005a230c19f8907920e250c0c9890c920f05fc0c4891a90e3121493e44438bfa18b45f3410b825605340a985610ace042c22185fd0896241c966444383b6042c1f48e3b0256054c43889110886111422b8499289a10c469c80d11add23e60b3892902fe2522224c9f9061724bc0c1894c821724440ed812b02a6042c2248a87010e24e46b9842302d60334093836d02ce0d8c24e84a909620a0434b8e2705664a0c2218871061634f2438c8f91be9110e2218e1686170c2c71193231b190c2e185806510e12a1e046944d00922642224c1db08ba02340228dfd011d042e085845d150d042e0ed812b029a054c09384490846021c488810b0372346c047410b8ad615842ac8567160236e46ab8df9273236246fa8de301c605dc279861902152c062b3855909ca15842878d2511f233fc7118dbb1c36363430b80e3160133fe67f830b03de110c6e784d102ee13cc59044498256054ca2689111321076e0958085289a04ac042806700da4c442b0856b088d04ae2b585610256076c6a9806700d601b40348dbb1b7e07d42244d5383b6472c0474d1b8492469a0edc12b02d2389c0ed8db900d2047408d83130ac2159c048844508b614320edcd1b0de6076a68dc12b0ad61584033806b00da01a46dd81ef0893373c223d3c9094d076e09585610ace393c0ed8d1b08920c4c6a984470a19354e0958e4f03b6346c22483132632159c9578090889315842b38dcf03de36ec97e85170a2211240484d1b82d215842b3811b1b9e07bc6dd92fd09da145a0edd1cb02d204746e78d1b03de36ec73781db03be09cc6a94e6f888a4ca20edd0b503b609546a9c0d11aa5076e2b5856102d6076c06684a69c9f117432e4e27808e06e2095c12b0022011404781670ac215640488dd325520f5450b4dfd8dda1972136c6ed0bfa09b26e9c167250124e60b4816b127136961ad85590d321a5c302877a9ae705a40b585dd0bbe00b269eccff1c3534966b781ef1ab523e675781ef1c3d04be9fd8e4b11f2383a095c91101f615842ac856701220224211845b08ba1114028806700d6143c272812f1a7a18240dc81c7049234947428da11d3e04ac7574d25834218640fa8d5f1a4a391c72191df1b2134f62b3855909ca158407d850f0616110c67f812b1bea07bc7574cff9d3e07bc6f844439bde07bc742430b9b4207bc6c441b9847e5252097c5670ab213942b080fb0a1e387c70d8e171b1a04ae27984d1025e294208fc12b0846047c74481b91bfa010c2fd830b19fe116c22e84451d663b0475186171a7a07bc1028e271cde35cc6e9935910b647bc2214d73829a531c95a4d3d82560c2c67f84451d461174760811f1d1206e46fe85fb08464acc095830b19fe116c759811f1d1206e46fe85fb0086108c221d40f1b490c2e2218ea300b2047c74481b91bfa010c09584231a7a3acc22c8ec1040e0c2c041812702ce2892185c12b1a7a3acc22c8ec108863a8c30b8059023e0c2c7444d3d88863a8c02c807b023e3a240dc8dfd008604ac21185610ace14642308d3d1ba6143c09b8ed5010607b40ff8e271c9e4c7c06a8d729dab04ac03d8443023e14642308ea31d1206e46fe85fb0086108c1ad85590fd61fa48f7924925ea0fe498793591db2133476e861d0bfe1c0c99e8ed50e4a1e3c8f84d3d825601ec221811f0a32118406a8d7300de34f42218ea300b206e46fe812b08464c7c71381ed0c4a4d4a69ec1b902560db41ad8167049a023c25480be914b051c04144439b4a06e46fe812b08863b0410384411d66047c744842324c6014c452430b86161fa20dcc1b9008e33fc02580db1a7906e6095842303723b0422c8eb308863a8c22e8cff00b2487c6d28141023e3a2426885670ab21394301835b26663b7431487030cae1c9437a91f0a43f04ac0dc8ec108ba33fc2218ea3023e3a2422c8eb30c06108c0b3816b1db24bd44269249261e3b7431486570df212dc05d80a0837304ac0dc8cff08b63acc90f8ed9023e3a2426785670ab2138c2228ea30c2e17b40d3842302d205ac6d28041281e213492493591ba601a44f6802ca43f04ac0dc8cff088a3a8c30b845b1d66047c74485ed08460f7c7378da5240a50740fc84f109e6389c76e83191ba53dd6038892784e6264a475c60d1ee906e606d81b886174924a6941b98256059c0b58d3d095202ea08fd3c1025610ec751845119fe))))) (q (q (q (ReplayFast.packedGroup 6 0x9846af43178876042e23f92168203047c080831702161fd43ef808f23c201c43f047f58fea392c1038de68feb08340ff8df88fc31f84085c317021602846738cfb0fbe080466f47e1862e1f8410680d71add1f8618b8e4b040e1f846f34317862e1f8605087df809624a218bc10b0886040a136c5fd22d5058690482e48207532c7078de703da339a080c11f021615ac2b083630ab2159c4c881010bfa1bb40818161070609b434f879b0fbe28743f083170cae18ac28687f11b76215c1b185610d3e1e6c71987f51c351fc63b9873b87aa1f1a18bc991020605843ef87e106c615841c1826d0d3e1e6c2b585590ace0c5c308862b0a1a1fc46dd873b10af07b49cc8e070feb13c43c08cba8e7738bc7198e1b0dfe1e0439d930e8fe305843ef810b0dda287432e83630ac20e0c136869f0f360f5425787cc8fc3387c0f68df48fbf17f411f86ed062e174c34b86618952197218bc5fd062d0e0e37685fd265509b69e48161020617f44c88e2b1b7e3adc77381f7037208fc0958e731b5200bc0e28e8d29860b542198ee3124e29320b0c5fd0dda2512081c6ed0bfa2514081412f85fe13d462841038dda040c227865c8257013c0dc41038216335c4c88cf70dda15642b384e519de1344081810b19ee17f42b083630ace4cac6858657279217543158d030f361c94679850d0ee613c468787811959040e081810b132233dc66b84d100820f8c67181a10dda17f468385f70a2a213442988c12656342c31186ff269a1c5c44382df0ec219846898cde8207042c4c88cf7084610941368cf28203047c4c8810b02d204ac09781af0c1206e411f804b29860044017804f038a0b54080810315b633ec67b8cd71a0e17b4218940f09a2214c3fa920b11824d049a68cdb0dfe342c189811b024a049c9084103820605846d08d391d923a140a084d10bee1f7c9f3416183f6496c6908d8d1c5e385c97a81411ac5040e75781fb1c3d040608f812f0c1208fc0e282d50256530c4c881b9009e13a40178011009606bc145810b0ac20d8c2b381011eea4bf49a5879b0a221fc41c181031ade35ac6a88d7b1aca496c0b092f48707373c6e28d851b9637746ec85ed27ce134437f933082f3230438d41038206033c69a4103820613d47668e931b6217b49f38161a3ea4d02081c16102ce040c0d181a5132e24944a389f7070605e43ab94888207040c0678d488207014c2748acb1b4236b46cc8d1724b6185497a84cf107e0f8c04a88571642040c3f04acb819e34e46a28d2d24b64bd4493c6ff10a91fc62b085670a2200bc56d8cf719ae333c66d8cd31a160f8c9a084d101c6025402d84f50fe2279c3e8412f821634f4097810b124e24e67ba8cd2924f042c0b385291aa504be0858d3d025e249c00880711a4a033c5658d38924f042c69e812f02ce249c69280cf1a7214a61228485017d04060b485610ace01d418c8100825f2644103810b1a7a04ac09785290022013468e80cf124e355a294c991040e042c69e812b025e0f9c0d4816902d600b40388d25019e2b2c68e412f840e37d469e8def1b1210dc103856b0ac215642b3814110f6134442688532492482c0978e0725fa4da403c807104ea4e6469293171d8904be21b930f1be214a48f684f51b7104ae0858939025e04ac711412f99d604bc67d4939821624e44c881af0c1206e411f804b005e071416a86f31fba34a456d8ceb19ae333c67d8cf7028621ec6b1c4d10fbd34a66b18d29019e34e2694c20f019e34a26f5c6c5196124e649c8cfb19c607e46754d639ade083c6b14a1d943a337c67181eb19d5378e37893be9597059c0b58aca9b7f38ac0f68e009b77382c0f68e369a7b37f469e8cfa90ab21549a64d259ade081c6ab4a9582da2a52689c23f0d2924e649c8dbe943b287410181f71bc5287670981ed1bd5264650e8dbb1322004403888711a2526466dd8d251321388e73582071bd504ae107812a9a27035406d8d129b7728744c884590de637f411f82c11b7611646fe8609038a0d6c1b1836905da0f6c96985b71ba714f46e94dfd9bfa388c0f68df89bfb07ec1038de29b7f39ac0fd8e129b7708fc1608609038a0d6c2ac94c306820f543bd8699096a374a50ec991089a1164379810b02d2059c2ac856719f633bc6dd8ce303f207bc6758cdf0c1206e411f94c3009600440e282c119ae13ac6838ccf06760d040b684d50236490450e4dbb9322042c692801100e221c46698d5381a2333a692c4410ad61584493934b094d2646085836306d226441368cff19f6354c6928ceb03f2338c31c84ed268a4ca26a9c10b002201e40dc8d3d99c607bc66f4d25a89a09b40858cfb0c8a1bcc1b68363092e12646698d2519c60a240f782bb047e337a692d1ed19b6346e0bb8b3699ff0204a264991a89a02044c84b019d3e10a47424991a89a1bcc0858167299234c467d8c230c8a333c94d8cd69273083c0fb8e22825f08141078cde825733ec1018df8821715ac2b0812f025601ac85a810b0c72249c253410b825e042c095806b127251340ed8991216a15ac2b082551186129c035836306d234947374991835201ac72c899109da39bc50fc09108a7045c0ac41db8dda18b499a412b9272114c0978e27021604ac6fe81da9273114c0978e27021624e4095845d03b524e6222812f216a01ac4938a1e88a7) (ReplayFast.packedGroup 6 0x15ac08f443f870633ec3098101023e224c21f8cf70ad748846879363247a341c677877308fe1a6221fc893070633ec3098101023e4d8c68392211a1e16dc9698dd3289909e6080811f0bce181c304860519de337c68382218086265c66b41e7870633ec080811f0cca079c6858615044209e43878d070bd61bfc326889323de203c45f803b087e33bc2b586990ec21c5c26a8cd68e1f02d4080811f0c0a1dcc34a8693044608fc237847f19be105467746ed8a0622c22fed3b119ad09e608f838319f619940f3849706d2159c67988ff1d3610ac1f38607002e33dc2f2847f122a1c3a110c38319f6079c6858615023e199405a81010ac20d8c3cb86bb04ae09d413c8ce319a601740e9881b101e00ec1108497087e23fa110c5fd0441079e24b81e68c3733bc2b5c46f090a249401e8cce80770e0c67d80b50202047c11182450075079e679861b0ad6108c0f38ce324e2047c332885b101e1bb41c18cfb016a040408f843f1846088c01dc23f199e337c01d888a8ddb02d4080811f19de12a46d28223047e2d120f3c11f0ad633cc30d81e7035219941ad855907ce181c1f084a90d2517f605a81010bf9186e2b58423016a040408f878f0bfb095c13a892919c515ae1c18cfb016a040408f856b0f1e095c13a849719c633cc30c806503a6264c40d88ff1d36109c407843f005e2b6c111888a8ad7047c332838319f6513424b88ff0c0e15aa19cc4cf190d075617b81d483cf33cc1c18cfb016a040467788ff0bda4a8c44893b719c6079c19c8cda8ad70f9c1ad85591d36005c1f0844788fe1a4a1c1c11f2792111c671861b19e6047c05a86ed020215ac2b084a70706342c9f6806502d622ec4c98cdb04ae01bc0664383816a0e0c08f44478c36047c05a856b0ac23dd422340c182ee2b9a05ac5fd016a27dc1b683630fea0a1411080b513ee248c67d85fd06c61fd4a5e8871018233dc050840b085628740268904943b05a40b5802d11ea5132491c11f0bfa0db41b187f5050a1b6c05a89f7014212140608cf702021f7c9f784972676337c6778cf30446010c2129407099e4f1468347f590e21fd491280b513ee17f40608cf719ce0284080811f19f6248c68186c70c2628746798a4d19de335c21893a2943b15ac2b0947c92471fd443893468feb02d44fb85fd19a6030467b8ce70202047c671805d0fea33cc4918cfb08564e0a491c0b513ee047c0608cf70bfa334c671805d0fea33cc67380a102024fbc677842527051fd667180a119ce293424b8cef1a06248c3fa8cfa924717b4218926090e3287405045fd818202d44fb8cf70142040408f8167090a21c424c8c23017e00bc0258cf319de088c66b8cdf084a453a20ac5fb0829030649185fd00da2b2c0604923816a339c2fe849901b2334a2fec0b5023e248c2fe89f70142122447f944c93ef2b2c4fb45fd8bfa02d408f8cfb15962a1a491c45b12452b2e0088045011d24a60328992882b010c20a4923925217f405a8cf319f6185c05a80a119ce108c226892319dd265e9d882df27e1248e2f6811f090a04040b38871017e00bc025822319ae337c5909407102a203c26a92151126341c32586050da2343c3b989229253116c35e84230bfa02d4080811f02ce02846798cfb0c2e308c242899719de02fc02593910446337c449880f164117f622c85fc9247010c2fd90f907f211bc26692d08bfb047c2fe8acb28d2028408f892312512d1666f8b21808617ec9224929823e24a408f8acb0bfa2d12565c6eb023d265e0b3816b01721b5e34680ba88870084939441587ee479492240b5823e02d454340c1932e023a05ac0c1023e0044047804d01c238fc05a84290866390c723862b082902d607080b51596390a05ac011011e038408f80c1020201642218e0f0dae189c05a825713251b5e7078e530dae4b246af49938c4a4e2a494c0110ad6158420a8627094e1b5e1b683630502264a05ac017003217f41ad85590cca1b5c2f286bb12521a4c05a86949597030430dc62b0c36047a3fcc1410ff129fe2fd93e88feb18ac30dc5fd0dd62f02060c11f0142030421184890fea186c2178435159639f230dc0c10142047c21184890fea3a14214861b1d3d27de4cb80a08fc3069c025802c818303040708e4a8c37035c30d40c18142047c06087e1006e00d452689f68fc3028406087e107d229fca06804d1c7e2b2e06b84991ac929fe05080c10fc2287408f8a4d1b2a38fc06b8d64949b181c8ce4a1d9246047a3f0c0a1023e1f84491c01110e11f860608497124617b4060810106da0d8c1408a1d1c1e394c02b8d9124c6391c22084990fc22d7250ecd9501ae356c526805724c1248e06080a1143a035c49184991aa1287624c80d51abd248e24b83e9281a012c31c80790bda040406b8a4d14fe184c363889311324e5440787ed09a228740418499124529fe53f8a4d26aa357a53fc40b018a29349aa9200949b15ac2b085590ace486a50eca7f01da06da4fbc7df1bdd030605080e11c86016408f816702d6030408f88710c2e040408f81670096379c24280bf0446222c9258410818300bc01b80351c7e379c24582490181265e438811e928f1214060492992521e3c1f049298ac20d8c1b485670e1e1dcc3cb492788de24962f683f68f1f19943c786d90d75215e21d92b08feb392c21a8e3e8fc3)) (q (ReplayFast.packedGroup 6 0x2a52669cc9d28ee2fb2384c28119a60a12283c75b246215b431a87090a0e1d3210ed1d1043a0dca66bc04b2809334e03888c2999f0ef48ff4cbb9826032459840f78b9a17243a6400d801a03da643c89124924c5a171c39105c6484a628c7090bc9308e03581de8a7b0ff429e84e897bf1eb465e4bcb8af219cc3b74bc185520abc5d54a958e7e179213bc6771529086610c827696b31a7c36947fb80961fea5a2c39323f91b5633886d515b52c861c880b702e92b6e338948e95971c4c9864a95815208ca3fcc3af29150a6e3d3829a8ac310dc2b0441f8c4a107a3f8c4330ff11bc637887f0950f18649bb4a7f80ae2f7a526c42d179528762fd93f893ef10c49914997884e4b6a4c9c3af28cd1566309855892cf17ac8c6405b8bf2016a4a3c05929a523fe26094b8815702ac47f493987260bb2491c43727b9247602b93fe922b0104a07490580ba4eba3c7c3ab0f1d0436036810c91a3019480848bb8af251ba458c38f292d22be21992f4911301049d84871870a51ea42bc5052445204e0fa93928fef018c45747f5871a47f23f1c04f0fed1f861c794908fab1644a5b47d180f24ca23c7c59728691e1e31a850708411c5e1cb944a8e1f1eec91b46ed8aae05d22a6cd371a6a15b217ed1b70f161e1c2a682fd10791a963df91f685370e94351829b1171121e1408285012e512223dc47b090e15b230dc6630d4917f601a85ef258d15ae02b93de8ac317b49e592f48ab317a49bd443f8b0e1194944441fa6b24b7c22a44118822107c10681fb1fd1107e7f981f31fd5104677e8eff03ea3c0a1c1cefd03d23bea110cfe51fd207b477f416982d205ac3f041e78c0a4b42071c773018316dc3e240ab885e10d473e405b85be06da01dc607123900e605a811f0de60e0c67d8101023e00e4308805b19e600ec00880511d364a4c1c18cfb023e00e42e985c9016a17b42f78cef19be08fc23f86968077016c67980390ba617241c18cfb023e1f8c07180ab084623fc215842708fe33dc56d8cd70d2e1a4c200891500761d842668d0710260b7c460871c815700e405a805b19e602ac30880c110b61042071c5ed0bde2b6a060c0390ba617241c18cfb023e47bc407861b00761a5a055c06500be24e4671405b8072107c02d40958e664c3202dc0390c62340c31a863919c6174c2e48611070633ec080811f00b61bb467b849919a6098402e81d3103647044078891007648f434b847f19dd016e01c863106c618d4685863906d2336c192805b0932334a02dcce305fe340c1b68363018a098414480c080730e0c67d80b5023e15841b181e71a060884211803919de34c41f18431093233dc669881719b602ac66f819f0086156421f805b08421404685879b0fe221d4687405b80b60e0c67d86130202047c0b3816b002201e46718cd704c2038c0e9881b101e1f5401d8095128e333a21fc221070600e46988cfb19de10c467b881719b6126466981e71a0604041b6836306d233ac21f807919c60a2418d826116b110fe675803919de02ac66f8221070634c467d843119ee205c211810106c60da42108501063e10fc4068a7f19ad10fe1c18cfb044200e4677843119ee34c440b8cdb0932334c02d91c111a210fa2acc039015604046838cdf19de0d6c2ac83690ace335c27582f107f7135413cc2df16d902ae110838319f600e4698849919a633bc2188cf7102e336c02d85ed07c602d4080811f02ce15642b3823f04f2341c0dc87df19ae13ac0178ccf09aa038c04a8b4b14f2259c3e880ab109a0fea0e2c11f016a08fc304835b06d20bb40e24279823e02d411f860904420e0c01c8d3119f633bc2188cf7102e336c21181e71a06184c080836306d2335c13c842109de1404a618ceb063e222421fc4ed19c509e608f80b5047e335c3048221070600e46988cfb19de10c467b881719b6126466981e71a06184c080801100f223ac0e58ce319d60b54130812d106d00e61108423070633ec08f80390bde042c66f40398442108c08f8489199e09e46838cd70072181c1c18cfb03ce340c309810102ce042c23f8cdf122a10042028cf7002210ac679842109de10fc3248893101e222c56180ab195110fe26681e71a060e0c67d811f06da0d6c0b383690d8a343c3b986990076204c905942905d2493c3e785a911aa149a13cc2210846047c2448ccf0c0e0fbc0f38d03070633ec1ad855906d2159c388827915b6013c66b82f105be11fc20084e7087e1b1468785b7097910fe0b38a9484f3088408f838319f6215c74d422183ce340c05a811f044208fc01d8cdf101e0e0c67d81011126420a110c1e70ad6340c21f82790e1e0884677844d289908861c18cfb1a0e17ac8f781010442337c0e3802f0bf91c3e08f8d03070633ec21f91ef0c361a6408087731a1e1b145d9456b83ce340c1c18cfb0c26040467b8717070633ec67b811f03ce340c21f91ef0c361a6440788bf04f21a5c3b0856b1122492438787731a1e1b143098cef0fea2b6c66b923f19d61e3c679843b19251e3e924838319f6184c9ac8cdb24524edc671470f870633ec68385eb19ee047c30d861302021e3c677870f0fea00bc0db82df19ad1fd66b9885719e64d6498b8cdb00de334a3c7ccf70e2f481466b470f99de337c56d92a108120b54266871c8c3711fc30d456b99ee0e0c67d86130202) (q (ReplayFast.packedGroup 6 0x1fd46018b5f17362ffc60dcde706412e6e3cf86a3039e09ac57b8ddd16312d7e3cf8b6f16be2e845cd83210af2312a601c79f1836300c6238ddd864215ec625c671013a37e2607c79f243e2a3c92586a317d3073c598826b8192526c8df826684d350e4049828b07160f6c1d9879f070209ac8d7857711de0cac1348c0f0ce24544122816e91df1e7c5af946d173515de3cf8c0328da311a135d21f151e492c1958269839e1e7c135946121c5099665e8a2f04ca0d048a78cc11bba2fd413487f50d3a2eb46198673036232bc38a90cb290a468a134d21f244648ca132ccc101260a2c65e879f04ca2b7c0bf83b10b362a241c687f507b62fb41da8bc30d4603244c988ed11de237441588bb04d22f341a593e523722fa2132ca2f197a48948548265076a52841ed8af7071a489a132c3850f3e024c14582650fea490c60d8c0318964f942bb8c4684cb0e143cf8a8f04ca492e54d817f160942a69128cbd0ce61e7c049828b05aa0aec1da83db071a487c0d890a928e60cac54d524384ca304a912ca2f07665084a50838d244a48ce57b922782fe2a4a912ca2f28420e3465e879f01260a2c90f9223836251cc55e5221a54a08c290fca7b02fe2b5a547caeb02fe2a3a51fcaeb030a28fa132c6a30eae19cc1098265116a1b4a90dc11500ce0572909c1cf181148465d581b117e54806a5383daa1534544a4290a8a3ff02cc0b8488f8342223c0e851f786f646e28fac04d2469479631a9252a3bf084c1be835288d311a434b4ec184262fd2739c5a31d81329e6758ca717ee19d465f4ceb9ce619c46754e739ce62fca7f0cfe118b138fe304869286a3009400f80cc85870eec2d391a70d661e6a131c351058638fc13151d9874e50ca8d3c5a70bca1d0c35a879a8e1b1c3426482d29dbb1a2c76e87789fd331d47f48c56a2d7008c00a80ba85c31c542bc80ed05c1454e3e29438a29f48cc66050f987022b6a842cdef0cf9420e02280baa023172435d4feb8c324d827f4c329186519fe1dd867e9fcb18ac2f24e179c2e300c1d58c169fc330fc3d68c549fbb30243d68c109e2f092c3048f169eeb09347a0c04b1e33180c0e44f17808e0722135c79f0d46454a133c26b069e099a77fc57d01de51c277ec04f244d3bee15b83b507b13b9e2ff87269dc7084441e432f865e306c1988c3e865f0cac1978c1e9dbb09441268ed980964eea6dfcd951b7e2d7a76ac025002e02ea725c04b05d11c7662b8cc30e7232da38cc6b91c951a961da82b70d4916fe38e85bf0e313b162f781b69d83129c20b84bc9d6f0de41194eb38036004405e4ea3804e006405c477f872a1c842c4877e9d3f01149d04e9b884e24a2749c3931d19398e731804705d13a3671d832097d32fa46514df19be20a22744cd110d96340273ecd090ec63402739c677194539be30185ff05dd1d3624286988bb7176c2e9874c838307041774e6b8c6e1d32733c1ab03520a02180d4650601398e1748e37038d397e30486949ca7174c34a4e4b8a0e129a723c04b05dd37766ee8b4f054e2eaa6eec2a1055a2fca142cddd05092f7e5ef8c749c871c0c32f87248aef02a433a85771bf138fe0e6831a9c7738dc92182e89c5f51dc9528e2e9c6f0ba430682ec8ee30e1411992a50ee138ce04e91e89c5f02a433b82309c5724e41af94a084ef084c13b4e278c124762132c3af10520992711c06f023537f61db8dfc845b084c1164e1f876e1eeca5048718f7e0f6a13bc38510e24a9413b4e1b8c6a1d2270bc3a7075e316a69cc3b71a71384e31b87489c1f08148684e0b875a0ebc59a4e079e523c5c1028f2c9c0315942ab84e49bfb1eec69c4df9853a0ebc35194409beb4a3c008927e97832f045c082ad18e537c627684a69ba7374c84b94591e75374e6e981fb040e42126f7c8a11129379e11e82e89bbb1adc461827e8d13044c3444dd99e8243640f6909c9ba73c640f78f268c6718cc35d4dcf8b4e1e643cb86b30e85372e3df80929b8b03246094dbf852e0ab46084dbb841208340f990de9b731ae446c86370e1136c625285128daf1b5c1254dad872236a6058816e9b4b236c8db878e9b433664676820b19f936666748e3d041e39326cac29d052e2eaa6c8c04501151bb606481071fc10b8e1c882e3047a1bb26c6c1cf18a92c862c58b209b1339ec76982051c19361673d8ed3041e34426bdc63700e2078a6b9c6290e9135be0339401011935ae265856c9acb34440fb8e389ac70edc1ed4d5f80ea4d2a6adc37300de026a3cad46129521e526abc06b1185354e60781cf188d35462cb89929a93162c0ba47378e6a1cdc6a2c88727392f7e5ef8cc09a6b49b438d46819a6a316233fc7450f3516f634085bd0cfd34f647883e09a731ab46944d35975e073c60a441980ce01bc0ab40f9822a106428940f587e211d2001c0f9000603d217ec1ad19b5099617e82649a5b019c046422f8ce6084c1174cd399a63042694c5a70f3134960af93fd02b1348629884c125590c161318351060934767f7949f2199345e1978c569a274a3c00892349a1f1bfc42a4d0b80ea078a683c72505d9334e0648b2e97d32b6c5f48bcb19a508761b3835906da0872681c5790edd215642a888899e704fc10792c6933726644cd85e499d719cc5f44cdf88d219aa66dc2c9005931b65a28c6c952b1f7c17847438e86) (ReplayFast.packedGroup 6 0x2d5633a8b548ef30e3c3bc50a98f821dea851c57f0a5a46ea2bec57d0b5647ac8e24667a97e1a4c3af86669fdf0e3c3e083dc9fd30b1c19e82ec9fc30ca41e3484b8eae084c42589929fbb22ec38a92989e3b3c7421a842f220938ae1a08e2a81c71bbc07145fd840e17f2526c03514990dee1d4837a80b700fc02d436d86da02d4336835b04a1399e2c19492890f399c2434fb781f64f8a7aac07729392bfe2818f2a93d32bfc3c78b1493a327a44e8851b139927a628f852313d13d160d4937e9e5b137c17647038b46143a2adc55b0e053cae03b84209e4f006c00880b8965b18e42f24b29965a146c5944f1f8632143210fc21f0cd53c7688484292225321e64385589c971564723d2d7128d38de6a98dbb9e9636ec7af4e239e763cd42138f369c2f17242104de78046005405e4d99834e379a625cc4b1b31381e1c492769b431bec1eb4d498726352266dc0bb037650fc7254c4b9b4208241068e6c92bb366466d495b92ba0a644ad4ae998962ba26a9cd5322be10a48b74de7835609326e7c04d017536fe6a98f4b1b77109c7aa4d53885e10d48aa4cdb9c8a33a47268cdb1c811a6e304869a9a3b391c91a4d17a46a05ba683c66d0169336e02c8996981f13246074cd38bfe180c1754c6b8e7231c2552caa5014e31aa65dc5a9145d32860ca818b14b931ce0c58c55832a29a2628c2f916f928a60cd818b1451312e6dd8c4b03ea082c7944c4b9b763cb40f88f44987f485c1774c23880a005c2f2477184261dc260ac5d10bbe1a6a608c6092735303e16494149813181c2004c0396ae023a5f4c06d17bf011c0464bd995c602a40528a628e871d0c3cd4bc1808e34b25d5cbab17b22f040f782071c0d2f665d5820f03f2381a5e0cf1b03f6421a5d5cbab178207ac1018e069783437c0f68f449757428c84681f71e3d2d1e5a38bab03de081c7954bab9e3a07ec8454b47a16e3d7c0f690ec95d32ba486690d1041e3c9a574cae91e7607e47994ae983f607dc87e4acd884217542654a9589824a24247850e8b97172c54a4aa1a3a2336c1b94a95952a0a5c1488b46952b2efc1508b5a94cb17542e4872492972cac28d8b26906b20d414c82a9159920d6574829715a11e560ce818b15a115ce2ba85730ae23282381c563094d1b7617687030d0338dc68345cb854a0a641548b4286f71664083817a865f17842e7872a84cf3edc0b6903882fb2b7c0be8a3a84cb0cbc45c839304ce29840b9855106424f948d58b45165e252c6118bc102ce09948fd82bf0b961b745ef837b06be1e5486c86811aa619c489981e715291e569b494610f250dee3cc87950d3e436460186811aa6073c8dc837b18111b7613288b902ce0cbc1c9826714c2252c2e591fb057e46ac5978c23178228fc41a8bdf1a2e43649098c3e8b971d6c1dd82c7067a474471b8dce865f099c132832f07763fa41de82bf06aa2f0445c85a7068632ec88180c517be34743ea94790c0a2eb45f490fd24a2195c3148792865f2a841338b2f0b960cbc45c86dd072e308c132875b02ce47448fd85a70f2a1e643cb86b30d6a34f45324aa184ce2a8413245cb91721b741cb8267235e252c132875b02ce47445e085a71b9e1e643cb85c90b961a7c69e8c508dbb099c45c86dd07362cbc5d58bd903622f7c13382c1178222e484e9487038615dc6534bd997b2062456f4bab983e062457b46dd91720c0c132875b02ce47442d387990f2e1acc35a8d3d0db92cbe5c0818915ad1b7613382c117822f7c36e909c94cb0d0c41ac26717824334607910284cf09941db8267294228ba36ecbad14ca30ca181c72f02dd099e13283b711720e341ee8265076e47ec6f387950eb622e41c6816723a2169c3cb92370d661ad469e87310d3e0aec6258327235e1b741a287f518e6099c6198bad1826315c6608ca5195e073c338871521ed099e6df8c1119a62eac5978c1518aa30c41d68267058a20d418146dd8dba05ba6f3cc4b067e28ba69ec1671a7932ee65d8fee9bbb47f43954d3d8b2234f2639cc731491365630687269b1b163c63a4a498e061c9c2e48a4898e71a7494f88ff8b1623fa62cd20f062931465ef8cbd18ea33048fb8ca49897099445c8b0d871a358a1a8c351161a1792611cc7303122cba4e2cb9b1c45252e4a58189138930566088d8d1755303e7f086811fba1eb40e78b80980730fc62c91f7188d2fa60f781fb212a3ccc02393bb039218243bc4b9b804600740664b5f91e231442b64b198656315a586c443004e0332550d1fb057d1b7e475860d0dbd2a3e2d38497246d29960d88bf4949f1c2c1694265998609948d588b8947f077c611807502a923be0d88bac91732af40bf8b309093058c0b28a6484cb163c1328c748b1f062459845778b1e47fa135c26b03260624532426b954205fc586426990921e3a132ccc104d20994a1c8cbd1172385c54791af147e0d046df826b0702300c5ff8b9b16dd09ae2bb88ef18261e7c35181cf237209ac58c4a3f8f3e28fc52786a3053a15ec3388df923721b4c068834b23792a3e3cf8a8f24961a8c6ca8be9243d22e63cf833f067628fc9408dbf0d460ebc8d78a4f0ce246e445c83810b362bda527cb19030a293a134c26528720e2c65e809307b60a2c1d982691666305434086a3229e09aa134c38b07b60ecc1af8093051650e41348c0f235e)))) (q (q (ReplayFast.packedGroup 6 0xdc41ae855f06ca155c3ad836b034e179c32185e9165a479496486411d0648449588e8b266a038c379831d1cc23a641ec8e4105f20f0c5b9464186ca0dac77e81e5268e0b9c26f831d1cd2314475e45c590424e6c2118cfd19e21f8c90b85c50c8617a43208d010d1a2eca2e2c7d90b8a208467892430c6234140d3860f165a339421181e5099a184477e82d50fc64e6c67e836f06ba0c5c91c889b04a2228c44f92af1182224c32481f90e3633b41738d088fb3069c4108cf10c1e2cb467281a1248618c4682855f07d2155c3af856906e2479468686111dfa0b5421181e5009e4e6c67e83171136340445188a10cc620ec3ec86ff1a1223ac67684df19b207e417c8337028633e244dd2430c62341490b846f0fc6088c307939b19fa0dbc1ae83172472094468092af264120860d3875d0ebe0fa49d785e50c6218442af85570ad20dc48f28b2d273a10d42f683e308462fa46728d0d1a0a126466a826100ba208467486c703ea226c409482183424abc3798d010cc61a9c45588b3261a208437f81d31a1207e499a8ceca7631bec68853afa73a10c421a842304b9346e41081d684bb125c24c860917d233e46808cd51a0a1afc12e80d119a109762e4849917d2335457f8cdd092e341468d84ad096605dc9d280bf04d608f423c8ce904ba2bba9d2c35d2743155c0b94d1b9a3633729ced39b08464e645f48cfca737069c3018fe4a73312649cbc0d51ae14e4e736836506d637444ce8e2506360bdc0fb8b7c933b13b44ce87d0a71f015409a9130a52b38f46e08055026a16ec94a9130a71b12646ba53159cae205c2dd8e49262a224a9c5c6bf092e39529c4c4971dc947ae7658e871d9e368c37f91ea965b1d7c3ae83e916594e0e6848e5f89c60ce2124c75f0eb2397c349824908de33449bfc03d12493cb679681e4a6fb0f5c3a75337a66e020a223c75f0eb2111c728537b8eba1d6c31b8746a6b71d743ad935aa6ef4f4c4574e1b8eba1d6c70d5369884e22229adc6350a021d1a9a9c5ed086a4bea9a6ce7f2697125c7475341809e0dbc1ae9340a68f17a42f58edb062e3aa299ac75d0eb24cd295cc7e924924ae446b5345a48618ec18b8ed6a66b0b9c6ca5063a0c63a8424c80d71ae1418e831938d266a3b1a9a0d4191876094299dccfd01c239328cec60f2676467469d533b86de0d7404e831704a14cd624e8d70a663036c69d427b9d62015c6d1827b26b54ca63ae875b0e8e1d2427782f526314c8ea588c64a6334e3c46b4fe58ebe1d741f48fe4a46b012c11e9234a62310bc02c9290a5fb051489852b18ebe15a41b8855f0aae3a5473f83e923c94ab60a5813f1b3d346601880331a311bce37992ac91bf490c1f786bd255a4bf470e8ea500ae17a435f8ea70c5e3aac92e8423086e079495884df1b3a237c75452fda486183c1f3875f0ad20dc42af8557034e479431892fd1dd21afc00752fda48618c41f792fd1dae38b42f4805724ba108c21b81e52562137c6d588df1dc94bf630783ef0d7e4b24981919d0876207c69f81e50fda00c497e8eb509be369c46f8edaa5fb10dc53f52df885e015c94852db8dce1aea2fac0310bd217d2969c47107ed4b4626f8724a593386470e83171c514ace02b925ca55b1d7c3ac92aca5633a747418eb90c62490a957c75f0eb21af435f8d01255b08fc72f52a9892e3412898c4352261075602b83e90ebe1d743ad81a7248617942f3860d25524ab40ea87510a024aba0eac1d51bbd4abe3ae855f0eb615943a48510a55b4aa43ae875b1ba23b3c7438ecb026a1d4401b80830a021fac75891ef115d4aa63ae875b25523b3c74387510866140475852a98eba1d6c21b84351d2a3a0c2808750a54310bc21a8e7e931b17a44c6529b9d6210bc67c529385f24a4a94cce9908523442949c7590eb6310462f87a318c149f66868eab08523a5293bcce51c3a10a470c527386ba0d943ac875b07ae1f1a937d26f19f23a742148e82a4df49bc678842d1cfd49be212843319e935ce3ae875b1ae549b6734842b1cc9498e0c4926182fe2a8a135d28304d50a3e5fd8c19051e31da92dd25b084e10ac741525b9d3a10c473f525392223b6a927ce6500ca3852921c75f0eba069c1f3860f0bc9223e12d8663111d48b63af836f06ca1d6c9168e151cc218649aa93911cea1af431892090d7548b61f4875f0eba069c92185e50c2218c49da922d1d1d492e76b93551d15490e304860d248618647148e310d9a4e22921c8d326c63b6a919c6170c323872913c9111d4948964888e8ea447244475a521fa43e35a46ae88a71af1487e92491c1102638b498b8e1ca4273a84743842919f948462f685eb1d21483e0f284b5081142a61c790a897bf01ac5ef51ff8bda109c95151f7899e17dc38d51eb85ba21528e2c7d122e7123c944516387160ae41ee474387721d0a597c0370be60fe23cac795165d3d9622d84569ebb012c11e81c70b92342a76cc2e71db1107e0f5841e9ea73d4c7b28f5c8187030c979515d85b20b6c82e4f65a2ba10cc8b94f539ea63d9421491629ea710942168f52905b019412d92d5105a0ac28dfc1eb21b1457e17a91c125e5455611e87e299af08f466b48d78c4a49ba44ec471007a227446b5151a4da06da618d2111861453e238822b179143de0ca8a66a1c73c9c22b50d19a5a129a865c4cf26f9) (ReplayFast.packedGroup 6 0xd941b58423001a00c418b86030b8a485c93793a924fa10f48d085cb0c7e4a6431692770c82341438d8d010dc6342495f93350df20c7467683d925251c6e3af87590dd61a4a371c7810dc5190601884230b8a485c21e8317001a49bc2e592990c0646849d4927d0ebe1d642148e8f0f02190474888010d261c6a400c6eb0e371b8c74546418062108c2e29217087a0c5c006926f0b964a6430191a1275249f41ae8365257e4cd437c83d90c811b8e3ac875b260d18fe211936d062d10f601884230b8a485c00683170c0649bc9d4927d0ebe1d743ac875b034e46842e58ea71d5a1e0431f862d0bca4b0c21e8a151d521d8c752463f8062108c2e29217001a0c5c301926f275249f467a91a11d4e172c756878124ee5324753836f06ca1d6c1408e4503e64c922e2c317084618fc32e93ef0b89172e2db85ca8c871bd43e3463f862e00c4006926f0c7e12e495f463f862e172c1b2835d0c7e0f742ab826b235e471c18146418eb610a47478e411cc21e041e18209171118fe2b485570de6335c24645cb8eb21d6c37a87c48b8b15a42ab85c50fc61bac24645c586de0d7434686f904a10c5e18b8031001a484c67e8ea1085a4a6ca0c93308a030d743ad85311fd205443a58dd10a023b3a18bc031001a108c1ae836b04fe1f8c77e921703ca120459083170b8a10bc21b8e9d09be14ec176834104d5171613f835d0eb60dac67a8cd119b210ac67c84df0a623fa4176874b02a2343466e850189ee05b455c4317801a00c413f87e30846485c77e81e516421204085875901860c5c67a8cd1085633e426f85b719b234440b68e7d158d0c5e3ac842f086e3a946998e9d09be16dc7548d9d1d5a05b409c8763144d09fe9508cf5084e33c2084c7590eb61f12061d3a5250100c60068423008e00c40618f191dfa4eec13f8ea11d52496c048806b246601a46e48e1d00ce35a41b2836b024e054c73281091b3909fe0618efd008e3c64018806700d201ac21185c5012209fc74383171b8d09fe1b2836f04fe109c2128e4d1ae23894758825902a614022e2c00d01863bf40238f192776070c018806700d201ac11e85c5084e35c40688d3a8b8b108c048812706ca0dac7438e191ace371c748923324b64b9c7308d9b02130b7408440c38846030c048431786ca0dbc13f8e191ace390412c81f526d5075e9a087e2818700c4033855f004200343af85690eba069c06181d71d42180c2e585e483af00c4034800d1b9201ac70e80671ad2049c16a836506d648cc0848e6502a6075a084c32703f20bdc18d8acf019220da061c031024e0b54034806b021210ac21385c5064e18fc061835d06d6373418b8dc68c7f0d741b58e21062e3862061c2f703f2030a2e2c35d06d6075c0a98e61062f495417641d7801a108c2ab856524b649b40f283df09cd0426018836500ce157c034806b00a20034211836f0aae1d643ad83170b8a35c47128dd10c7e095c14486e7021239b49738341238e1f1c2dc826a8213189417b81d7103a1ffc0bb81091b4518fe6e88e251ae20d942af875f0eb60dac2b2863f0dce1aec15f862f06820c9476785171cda13dc17c8b028c7f157c2b484a68b8b00c4033800d084615a42af86030dc50c5e01880670abe01a4035800d0ad20c5c2e285cb8c4e129a2e2c36506de09fc6b88e4d1c4a374412c8501068205dc41a45019ba238941b2836b1a8239b218bc36506de00c4033806b04fe00843af875d034e179430181bd1c9a46cc2e54031808e108c046400d884600345f485c4801b20849cd83e908461d7c2b483710abe155c0d385011d0e183c77e81e5165a47947128ecf006204ac761800d0be23b2c26f83171d6100c69cd919d0fc50036280939b10423a1c2af83e9034e155c3af856906e2183c8f28ecf165a389421181e5242e3bf40068eb1062e00c4765431785aa0b9c6d18e6d04e3050495340318aca1c44400400d8a024e6c4108e870c1e108c91c8d3b0062490c3188ec7062e3b0c33181a7165a38940d0855f07d2155c3af856906e2479476781e5099a184477e82d509be368c76586ff0e3622f4462888704e201fc00645019042108c21b8641088e1914106863f041e07ec0bc8e831c82398470c86f326b64cd417284ed0fa23a2c74a8e9104ae09d417a84ef0dfe22b4747417987d2102c3af856906e2157c2ab81a7009e1f8c3078efd2486485c0f28223165a479416a863108de13349648e151c6a38b447593211c62228c37f8178888f4e6c1f4840b0ebe15a41b8835d0abe155c3ac836b034e14043f1860f1dfa490c90b81e504462cb48f282d50c2218c423784cd0c86111c75c8ee9268a137c1768ee50dfe1c6c45f88930c921af43658eeb09564f6a223d2430c6218442af83e9034e155c3af856906e2183c8f28b2d08161d644598649131a1af436386c5088e04ac46f8eb51dc239c42db93da9167485c23787e30446224c448889f238224744598b738cc61afc33e48b3862e4e32321d2c91c5a198c35f90851319140674186431d222dcc70c84ed0fa20bd424b84ef0a023a3c74a861311661bfc9ea4b738c32125c74788b31122470448e84991acd22ce324898d0d8e226e74587d98de63902321c3e908161d7c2b483710abe0d942ab836b034e183499a8b2d23ca4ac418e8e6118a23862320c82107d2102c211875f0ad2)) (q (ReplayFast.packedGroup 6 0x3b842f6800d0ebe1d6c1fa85c90d76127412b82751b0638e402f892924ba07ec73d91a51a210fd62f6800d07ea1fec6a78471124a21348f7924911261fdc9518de10e261d9c6af8e388ecf07e40fd8e7b256a3442389c75f0eba006402392691a2207ec71c43f5805e00f40e3823d1a9d03c63ef86f31a9e3974069849d1b05001e1fa800701e21b1c35f86c51cba1bcc77040f180620fd400380f1001a1d6c3899335198e324c5d9878108b63612389c621001a1d6c9088cc70c8e1e0444991ef0df33bc474c93691b6d03c63ad88751d7d001e1fa80070b92188400680c11d0617b407886f91d6a1afc323889323de367c44493351d751be63af87590eb61a4c25587c481e30fd40608e830bda001c2e48621001a1d7c2b4855f0aae1d642b28e690df21f7c37986930a9a3924237803d041603c49da46f981820fd474185ed0c420f940068eb50d7e198c2ac88910df23aec37f8a01110d1be6060800d07ea3ad42ac889124924c5c6b6889323de3a0c2f680070b921d741ae85570eb20dac6cf8e0100821cb41fb846f08e234dc71d8097047a05cc66d45f19ce2083c68043f580623ac4060800d0eb63b4c3c083f51d861f7c3798d3b1c9a1b2464b845b01ba33f21fac7810d821be2003c031001a1d7c3ae875b034e17c400385e50032071c38993350ece0304769878107ea276c4c38ec308b61bcc6254767917a4cd4018840b001a1d9c45688c50de608f47458e711b4e34642f68cf28ecf116c4eb4713834e1d743af85e50032072401887130ecd231668086f311591c4e00688bd05aa281438986c70de6364c7208d0f1cad22f635f8a04915b312c4b986c712b91d9e00c81c905aa00347438ecb0dfe21546d140078be200c430480070e261afc36080c11da51c4e0188ec30d8a030477045e7841e00dc0a292c6800f00c430686090bce188400680071d863a2c76d8647112647bc9b48da6800f198c01885f10c1a179c31083e5001a001c06087590eb6324c5008cc5198e14bc3c08cb11da63bc43898d4481831d643ad80c0800f18342f385f1006200343ac875b000e1be43c080c11da51d963b2876716d216aa37cc75b198d001e331862107ca1d6c3238891249222a43fb9317000e221c37f8ddb1afa01bc37c8733192e186c5db845b04ae34240f1883583f638c237ccc8b07fe116c68440078c42191c4489249000e4d722f8c6210e6200c420583e5001a157c2b28eb11d0614342f685f10c12183475a8ebb0d7e198c37f86471126280498645f18bda00343af85690eba157c2ab87590eb615940d385e50be23ad43ef86f30d261534724846f007a1b1c371d3cb07ed17c635f866311ee282c4f887331a890fd63c086c1141500c621e84590062180c00685570aca17c4371831709c620041fa8e831d76367c26a8889109a49243fb8dcd0df22e921fac6e300620034278930f10b6217c8f7920b07ea22bc99f8d9a87eb00c4371843d08b21cc43018317261e216c8f7800d1d220fd438dc4d11b5d0fd601b8b2f07ea22cc237871a900315942ab84e30abe102c398850d1c8239242e58e568df307cc1048e2125e239a2371c5f1087a11640188603001a155c2b281a7062e138c37c86e31002396c00787df01ba352a400c75f0eba18a42f286570dd63ad498e8eda8df3102c3ae855f0eb615947208e950c524a1c4008e188dc710f422c85650aae180c18b84e30be200c4205800d0ebe0dbc3ae835d0abe0d943ad81a70dc618a43a48747250e179432b94c10dc21bd4189828107b21be498e8e311cae20060f993288df3392471081f312b51b8e336843d08b215942ab8603062e138c01881a71cb63af477684cf0df2189c37186c310011be63af875d13da1792371c6530c5a2e8c0f98e348be310f422c80310c06155c2b286f30df2494432b89450c52200418b84e3116620d42f886e31d2a3bb475e84cf196117c62f985f11d211b8e331855f08161594314850d0c220f943ac875b117a388475d81a10dc61bfc75f930d115a1f1a45ec4f1197122ce2b2855709c6157c205850d1db63a2c75a85cb001d20d621e84590aca155c301831709c600c437986f924a2195c31488010c2225141f28663106a3a447418e191d2a17c40d0930f0dfe517a41ac6c10cc6180c37c86570c5218444a283e50eb21d6c2f988351d763af475f8e210dfe1f1c0d0930d115b0f5440d88a31cd120d636086030df2195c3148611106e20d2451c1f7260520de457884d2492251a41ac55f08161594286807b0eb21d6c7768ef11b5e13c43e384d102822944410c3d502bd0c5e3ae8759062d20060068e8f1d723b5c77485f3261e216c8f789151b551986238854c8c833a6475f92f51de118fe3c0800e887b0034a2640318c0600c438d86eb0cc100c621e80311a0110f6301840b0ad2157c22e91a11782129a018c6030816157c2ab856519e200c421e8d090cba195c22c862909c633e42868d0d0b97133c2788caa8b8b1e04682443d8c061d743ac92bf062f3804392403199e217cc301800d0ebe1d742ab87590eb6069c37c86e10dea33a4682889d19a23d040188d0d0c52179418b933d0cb652ec39243178dea34443ac8e7d141d00c66888cf10aae1d643ad85650f0200c417384eb19b2342473e84d5196900c66888ce906ba0d943ad8ced07b20f0c63d400d86ba) (q (ReplayFast.packedGroup 6 0x1d643ad8ed307b20f0c0d2c1a5171103c601881f1000e02541e285c51c9a39b4006835d06ca03c43728ed307b213661e18b7e81e307c40188007012a0f143b283f519fa17140068ec71c9a179c3778ec30be617d43c186630b6e1e743b28e6d199a18841f287530eb21d6c258895f09b20ffc078885b16ea1cd498644d98c420f9439985c710c2251a078cb95171e15d42d5888110d6257c33185f30c420f941ff8b8d10b6045c8f7930d01e228cc97d8701027e13623b2ce6d0e62102c2af836506d615946e88517063e186e27b82fb16ed17d63ad8b9708b6038467e45e79c9a39b41ae83650eb63b4c1ec83c30f022e222e2c75b0df61b9c76992f71d8d0f1635e80310b821bec37383c51d8d17060068d4d18950f160188ed31cda18843c085c107ea33f462581f7078a38922e0ce6d0e62102c2af83650eb60dac2b28dd10a2e0c7c27b82fb18a50f1601886f31d8617cc01b800d128e216c42e91ef26920fdc30d847104ae3d7469d41f1812a001c35e8621006200342f681f10b8a0f143238893112247bc92488a90fee370c1fa8ced189600dc0fd86f30dce249470a8e711cea11c430d8d2b04ae3d721e2c6bd0c4200c4006856906ba0d942ab875b0b82083c10586471122492445487f70f0a312c66e8ce50ece1bcc37d86e71a22341430d82571eba12340ba8cd107b60f1455245c58bce083c3c28c4b0df61b9c2e28d108bcf17b435e8621001a179c73d87810c8e39d444886e72492312c3fb83f51b85179e2f6800d0df61b9471e8c4b1cea229c22d8bdf1c2907c635e8621001a4e4444892490fee07c46e183f5128e33b20f8c00d0eb607c42588b9683e3003431086bd2722224492487f70bda17043c2889323de07c43c085f50bce34422fac6210d7a00349c8889323de224492487f70bda17040f887830f021e141f286ef0df616dc2fa87648f0b00346a64765801a4e4444985ed0eba0d743a987590eb60dac6658d0119d222740788cd11a12012c30681c919b21a0426693948beb188435e8e47272107c62f681f10bea1b946eb83f50bce34122faceeb1bc238e437383f504fa397468880d71b0507c6006835d06ca1d643ce81f1172a1e8c1ed8b7e83e31e741ae83650eb21d6c25d845b0246069477d83d90de61b9c76b8dd71c5a34147ae85f51a8506965c087a1170d02560038031001a0d741b287591d0e3a0c73080951d3206940f887811d1e1b9c1ec8e4107862dfc5c384bb0f422e020f8ce871cc206943ad8bba834b083c0fc8cf11c32068e22d8bde812b00c47438e83000e18841f2800d0eb61bbc37d86e51d16390474785e90cc6234c1058893112249243fb8dc707ea33c41ff8975012a2eea078c6630dfe4c340d181a5130625a44be87850ec9001e003843c80bf0c740fb9246800f017c06080f100be001c018840b1d623a0c75c846103e222b471080650eb21d6c25789970f9607d41ea8e48915b1d7c3ac90b51c921b342548e3f1d6907c62f6800d1cd207c48ff889124921704710827d11791706032925c83e3082c0fc8e4904ea3882078c05f000e00c4205800d01e207c475c8461008e1704939889b9d0617b4310800d07be3aec3238875912647bc9b48d9e8b83157c20587310aca14341b2836b04ea388403292bd1cd24ad46e6832505fe13dc62741f18182017a078c0c11d61017e00380310eb203c402f8e871d623b1c2e08ec303e2393413a8e2510ea116c67e889b115a4cd49a88eca915b3894398836506d639b418e81f705f22dea44dc45b19fa00dc2f9800d113619c43b183f71d96213499a91c1114639b244dc45b19fa1d643ad8cc90f4a099429f8a5900fa2ee243acec3001a1d643198c99001a15a42ab875b0f3e19cc3388be519021b8e11e848c8c6700341ae83650eb21d6c64b8c950f461d8c6318ecb266a0f6a0f8c0311d0e1704761800d0ebe1d743ac86cf03e2389413e8d710c66274c64a92690ec61834765463388b6035c67e41f18d9e0a2c018800d03e22e4422d933a83e31b3c006875903e607c467e8e6d08b64cd464a87631d951706006875f0eb21f7c30486f30d2634ec237803d0b8218cc1fb45c19c9a00341ae83650bee3b2c99a8e6d07b20f0c2e08dd107ea312c5c246338de639343ef8d3b001a213492487f701ba37441fa8cfc80bf03c40038621001a1d7c3ac805f1d723a3c2f686331dae1f7c30486f30d26350c72a846f007a1b4437146338bda188400686cb0c8e224492487f71bae0fd44a38d0480bf1884006849d117a216c43091ef1132226c02f86d10c8e17a4456405f893a22f442d91ef1136017c43088990c42003438986332816191c92e81fb0d961d9c43a8e50913700343af87590fbe18243798693113611bc3688d2726fe390202fc05900c6017a45ec00d0fee4d7402c805f80be35b466a83f51aa922b66ba8e8b00be17b49e7489b801a1d7c3ac875b0c121a4c25584a9192e32543d08c8e8c6700343af87590e2618cc7208d6100be4d7442d886123de226432386cb1ca21f7c30486931a4e11bc9bf4633801a1bcc13a8d5d1c52017c36593ce84eb1d7c3ad82750c6521d63798eb5234a39c23b3cd010de633a2389c5ed0bd2226a1fac047283503c60038621006200347698ebf1dd63a642f680f11dc20fd472e86cd0c8e2244924849d26ba017c6c143f581e2) (ReplayFast.packedGroup 6 0x1bcc85a88b301c604b677485cb1d1d038e9088047001a0d741b585590d7e4c5c3318893113e0bb40e481c30b92088c11e82550cfa34542388d668083185c003800d26e618dc18c804126b2370c1058dc1216a09546eb93171aa9010600393730c2e003443088990c8e010409681a5099e038a0d2ce611d16082c3ec412d8c2e1afc36680e3099e3a3c85a8e4080830c649b98dc3041601046e086bf216a375a071c13325dd01066e086f31ba9001e006800707fe0104071812d1d0639a475e81a5041e07e41058cf91c42392431b86f3216a095475a8eb9190e35b20d2c61710ea4d8a0d1c96d15962e8a096c0e30082003421e845b034606941fa86170eb21d6c9b18bbb1772224492481f102590fd63ac875b1a222eec5dc81f18f421e7c5d684bb176506960d1843d08b6010407183ff00621d646c28c4b0de617c43b186cb09623312091c1230349068e1ff85b706ba0d943ac875b0f8a36843a7412d8bce3a62071c00700623b3c7588e8700820ffc006875d06ca1d6c1b580e30b9218243a387491d8613bc2828dd1063604b46a68cfc825b018c736800d006e04d409685c1266d04b60968ec7027f1b9c13a412d806e018c2fb8711001a0dac30e841310b647bc1fb846f08e234ec11e872f127202fa071c00700623b3c1ff80411cda3a1c388875f0eba0d742ab836b0aca069c17684eb1b46072416e84d50032011c5b685e519fa18dc0fb8e2480830ffc0038031001a1d741b287590eb60dac0d18e871d6239b47658ecf0c1a368c3928041099a038c76185f307f2213492481f1025a38940fb88d719fa13bc1fa412d8eb218343ae8725001a1d7c0d3863726f604b42f285310a5e04fc48143c38df603020f8c1a300620ffc7588ecb0eb218343ae80071d9e1c940718ec31b2a3a1c00685690aae07c472687fb1a7612342388b9c83e313346d180410be60fe4428882f109a49241ae836b03e23b4c2db80c10e9e1b9435e83bf1d8e227498b8d3b1ae238ec11182b104ae096c6bd8e2483e30a2c736835d06ca1e741e183d903e214e45bf40e39cda00341ae83650eb61bcc0718e4d0b8207c476983d90a7213620d1c3ff06ba0d943ad81a30bda17a490887131d063984745828b0416038c1ec8e99078b0f0c5c241a3801a068c4498891113247bc92487ed078a150c74885e71a9a34222f3c617128d150e92483ff000e00340d3860d0a86179c74a8e611b36198422d8cf100b200cc09f80828cc349243af875d12c6179431b92711c31179e306800d0eba1d6439284cd07f200049ae40f18ad2157c2ab85650de603c20d1c3c50c2e0ffc00681a30c9a150e306861707fe001c006875d0eb2150c73c8e611b2e010439284cd07f2213492485e710ae4dec6e184ef00c6104a2f3c617081600341b2875b06d6493c70a841303f613bc67683f58e960fd418d4543801a083c0fc812d1a9a3392096c60d001a1d7c3ae8759034e1e146868cd910ae18dc392937b19ba17942978531025a240a0d1c00d1cee193410781f91a12068c71843ff800e00c400683ff266a150c7658eed0c2e484437c8e310cc222442f393290c9618bc35e8ee501821b1477846618df238c403286170eb64704924841309de1d2c17a92f30bcf07ec8d28d088a870ffc99a8007006200342a18ecf1d2a185c90887851a1a179c77986610c8e224c8f793691b65198636586d1001e1bcc72d45e781821bec0708e5a8b8b1af436580c11de5150e1ff8031001a179c2a186f90d7a4cd400686172422198470c85c51b1d1be63ae875b0c6e0c443a44661a66a484435e800d0cc21bec37286f90e02229c74793691b551c0672093691b251be630b91ef1126192c0fd81f51a9a33a2330d3352422185c006875d0eb6198446b84ef0e8e1d2c31782f50e024bcc0fd86f90e6a4f2c9b44735a34a33c237cd1a519b11986908861725b1179e1ff8031001a1d7c3ae875b0a86185c33087470e9213bc28282f506221be403285e711ae1aec43182571a351be670c8d8f1b7a222403192e28cc3003401883ff0182155c2b2933509d6150c31b862f0cc238646c78e391c5a13546f546618c5e0ffc99a800d006203042a192110c2e1d6c2f382f50e9613bc46b885b10c247bc44c86608bcf0ffc99a80c10e0201949088617001a4bcc0fa935d10b621848f788990df2179c3234701a422185c006881b238247bc44886618df2191c97685e78d961b1476b86f31ca9150e7438da31112213492485430c6e49c471245438eba1d6c3a3874909de0c4446b8e2487ff001c0068e831d7a4cd475d8d9f08161d742b2875b0abe4a1c710884f111102565ca8b8b0e2a2daa003c0310816001c35e8095087a0ffc758889b08c10ffe21e8095000e1af43108031001a4cd422d866107fe33f468485ed0c8e224c8f7936919b10ffe0038095087a198499a84bb0c4200c400685570aca13ac2f38ecb1b46222442692490fee0ffc6e884ef02a2150a2f3c0590c4200342f692910bcd1986006933500623a1c90886210d7a191c44892490fee371c0a8845b19e20ffc27784bb0aae159427585428beb07ec5c945e78d7a171e00686468b8b4f2c44440f19d6a1fec3304095800e1af43108031001a02540788eb10bda191c44991ef001a367c44483c59d760c5e306831681e3001c25880f083e33934736835d06ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d643ad86db01c611bc49291ef1126034c6b4827d1c3a48cc5e081f5272212d436887c51d5909263ef8d330de6037472241c78de639143ef8d330dd6393c06e8cf4812b4e6c04a8ec30fbe1bcc69d8e4d01ba06960ad8cfc812b125c006875b012a0a2c37987131d163b5c1f1861302b6340401b81a5038e11045cb82491db609549ad800e84ab1d6c5cb895f0c26259c37f87811122221c77086a10df62e42124c6f307d21d7c2b483710abe155c0d3860d0786479431f8ee0838f3a2c0068eb5037a0c5c76d41bd8a2a477491e41a58de6056c6808037001a1d7c3ae81a70be207ec714863909da48a436f82f50622375476d800f289a110475a84f5107d02561b78365012a05840d28e1103f6056c3b341a583ea0834672815b888a2fa204ac1bd012a071c72881a523ba056a0e3c1c71dae1f7c6088d4301ba34120e3c00d26aa224c8f7815b001a09240e3860d1db622246d34249808e012c68080db1a7d056e006949502b600bc49341bd801a0dbc1b281a71d163a3c7208609165a3864140825b24be2d7402b844519e102561f4800d0ebe15a41b8855f0aae069c04a81a524964d543048b2d23ca48b4774933512ce3b920d2c5ed001a416c72a409587d200343af856906e2157c2ab875b034e224c8f780951caa39443ef86091a4e479401e8e5b124a11bc07186ef25ee397204ac8912382069c04a8ed70c122cb47168813093235e204ac89323de17b400686c7012a2e442208445034a1824071824908de00dc1fb41a59d6a21ec6d340958d8e184c44991ef0bda0fa4006875f06de15a43ae837106ba157c2ab8759034e069431a91e50d0a18340de82511db60434680856125f63ad42668441012906963638895105e22448e0822306de0d943ac875b03860a040d28e35001e096c3778b6716ca0ac43d18ef283870dbc1b28160834b0dbc1ae83650502069437782511c52043412d856b1a010696006875b034a4bdc71c41a58eb6096c2b58b6716ba1e042228d1082b71d7c3ac869a825b19c43398bea81fb17b4444885523de170c9e840e38ebe1d6471f40318ebe1d745c986530061010601e92d2806325ec2f24007800e146418b80e30c2e010400380310816003490880fd1d221934448924926b2371c0d28e910a3215942ab84e3001a0d741b58b8b08c2366c0ad812d1cc1056e0a6813d146903f600380fd099e1c6a07ec0e30082003430b91ad132d038e02080070a3200c4205800d0aae159474380fd09c63b2c2678b8b08c2038c7368ecb06ba0dac6d1812d85da0b745b640fd800e146418b4041800e1464018840b001a1d743ac804108c203f47438cfd00b204b43068e011b461cb43f8814109a20b9c0ad93331cda3b3c0fb83191c4904b601880fd1d0e010400385190816118400685570aca138c19c8eca81fb185c0208007001a03f467881fb041a3864720813f0de63a3c74585591122492498793591d2a0c646e340fd825a185c01880070a32102c02084610eba1d640e180fd0c1a0b9c700872c81fb00c400380410a32102c23086170bda00343ae85570aca138c12a866d0c121bcc13a8d090ece336426781f51112273467291ef01fa224c9ba8d0484eb083419c8e5684ab001c28c85650aae138c0188041081611840068255067234241068e5684ab001c30b804104aa3b6c41b8d0084ab001c28c85650aae138c01880410816118430b825504ea20d46844275801a15a42ab8759099e32243b182750ce619c45f086e318f909d626785612762321212ac0070a3215942ab84e30062102c230800d0eb204fc12a8d051a124abc2678c89190a39f49d842558a3215942ab84e30c2e003412a8e4b1dc9095600683388387312c67686f303f617c470a81c31cee158435e86bf04ea39d20e1c519001a15a42ab860d0ff638046cb848d038634aa096c031000e1464205804108c200342b48557064e083c1058c4b19e21d9c379812d0c1a1fec7008cd9091a33440e1c4d108e231f2096ccf10a32102c23085570aca4e0a020c0070a320c5c0204005828613c400293328083011c0038031001a1d741ae875b06d601047438ecb0bee038c73682ed1b4647ac0e489150286507416e85c910a6507c277875110760bd40ce833481c717dc0068da3122a214c90583ff1ba213cc99c4041800e011c006861724220104748812d26b2376c95a8041000e4844748812d1cee07e41058e311cae1bcc85a8edb01c63b92096c00d10b647bc48a8dae8083001c28c85650aae138c205855f008203ec279850f07e9010602080070a3215942ab84e3008e0d741b58255025a150c70a820b1c220bb40b98d8f03860b7411e8a9102da348a2a1c0470ad20d742ab836b03f207d47308e3d0de639c41768d9702e6070c11e848d1a5611c40b68aaa8a5f36f40fc8dc2825b011c003800d025a0ffc6de80651b0e1f4c43d43ff808e4ad2096d2b51b8d010600392110a3215942ab84e3008204b412a84f30abe102c28c85650a1a32aa096c55f0816001c28c85650aae138c90880410a1a011c09692b51bbe13c41faccab04ab133c0d2c4d31b3504b62af840b000e14642b2855709c64844020850d001a0fd410582550de642d40d288b310c222642ac812c87eb157c20585190aca143473c85cb1cc109564008e5a834b001c28c855f08161594286855709c6) (ReplayFast.packedGroup 6 0x2e5c28188c9171a3d54767873916e9014e9cd8e6d001a069c1728639165a09cc3068d711d96014c4668eb10882205c9c9400ba7360024006836f06ca002c0b08e4d20c63892005d39b1c9a07cc0e18e248013001c004934d0012002c06b803d012a1b3436586bd0bd2001c00687590eb633d47538ead1c8a011c3c2813f1d3a48cc0788e6507aa4ad43e58dc90b5204cca0f8d9c81e303c49028d9c812b001c006809501ae33d47538e650f0a3a7407880fd0b7503c610581f9038d025604a80d782b64aa204ac03d0bd2001c0068cf5012a47bc44986470c2a48cc9b98eaa8017002431e803d000e00343ac807b00163a9c06b80f1266a3aa40d181bd01823ab43b18bb5041a07ec0e3ce45027e38720dec7590dce1b947228ead041a1d8c5dc41a39d52155c3ac85651d3a118427184cf191232143b186e51d5903c60038ea700f618f4006835d06ca399410780f108c22e4437386e51c8a0f6426c8eac81e33994753835d06ca03c437386e51c8a0f641e28eac81e300343ac875b17222edc5da80c103e23ab206bc037007a17a4003800d0ebe1d6c35e86cb0d9a3ab4722813f1c3a48cc0fd805701ae399492e8eab0c5e1aec12b92670296030474e40d7800e003499a80c11d5206f474e400b806e002401e800d0eb21d6c0059335092e3b9406b86bd0d961b347758e5501820f5475c87cb028e16a486540d7806e0f8c2f487590eb6035c71681a10c3207ec02b8a870ac2224c4488eb923de4704220935b124a4d845ca8b971dd219bc39b40d789da0bd41888ee90c2a1bfc323856111223ae446384410e7a13bc3e8400b801200f42f4800b092e110431e800d06ca0dac73a820f01e2205c4ce831b1bae38b45ba82fb03a9002e1f48009007a17a4006875f0eba155c2b281a70016125c73a80f10bca1834271820f001a3ae473a814b006e069c3ae875f07d217a407885e50c1a3b9486585a9099e1d643ad80d70d7a1b2c77581bd174e18643398e2d0f962d2c15982e481e318e431a8e2d25663ba206bceb9001a1d7c3ae81a701ae18342f28dab0c224e8a06bceb926ee3b92005c3e9001200f4006875f0eba069c00586110bca1834070863d00f6312c01b938b262a4a52005c63d00f6312c01e85e9001a002c8f788930c961b349c5400b81c20fa43af875d034e39547248631115e17943068e56801300f42f4863d001a198c35f861300120974005824901ae39046748e3d18960f8c01b82550c9647bc44c87ed271e37040788e490ac221ec53f81c71cad03c63ad84410a062e5c4af88c9171a4c343998e5a81af0024124800b04ba184c01e86bf01ae09548f781a304ea00f42f48007001a069c13e820f0c96224444c91c10fda03c4748860d165a4ac44518e1881e317a40068037008224941588ebb0c1a03c2158c00d006e2494237820f029621ec53f913100a6071c6a392351af9071e0d3860d038d09f67308e6910f6365a0d1c03d0012002c12486bf0c26097406b825523de198c006827d034639844578e68834717a43ac820f17721c442b2855709c647bc3b186410df625c40d1427d8012002c13ac4410879095630986bf0cc617a400688931156192c543820f04fa385206bc03d0bd200349e88cf1007a17a4336800d0aae15948f788bf0082334411e87fb0e5e183406b82d51a12146426785bf09c60fcc73e86771a221bec5f7424980160974309803d0d7e198c0068275112622448f791c111524cd413e824919e20954684427da64e0b92124d33523de0034124891d1c3238c44448d8e849300f499a8613056209240d081fb00ae4d8417a827c856312646be427d8c26198c70d85e904fa1bfc4bc930c84fb12646bf4275807a17a42e3400b84ba184c01e86bf0bd2001c0068e7f1c8a33d413a93cb001a01046998ed9001509d601b86130d7e17a40068e65041e4e44449889923de1fb402089251a6611bc91a8d6900a64bf212ec03d000e00340ad8e7f01a6116c74e855901fb224c8f780fc81a7011c34f85690abe4342004c00902b600241458613007a1afc2f4800d06de0d940698cf1041a192c44891c104ba058470c425d84b615aa069c613007a1afc2f4800d113a034c0708cd11db234249e5800d04ab222466c40d799f2110412e40d3801a0a2c31e8c4b26aa224445480090c2600f435f866301a61a9c12b825b05ca3392069c00d007a1afc9aa800901ae224445486130cc6034a124c4991ab9071e5968d8e81a70a2c1b783650d4e1264904825b05ca3572004c03d0d3e17a4003800d1cfe2274699800926aa224c44891ef01a6038467a40d3800e39fc01e85e9001a034c7b28e9d01fb21ec6ce40d380ce01ac90f4095800e39fc00683df00173aa44448d9c8013001c01e800d0bd239fc44e8d3300960f8c35f86630abe155c3ad8565041607d41068e651c3a33d49b983df256a01ac7b28eab1d52372428b8e9d09c6472c37f84f5099e049c656800913ce1cdc005403d800e003404a8e7f1d4a18243798e45038e3a841248cf5008e072416a82551d4e1b1c01e820b1cca0f7c75480fd1b3900f63ef8d33007a071c75086f31c8a0954753824919ea182402381c9001a0d741b287590eb64d5444991ef124a034c2378d6901c6019c3778bc101123ab425d812306820f6212ac24919ea1f7c699803d038e3a843798e45001a)) (q (ReplayFast.packedGroup 6 0x10f4005843b0009002e06980330c7a002c0038efd007a0b9c1ae83650eb21d6c3ef812b08fe038c3778c4b07b2048c68880099cba03746a7400581a600cc018800b00be001c77e803d05ce0024921860f009e003490e861105aa1d643ad84cd000a2eb45dd8bb90f42035c95680f081af33646808d11028613fc3a78897077e5022002c20f03f2336467a8ce5000a18dc68640d38066001c77e803d05ce0024027800d0abe0d941b5845117be2fa404681e500d22e4ca29831b0a5e32346228107162d00ce005805f0012001c30787e3009e00341b7835d0abe1d643ad803308a224440ad808d03ca48e403482511922326c64c945301ae1e846468ead006f13cc6f040338062017c0038efd007a0b9c16a92430c1e0f9c006875f0ad20dc42af8557034e00cc01b939b165a47946d18cfd1c4a09c4767403799ea3a8422780368067001c01981e50812113c240933119f900ce018805f000e3bf4004924305aa00342668033089e368c67e80051d9e18dc71281f704f500ce018800b000e490c30787e3001a0dbc1ae87590eb6042c91c8c9119362e4c64c82510f42035c769862d1ac900c602f80071dfa00f41739243001a365c0198ced00620504736939b0c5218b422780371cf2493c0f284cd266500ce02f80071dfa00f417392430c22013c006845101222fa404681e5024e399403484cd25de370a018c0071dfa00f4173860f001a069c67680311cca2cb421d85f51c2900c601e80071dfa0b9c6cb8ced0066017c0a0860f07ce00343af875d00b200c473c930f2666218c43084cd0fde22642048923010611fc70a85f124d2156473a4031807a001c77e82e71b2e017c921800d0eb600c2005c05f000e3bf401e82e70012490c006920f099a12ac90b8451089e10ec25d80e301a6365c7388e6d19da39940a080592666002c73c40d3899a16a416a80d301fa336467a8d01028600142958d0d10ee18bc44c85591a0903f6956820f01e3057c51c40d39b4633f4750814300660164999852b1d9e21e431b87ef14fe3892018c6371c2a248c0fd803080bf017c25580f080bf00f40038efd00be1c443f1800d01e22c8406940f1807a00246cf80071dfa0b9c73492430c22003490b8451089e10ec67c8eb11d3a4ab4019820f00b249d2069c7590eb60ff406940d78eb21d6c37d87c481a72aa46488c9b193216543d0857c80bf001c77e803d05ce1d741ae875906d61a0201ec0070012183c2ab856509ce013c90e400b8c5e18dc73a8e1525be1562004c0071dfa0d741b58009089a3cb2004c03d000e490c005875f07ce1d7430792691dfa0b9c30882d5009e003461d81d7089a0f0c0f284cd00123b5c7758ee50bd21d8c365864724f616fa004c007089a485c237804f187600f4921800b0c6e18443f18223001a002400785c50bd22dcc6f78646801300340038efd05ce013c61d844d03ae0f0c90b846f007a1f8c111875b25f2002201ec0072486002c31687e3007a4d02005c0070fc64d040038efd05ce0a2c09594c9007a11341e1921708de002c9738007248618443f18223001a34443b38d091d121d8c2f486471bde16f2005c0071dfa0b9c00594c9007a0f0c226812b064e146492183ef00be18ec2059347088e07ec7148e2d1c721b040bc405f800e532401e83c3089a04ac00687590eb61b9c02f8e291dc207ec5c88b950f3e2e5a02fc0071dfa0b9ca64803d0dce0f0c226800d00be1d6471c8e310ec61b2c64a405fa99200f4373800722aa11341e1800d03f62e4436580db1a9d00f600391551a761e1406d8cfc8017001c77e82e724861f8c1b883650c6a18a4317803d22aa04ac171805f1b463a847618ec71a7611341e1921703ca3b4c28086c10c6612e4005405f800e00f409592430c5e0f0c0038efd05ce034c02f8ed71dd61d8c772405f800e113490b8efd05ce1f8c111800d0eb6034c02f8c9a81a7001c226800d0eb2326202fc46f00be00267788ee10bd6002202fc6c50f42324c25c8c90807b075c00340318fd2457c95c400b86de0d741288d4905722882004c5591bde2dca003c0070012002c01881a51d4100c6301939b19ea11748d080d31d4d002e004803d000e00343af875d0aae1d642b281a7001639fc75083e30be6180c01893351b3a13ac754888909aa213402f85e513de1d8c75680958dea195a02fc6110c4e18a43168ea71d56387433186ff0342221a018c00706ca0dac73280310c5218b47558e1d063a07dc6284031800e017c7328603007a00343af875d0eb2069c2f28095130200c44b986710952259204ac603000e08240fb8e451c3a4c7c3fd8d69019e34ca02fce650c0600343af875d034e00dc4c485e51c8a08244b140379cca0d941b586290c5a3aac02f8e1c801700249cd800b006e025473681f71c4a4e6c1728273272d0256005803d2736002424b8ec70cc63a1c2f993351d9609d475888af099e214442988a11182014c76986c10ec619e433d85bf08e2088c16a872f1a75014e3ac875b00831bec39d4037801600249cd8e87007a003401b9335008211045c940419d963a1c2ab87590eb6159475884e3099e2e2c5d387631da61bec1ea8ba30f9619c425a8b98806f00dc2f9939b001a39b40298e2500ae02547588a7f119a1fac76591ef0c1a010448a87fb1f0d02569cd800d06ca1d6c1b584412726) (ReplayFast.packedGroup 6 0xce627b8ef2865f16843c942e7853a0ebca2342d38b2a264a13dc3b50566475a138c7b7246d09269a7824903fa08040f490de849309c40f58e0e80330064124427586820bba12ad2010125071e1d7884a815715d4a2180d680630ed415b83d680570e349ec40278b2a19d43fc401984aa16dc00c402186de09ea00cc2550b62009c3f0866d071e1d649d382550b5a23c41b183db04aa00ac01080190a7e14cc22d811d0062490447d4019816a53240108019289a02ac0a9808a81570fa41f3803901562c02013c4b3004d00c60c7817f11f9009e13a93a7004e152412a85d70b9e008400c85e1038e16b401887250a724f8404582d3123e063c48142d387d20f9c27f88f101563b4213ac0270a9209542e785e10a761c940e3859f0061071e5028275141d00c60e38338804f009c4fd84b300610ac6843909503e63c6a138d0cd03de43f20f2c33f23a9009e01384088347154428b4027804e00c437386e5085202261a08092804f10a401380310dce1b6c37086e50bae173c01080190812024c19f88c30392022400c85cf039225ec1ff8197a13a430c0fa909281130e2ca1e9162804f00c41fe802713921ea4509402780621b9c36d86e10dca02240f284b10126528c2c4877907fa16a42eb802b004200642f080271e8a0234197833b06820b9c2a38749032e068c21e896283cb022435280308113022401883fd142502263d08a0e80630794227808907c60fac01884d90eb60ac42d082d30b62006401380b904e10b4e2c182d306b647c2018c3e303ca113c3c880310b6627ec23a819d032a246a018c75b11e2059c2db803087d702242ee85cf0d2e0f8c25585dd0b9e1a5434b848523b600c21f1c3e30112079422785dd0b9e111c1f587e109561a5a1f5c3e308e109c62ee85cf0d2a0fac1f38270888f17742e786951d461d6c1f583e7088e27ec2d085b104e323c4246811f04e228244d2867513c90f8e1f181e48113079404483e385620922044c1e5089e11c424d87bd0b4e0edc3cb838b0b9e1784995808902f314d4a1092e081130fa4010801907ce022425785b1289a05e405583e28937241c2d8817885c70e2ca1d42d38b0605e213dc005049907962eb85dd0d76113c2e7849b05a616dc25785b1095607943ac88f106b647c49809439120d07962d885b70bae173c1f483e704f60b8c47881e50caa13fa171c5dd0b9e1a4c08f8167120e50e413882e287c72c0469842d393f6126c2eb85dd0d7600ac2f084d9076a111c2148167071a0f8c1ee94a1284209bc169920702e50f8e4fd844707c61f1227fc27f2425136620489fa866b133c19a44a9800a0dbc1ae82b3049911d63c883e30f9d10260ce840888e3111c4fd444f84aa0922223c19503162432222c38d07ad10f65a388f513a110a60c5819b11f910260c58942832f108c0cb43fd833a0ff20cbc547032d0ffe4bd89bd0362268a1fec5a70d5a1c3c4e443f986760f6a1fbc7bf0d16528a1facadb0ce2238c434847487e7426c84881f31e450fb61c0884511750f8e3ac81670b2223c21efc33b05d9071e0e388f107ce3a5c1f68db509d613544f641c786d60d7400282f1000a38341f38e9907da36dc27581c6878b081c50e433987d60fb47778ef10ad90cde90685aa866b134482e427b9396274c2ee85cf07d60fb44ec86930ce2047c0bc856d04f6276a18cc31901b603847d643199e7a037c77b431781a2035477b43119e0a036c7c242e3926605fc4a942b182ce16140bc427d8566473a13dc79f1dc109d63cf8a1284e309c44ef8677133d09c633886731329095625782548287050c888425d8b3a143a12ac19713ad09264fd818b129d082e1a08e0684130ed492c41e58042006404641d789ee3e3a0cbc0190042108c046819683ab0e2ca35419787ce0fa40cb81bd0846173c2eb865a837b354c21684370866455a0cbc1bd032e1bd40ea81d6832f06f40cb83e707d249bc7a981e50412075437583eb07da27ec28f852313ea27b42c491f129460d6c4e4856d0f52169450942098846175c2e7865b03ad07561f483e703aa07c6212842b1e9907960cb89fb07d20f9c7a981bd141e1ebc3d089c91a72284a0ebc3e907ce36ea0e3c4d505be26da0dec5cf0bae108c0de83e707d236fc32a8f5e837b173c2eb842307d2071c21281bc838f0f9c1f484230bae173c7a48f4b085619547a641a387d20fb49154197832e068c212842d07ce10ac0e38f4c83ab3d240e8c4311ead068e259819707ce0fa421185d70b9e068c7a481bd886219547ab41a3832e0f9c1f484230bae173c21b84330caa455a0cbc3e707d249bc0de81d1032e068c25583e90032009ca2285850176036c7e2419787ce00640138429032e16042c280bb01b63efa0e8c3e907ce36fc7af81c78846175c2e784b30ca906f61f483e712c233da0d2c59f0ad9068e1f583ed0b5e16d42b641978b3e23c20bcc75b0b4223c2001c16d0276000a0a1d12309ee41b20a0c45d060d04ae17c825b03a1010e2fc804322a247da07ec05501f9048e2f7864a81fb00d409a8203010503c61c6947e81c7038c07080d91e01038e7f880d51e71037678e8e2281af0e1433985750edd034e0a1833680bf2cac28e8b26809f00cc56c403d89ca518c27340338c8a2cda018c92b032d003633290110d25002e02183f8800f160c8544005800e))) (q (q (ReplayFast.packedGroup 6 0x7a4688807182823972030c0551da64d6c75f8635000a38341ae855706d6159498592c31d32138c7788db705e20cd413c405591923784021935b1d7e001470680551a224dcc71c81ef0c320184a2684311d32125c48884991dd63b846c186630d7e0984490405591923784021935b1d7e00147068035040e015409b843701061fa48e086f91c3638e417a8fea808739ec0698d1100e2010c769807301fa001403a8e0c80e73bcc0218ed300e2034c6888e7b000a38340398ead09da39ec0028e0d1a22080c6288e3880e717bc1018035085e17f49518c45065a120a021ce7b000a38340698d1104060d741b580731d7e052c03c8ef3018e3bc417582db0dfe30944dd92a7008610b471c8e991d5a180459640c7803201e477980d31a2239ec0398ebf029600147068203006a1d7c3ae85ff018e17947f2862d1d5a119c71c40c780f23bcc0698d111cf601cc75f814b000a38340d48e3902564a9a03cc0711ae501ce03880731ae63bca039c0191cf60f6403880d3000a1d7c3ae835d06d610241758c25183a26ec17c82fb1c7237843168aff0bca3ab4300929880e3034c68880711da601cc0d480791d5a2cb40028e0d1cf600d410182f5018e20e4778860b299e3a62063c07300f23ab431c80d31a2239ec09a814b1bc22bfc75f407180e606a403c8ead165a18e40388e7b000a38340698d11040600d41b2836b0bfe18047788e991dbe205490a88af1d7e138457f831e80f3006403981a90ebe1d7403c8ed30c5a031c2f24079800a38340698d111cf601d60a285fc80e70bd473d80051c1a034c6888203006a0d943ad836b1c720c7418d88c91d5a4bcc40d881f101e1fb476f8a4d1de23afc1478505036e4cf42f78ed280e339ec0028e0d01a63444101803506ca1d6c1b5807305ea01d40388e390636046403b8ead25e6206c4078edf1de24cf41478ec51da501c60398e7b000a38340698d1104061d7c3ae807100f207740ec8d831d5a110c0638ed3085e2d740648ad2818f39ec0028e0d01a63444101835d06d617fc3008cd31de24a6416d8b6a80eb0d941b5831d00ea0c7a039ce7b000a38340698d110406157c2b2807300f201d47568de1018e3bcc28b861a818f1d743ad8e1280e701cc77980c701fb386c75640c780e63bcc71c8e7b000a38340698d1104061d7c3ad8625018e207c468845504ae37840378d83119e098472e8eeb0c5e4b6a063ce390c4a01cc7798e7b000a38340698d11040600d43ae875b0fda48545268ebf018e3bc476f880d2382234422a8de100de14146c1875104c218bc77540c78eb21d6c72192e51ae6133474c93531da501ce71c80511cf6001470680d31a22080c01a82f924f2206c40f880f10c23b7c778807300ee3ab406392ea80e739ec0028e0d01a6344410180351c72014493c881b101e3b7c778881f10c21fb417c8de101fa031c756841d00e5031e688930f25324b9475f40739bc238e402880051c1a00d40cf836f06ca01cc6c184971dd60a2413089a715ce300408280c70fb9034e73d80d307b2076a204c0050eba0d743ac836b08110f660028e0d0eba1d6416a82db1dce3bc20edc0d3000a383473d81db1cba07f41ae875d0eb20dac1ec840985d23b9a1ecc00506ba0dac1e0c2eb16e10a3e0028e0d02570b646db40d39da6034c09588591d5a185c0ed8e5d078239ea095cef3000a383473d81db1cba07f41b2836b051e04ac71c428f9da63bcc30a80d303b6397473d828f1d5a0f060028e0d0bde07f41e0880f112619248ff86cd1d32244477043c1800a383491f8db6851f0dbc1b2836b0c722bfc18f920923f1034e1ae836503b60f6472e800506de3afc0698e3908120f041478e7b081206a459680051c1a076c72e81fd06ba0dac2ff8cd322ba2dc2147ced308623a6424b920912223bac37e8ee1049a1b0c14743c19cf6076c72e835d06ca0f641e08c6488133afc756944d07ff00640d4875f0eba10ac2128ed31d3218b430085e481a73afc0028e0d1cf6076c72e81fd01a637841ff8ead111a107c40d880f08110ffe1b2836b039a0c6c70d8de1039a3afc0028e0d1cf639740fe855f0aca3bcc28884f51f6d034e0e680051c1a39ec0ed8e5d03fa0d941b580d311923bcc095c31d18a1034e73d81db1cba3afc095881d1076206c40781cd000a38340fe835d06ca0f641b78ead01a60ffc775828104b610241e08c0688130014706842b084a3b4c74c93ef1222353c0da8ee081a73afc73d80051c1a3bcc17c8db705b2034a1ffc0051c1a39740fe862f265218bc21584251da6472474c412b800a38340fe812b1d5a1894032890525aa360c24e8eea8257001470681fd11923bcc311812b120a3bac2528d8283b7102471c81db1cf60d941b583ff00ce01a46c18de10636296a1ffc1db1cf60014706835d0aae0dac22b83fe8813076c73d80051c1a0d742ab836b1d3e0ffe6a78db705d205d416c816d14e1076e73d80051c1a0dbc2b4835d0aae0dac6c481eb1b6e0ba471c82d91d3e01ac0ed8d4f27e63b84129848d229e3a621fec5c90e8d0fae317932887d3001470694c901223b4c1038d1087cf130429684e287c705a4126435b86ce0d64174433b836208c20b4c01902d2023a184c15f0612055a0c3c18714be064451541878306061c50c42ab86ee0aaa00cc0190312253a00cc0191391) (ReplayFast.packedGroup 6 0x4be002820103ea3792091c7db1a45046667a83e50c2a001467085ef033e09fc2158cf9018203f437286ef1a12341468086ff131a198c8d8405380a20024091828b0386014c37c855f0aca0464187944d0a2e09fc09780631a1a33d466e842b09ee33e45a680c10dde01c208cc0e1023104be029828b000a10dc217827f1be63a7403180c10dde3a941138b52823313b4029828b19ea2e4c13f842b00c633e406086ef00e22d4a029c0050402083467040518012014c0288e11023233a4091c7d7025e02440a98123289904be03593f282330dbc1b2944d085e058472240518232014467481ef025e392421b8b92825f04640288ce903de0d742ab85b70e9e04ac722935b1cb604bc0a893d91b8205cc17f8ca116f104be72d81cd06ca0dac2a285031b820c9417f8a2916f104ae217944c820b1d643ad94b30e9d014608c805102565132028c11903de186408280c102a61af437286ef0c92395472888931122203c8e081b51a4e3644028806703a609846b0412b83de1864724842b0862391472084970092244472a8e51131a224c40781b51a4e120403c405380a60022091c07324b5046600287590eb601046f44105800a1d6c2f785e901a637a43788dfe81fb1d743ac860b25a1034e00285ef0bd63812041c20103d2389203cc5570aca193a039c55f0aca4dcc28887d080e3001467082271a010186002807100c237fa038c227044a34fa031c00506de0d741258489004101861148d1e80ab07a40ff8ce4808700147088de903da33a201bc0090dea1972004c0051c1a015475680371da636dc0318e990bf601c475f8425122a213492480091c72019446b92e909de020c77940098086015475680371da600240388ebf1b6e001470680631d3217ec2128915109a49240398d1109a215942ab84e525e201849b98de10672320a039c0051c1a07b49878e390df23bca038c009006e3b4c0028e0d00f234440ff807080c7002401b8ed3000a383403182410c5a38e40f48071a9923972031c01900aa3ab401b8ed30012010c30093a91de618846db80051c1a1d7c3ae855f0aca3afc28684f100e2018c4e7885f0bca1ffc3168e3903da019468880492826378417f88ca80e33afc01b8ed30012015475680051c1a10b41ff8d111c7207a40384009972600dc76980551d5a010c2af8565001218a46b980830626143c12080d280132e4c01b8ed300aa3ab4021855f0aca01cc28685170012034e179929880134dc468894c927de0022039cba9006e3b4c277808300e63bca041c75d0eb618a43a34073806e3b4c32e80551d5a13bc02184f109ee3afc6f0815109661512030c55f0aca0182031c8d7082638e403192f11bc1018697886f90a2d00de02a8ead000a38342f780611d7e10ac01b8ef309e2103401b806100aa3ab475f8ef309e210ac2b2855f0a1a0014706835d0aae07bc1038db71c72344474f8d4f02ea05b4553403780860014706803703de081c71c93731a2100de02a8ead00c23afc21580430eb61be471c93290b9201cc3a582f5062600dc98c407380aa3ab40418eeb00c23afc21580051c1a185c021855f0aca13bc28788d70fae01cc01a8d108107015475680611d7e1d742af875b0aca020c71c928700aa3ab40308ebf0856157c2b28ef30a1a4d9a041c42b000a38342f781ef00ca020c779918d25ae4ba2041c0051c1a07bc21583ea80e70014706875f0eb2216c430880f1132222c09182230d7a1afc34a8ee080c3015475680791a2210bc0028e0d00c217bc98892a280c3010c0028e0d040e4b9c688405580860014706855f0aca015403080731da608040f782071cba38e468887d123da14440a983e880e736dc0028e0d06ba155c1b585650c564b0c77882f105be01cc74c84eb09aa30ba039c0191b6e00147068ef105be0dac1ae82f10ebe1d742ab85650c0209042f28ebf09ce134c4da406180c23afc03980831da618ac120408380e6001470685ef1b6e020c40788931022228402a8ef3092e3bac07e848101a6353a07ec615000a38342f7875f0eb219244c686bd277a3b82069c0051c1a17bc237847f1dc208ac5b940c78c162cb2041c0051c1a00fc3ae8759036e016c16a929d1de101cea268e9900e63b4c21a8d1100c23afc03cd2e7008501ce3158e99000a38341ae855706d615949618db705e23bc427583fa80c30154779855f06ca0dac2b2851900c23a640398de10a2213d43e88e39064a0bfc621843108663b4c9668d1080e7018474c804300e610cc3eb8d1080e7006402a8ef300c201cc769862b0ebe1d7403c89d50bc901e674c85190aae15942ff8e5f1de101ce74c8615240a36da030c05500c218e43158ed300e601dc063805500c218e431580731c72020c03c8d10818f010c21b80751a2101ce7798e390a32157c1b2836b0aca37842888325025d018628c80551de60014706855f0aca018476985ef00e6463444891c1018e378428892cb0fa238e2063c05500c201cc02180791a22020c9148e38810700147068ef31da617bc8c6803511321fb402b88a480f301dc021807580925042039c0551de6018476986150a32010c2af8565086e34440368497122212642108eeb1dc2360c288898d23da224471c91c104c201740e9406180321d7c3ae8601184612b497f40558086015476986f91c720014706806103da)) (q (ReplayFast.packedGroup 6 0x1440608d0080a3184c21b807100ea1c44002836b06ba0bac2f587590d7e198c0608ce10932081416d8cd5131a224c448880f115206d40d993cd19a2088c67484810df60142038d26d018201c203ac1a900ea39a49368e7708622cb43058e6080eb01e403a81a9014610ac21880c70186034c07e8b2d244e496a07ec60b0c0a3a2a069d2531d21031e218842b0352031c596934b0c164e22063c0190ebe1d7492d8ea91d4e182c93440c3814610ac0028613018637cc1028d9d131a486491f40c380f201d4060c7d1143e13b2051c07900ea06a40028df71d760814051925b0c722cb424b86051d723ad430986bf0cc60304455880f036a3a7c06140c180d61a9c12b81e2814700640028df7040a17bc0d4875f0eba182c93485e51b3e488c75c8611247e1afca664079835210dc21784351d763a740638e8280eb06a467c8d09085610c467a80c719e101c6734843719d90186000807100c101ce34e929f09c901c61b580050eba0d743ac82e9253a00141b5835d05d2155c3ac856509ca1a72030c00100c201040028e051bee0dac1ae82eb0aae15942738d8b09a630ba030c00106d601040108061000a0d741e04061840a07bc70a405380c210ac02940619cd20b6c75d40539d520b6c732405180a2014c5e48671179d014e33b8673185101466158bd30cea30e2010c02100a21bdc004405180420024000836506ba0f5c3ac875b0c85010600280411bda381416e8d8a8083495c16d82df1b2d00de00280611bd2349c1158e50805f18b46ab402180020024010835d06ca0f5c082402180120084a268cfd27323a8467e842d07863ac2010c009000200141ae836b0df6030401782e9004100be0028dfb1cda0b646d140219d620d742ab85651b4605cc0108e8709ca1344548817f15e900866d180051bf60dbc1ae8049122201e476184811a76094c0b6822b1501000600487590eb600dc000802f00823a840108cfd00a2019c04881531d62513421293f31d0d014672680d91ae100be00080370012008467e84991ae200bc06c8e4c805f126424b836f06ca0f541e186fb0fae0afc039828880431d643ad80e100823932000c05101c20084004805100a6125c0178001289900be145836f06ca0a04097800506ba339468286c704b62d84377824d00e22d0a000c009092e01443ae855f0eb2159403680a300ea00bc0a681530a22108408285c900020d04393400180da1594004805100a6125c03a802f02a6028c2af814d0a221084308800101a501d635e80c100e9028e004805105160d7405140d381a6125c09780fd00ea1922017c06d06ba155c6c88175005e285c3e18a22805f0dbc145835d000a092c3ac875b0f8a00bc377806081fb034c06086bd0c9100be0c3817d15110006036849700a60144004800101824d6c0a986ef1b2200ba000c00900a60004028402f86de0a2c1ae80050496224c40780d306ca0a040978061011600bc4458e091bca03f46ff400185160d7400080a39c3604149ec80908003224c407810d025e00140008eed1c12128c6a54001892e01d4069828b06de0d94140812f000a185432488930002203c0918de480eb1b1c3668eb91dae10c491240018c2a0dbc145835d000a092c03680d3092e224c448880f2382204c96580a300c201d407e87db248a350c00092d481fb06840028e031c0a096c33186ff13164c32051c0051222030c05184991ab1030e2b4855f0aae15942a684311a5d01d60028dd51bfe05343ed8d911a7d00860048051051604d40108053025e00141b7836501fa04642158137050201d46868e351c123af477481530386096c2db86c7178606744164075801203f409a805100a604bc1458021023210ac09b80370eb6052c3a580c30a0a4a6c92d806900e9030e2af85650a1e03042db86bd0dde1d3c1df816102a6030a0a5c00901fa04d40288053025e0a2c0108119085604dc01b835d029603042db86bd0dde1d3c1df93d9012205866728d0500e220b20a5c28b06de0d94140842b025e4a6c710814b1d72096c5a141378eba157c3ad85650dca030475e88e9250a4d7a08cc75d0abe1d6c2b28eab02321b94474935f01824a1208cc1611c3a0a2c1b78365033d03f60048051051604d40108053025e0dbc1b2811901fa04dc0b081910dca067e1408ea704b62f1a0c8c1610182496c4888bfb0d9a3a920b0c0051be61d6411382251d4a34cc377874c826f1cc402880090abe15942158137029603042db8153033d052e0028df7044e064209bc42b0012014402980fd05160084919812f000a04dc6fb81610bde1c440a541378012014402980fd051600840978005018216dc0a986bd0dca1d3c09b83bf105a380a010c35d0042018c37780c124b5070e2af8565044e064406085b7033f1bbc2a280610a2e01a46c84191a446496a09bc5ef026d05862b4855f0aae159492d8ebb0c1648e406f854c826f0064215800900a2014c07e8731246604bc01b875f0eba268409b925b0296488c30586cd0bca2fec355863a82971d6c5fe842b07ca1cc42af85650a1a3aec92d8bf10dfe488c39c888f0d9a3ae43728bfa826f28f4004855f0aae15942db874f0a8a2fd428b819100d22a346c891e681fb0a2c002835d06d6379470e842b084e388470c8063122203f471482f11c62363c11382df17a104d602880531726) (q (ReplayFast.packedGroup 6 0x8ae0c4894c844f46ac0ec41e38ba2178ca568ddc83bb136c93241d9925e05fc4a641c7838e25040ce8948838f062c0c489c28307245c49686a3126904d60a681530a21020e6cc826d010504be1c581a904f60acc1da8d9905864f24041411b83c6284207fc193125d03f616282e0811707644fc4037806e0ecc07e808b076a007c01481350682046c09781a912ee25344d78909039e03fc8324135806e022c1aa81ad034e0ba2091c183026a048c834413585fe04d48664183a20204d4837412f825e26ba04aca0d012a27e207ec0fd006d05260d481a7213a46fc88140fd876626fa066c1b12135023e3cf89928117253401b808f076a007c01280cd0116032407e812f85220a5c4ab40fd8ba2178c7fb817f0e561fd4497408f806e0ed44d7408b8e22022c003894d031627e2045c0371342022c60a8a0d01160edc1d983b5129a05944df83850eaa0bd42f185d90e921c441ce81a9003e00a44dd8a11135e0b1410991df011e201404a89f901fa04944f981070e720dec833825920dd03f62c3836506c613041f3859d08f5022e1db83b3076a022c5018a0d070a25344df8165137628444d782c50f3e166c0e3408b876e0ecc0458a0d129a12e44fc89bf14220edc04a838505ea0ed40b289bb135e084c047c755073a0d941b182c5108223cc3c7843f13e5022e04584b105ea1c442ef85d90ba2178c07e808f13f20f9c50685e30bb21d244f08677001e28444df873913e5023e17a87f50615022e17a857f0b16112201bc08b0eb20d741ee875b011e1f14377808b0eb226841ae83dd0eb6023c3e2879d0002005c0128037096e02f204ac7a11421023e045835d07ba26842e8808b0eb2177c3e18695011e12ac113408f9ca20a9c50140838352069c0418e4d1bd207bc70840838352069c09780831bf5022e04581ab035a0e3c047408b8ba2178c0ee8095134208ac1c4838d03061c9c00b81a7004a052400b801f05ea022c228845b09d1060e04a818304560e341c489a103ba17442f181530e4e0bec17a828109d10bee2e885e30e4e005c0d38025029302e40a4428185020252115c1ab035a023e0478372830726840c183d6845317642e88656844f089c503867513c5089e33b867313b9060e0ee838d141a19cc5019379089105260a4822b0452426a0a4cf9f044e3eba04ac1dd012a060c1c482fb0ba206a42f181a70e4e05244bb42fb8352069c4d082fb12ee37641138f2503e6424a17dc7631419060e1ee809583ba06ac0d6809506e6069c0d4810302ce24dc487897f12ae060c33989f90f8625ba04ac3d112ee17642e881a9034e025412442f5941a096e12d89ba82930fcc0a490d503da3cfa179d02b205e07d482b41978352069c0cb42eb9e6607b4866425b8e2a27aa0eec0b523a20e3400b8025017206a40d381dd04b60c647d6909921a603447fa82eb224e07bc5de42eb802e11746964281803e4fca12dc5df0ba20a020eec0b523a20e340ee8017004a02e42ef85d104b60a0634a84ad1829096e06c80df1f0a12740d480df1f4606ac1408fd904b626ac0ca891683bb07742598a0283bb174400b80250172177c35e869505d607747d642eb854e268216ec9fd0ce62662047c017003e00940b380b9011d0b0e0d581ad071636646838372829307fc0f48f30827704ec09e814702923c2a09dc2c31e8604ec78642c3828a04e481b413382660b0c0988139202d0b0e0998f0d02523c4a099c13d028e04cc78442bf828a04c4839428f8716005c0d581a7004a0ae436b8d9884ff238c47388270fce3adc1a783c684c30e5c05e420d841a09844a042798bbe17448d783970d263662130c19312150906120817f12a219cc49d4241926219cc4894225862e0c4210ec4970a25085e8308651216108360c4817f1231080e00b802501724ecc05e41e38f4628320eec92f014a26820edc9c703b31ebc50641d38d06074c3cc85510aba47c41ac866a83a70d541b091f10aaa19aa0e6c6af0f35070e39091ba836b13b413d41b383e23d220d0c01b002202ea0cfc5ff23e5064635c847880c301843cb4187882e1c0a0bec5a10f7a0edc3cb41618d72333a0a5c3f108e504fe2c29498826f1ad4359802c80af00d40f6805729a24d8209ac2fb05ee435a091d06f05f2419208cc087010a0082086c58328b9018631791f10cca0182005c5fb09a2002a082c59d26dd006600c874281fb006461140d380320bf2063c0191541030e00c91a68183006416140a38032087203cc019090d01d600c868480e3006410b406380321df2030c01907c100b600c85e48043006401640098f8a0992000c00900420f0c00480210b6e00041ae836526f9014e2bc8fdc80a301242014021a89a0184010800100a2496c0298437086203046784053a4b63a0c21a80c119f101460048001004201840388075000a17ac0d480511bee08140298b2d0c0e3ad406080051bee081467c8497006a3ae476f861324322632029c63d1d3a185c94d922300a6203c4498649131a1b3475c813f1c91014e74e863d253600146fb85690abe155c2b281b51d3e1532028c07100ea1c44002836b06ba0bac21b842b00a237cc0298cf5040a244475280631d4e184c4c68893101e06d474f8d3280c700146f9813f0dca391403182270d9a2f3a028c43700a2125c0608d0480a306a45968607086e) (ReplayFast.packedGroup 6 0x34a2126c3971b5108ee43e92a5239908de3d0867104d908ce10a86e50dde1c2412685c90391082e159820a84571ae4117827a845308dc11d8372844f062c595420d8162520a101c75d059d0806338847683ff084c148823283d31a8c338829d23721b4c1a583492379076e1c28bca83b345ec9ab41d38b220fda0e3c7bd23f506de3058400835b1aa40e940b3815e02cc00f41ab883a1c0a0d4c09d2905002e2c885a70015069e28e944c832f167c0ba4183892615b20bac5830f8216e209bc59d03b504be000856c8243100c20080111c2d046e17b90e882331ef42dc405785fe015a07fcc33195e1c5466040c388fe3022060c39702e902ee1af91d280c30b7c69a81b68017002c030409580160462045c00b026d006600580188107002c7f2407580162d7a032c00b0609018e00580c2806f002c060402d801601d2014c00b1cb1009600580628043002c016401f8016008200bc7070ef5002e005879d004a00a40c181a912ee069c0418249002e007c2f18227006e3b9c03282b121fe4fdc046845f09d20bd2032c02503b225da01bc037004a0e440454037806e002c3ce80250052060c0d48977034e020c12485e3044e3b9c07f91fd00c900de0d38083035a0ba2012c025138e060c0d48977034e020c124800b006e0e2c13c86e91b3100960418025030606a44bb81a7049217642e889c7051e195a012c9770306005c0128037131e02e448c82a1014a0962045c20301fd020e041808b0129020e00589770306176401b838b010602ea04ac095138d02ee005818307960b0a04ac00b12ee060c0d481a7012a374c37a8228812b089c1df800b003e02543e780ff26ae115c25a81e8812b0efc00580950f72071a04ac3bf0016007c3e480ff0b0a05c425d8456805325dc14f80ba8017089c0058183005200dc1c589771b3219b408082fd012a046c0058183005200dc1c589771b3219b408082fd025e12cc0904149870607cc0ff8fe2824325dc14b82008237002c0c18029006e0e2c4bb8d990cda040417e81ab0bb217440d481a7004a025408d8be71ba5046ea1b84852105002e0c18029006e088c05d800a805300a4045c9770552271a032c2f500ca426a014c00b0052022c08d8121295a0832090c977034e06a40c18dd304920d1c0a9813f041900a600585d90ba200a2032c977030606a486a81eb21fd00a6192808a8017060c81889770352060c0d38dd90292065c86c909d0bb2174400f80290cb64c24211845f0896443c892911b00160194312884d24924d6420992e920e213bc89c814d024106ae0c181ab034e4cbc01b41e3a96a078c87881ed1ecd078e10381ef1e5d076619889ba8237046c4e3418383b2060c11582b703c624f40c584b31355078e113818303c625440c582dc83c7060c11582b91342253411581830bc617442ef82b70bb20d44170818b01920e340d389f90fea52b40f1825b137606c47f342e1926e062c259896a85bb12cc4fe42618aea510c45d422b8456071a120c0ef014e3e22115c4b3030507a62c28017004a05cc13093568307280c0c182271419060e11589c703060e340ec4183929a07a411385df0ba2060c159869505c209048e885df0bb217442f1818b089225ac16e899b04060c5c0d889b885c3060c0f482e7044e17442ef82b30d2a0bac120c1670482047a0c1c1e905ce177c2ec85d10bc60d441a680c903160d3c0c187bd1b020bf20c1c5df0bb21aec064817f05c247440b381831aed0d3e06485e30ba2177c2ec835111f20bf48e886bb13fe1a8c6bc434d869a062c4d5434d82fe245c0b382eba3a20b86257800083d30b9c2f185d10bbe17641da8351076e0ecc0f483cd05d60d340d4893f126e0b8449e434d935e0324351901285d706a44e089551366261406481cf1fd90b9e3cf8a1105fa059c0ec42038726080c19041db898214b4288408b83b6022c4e142b18352069c15882e705d50ce62768f1e81031914040843883cf1bbc3b981e6866b1264141432d82ce1694260847d11fd0c9632d84bb0cad0c7e19f874a85cf0a2c1734279844e09e20e1c531038507c621681f084130a4c10442d38f4a0b4a0e9c7b303a504162968104839b0ef40e640a386c2028a10cc68704310c6e0028de4862f00146ff4311800a3382187c0051bd10c2e0028e0c81af1eac06b43058eb234f2131c34d04c50a061d3830484e30e3c733422f877a36e2061c3bb018508261c2822e81470dbc0514061871e0edc3db806104e102ee11380bb134206a40d5828b04120a041aa838b072e1ac41854281861e0a044d7430f838e0a2ca258d990d1a06ac0d38ed50495082605d89a1051609e41068209135a0ab44ac420984f20822185c0ff135102ee4d08299138e06ac0d3828b07163664125830b0d1a005c01280bb052e24dc0c5943712d50c2e14e829712dd0bf60d581ad0eb60edc1b94281850212a40d4827b051e1b64078420984ae06a400b81ab034e09ec140838b041212a4000824b24fe108c237848b094a04bc0d481a705fa24a46f284151c310bf66f984151cfd0bee1de8372840326c44d6879f136507a62ef85d9076e286a0cbc1a9032e07a486c81ef225907a60f4820121e90b9e0d481a7056207a40ff8f2885870b0c01b42e18d46073c87d4281876a0acc161426d8b2a0b9a12cc1a9034e3e547d081eb1f49))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c22e4117822e0e72134c377065209a20fdc1fb1591025604a85408673146c1304027804e0b0a0fdc7391539009e65d8c73168a11cc1a0818b0b5207ec01384ef07ad07ee8e385550aa2154ca4193e5168a1d841a083890b520ed40188e0703f63a3420f828b06ce2b8c1c2847708be14644a58b37163a0f0c8dc83390d3e11d223bc5930d7237c412d827308eb48c414492c50869117e22f88831635117e22f8b1c88e731cc238c18b23562cf21ebc3d703e20f0c0aa845b0a810f5e1a0841e83f70d041c4803103f609521d3c8b106820f5a10dc04d28c507ee3e481fb0f8905ae0b5821a83f70e2401841f186424f946f38eb30249074686a8f3f03f644aa0dec2b7268506ce71b81b3037a07c40e843498692143a170c593066e3542113c389074d009e11382c308ba11c4013818b01f22b8c22e8cbb1c3e0b84100928b16790b868d58c54804f062c65d834101f20b8401388b105ce06542394027a1ee009c3d2819514d9009e0ca802685c332ec17091ab01f22cf49458ae285c31e741a091ab161a0b82239ca5f251629aa013ca5f14da009c533447183162c749f28c5488df0654535446d96221ebc59e418d88da2cdc0c68c7688db1ec4233c18b1621117e3d5888288bb062c5774229a38e155c0b3834107120ecc163802b04524f5a22acaef031a3032227d1ab0f89112e8d994a10f760aea180c10706020dea0f6c1ed1e4642fc0fd909088930d5c9d64207802a004409241ed83da07bc1038f3083db43cc0f68f6a841f083c224820503d643c2224d0bd03f2423a107d14b214a07bc87041f7889207dc0fc820f1e5d07de87881f71ecd11268a58f4703f64382223cf6122fe07ec877443995be10e457b44438b460b3c28b443f859a516a21ecbab1759073e60b8c5b039e2ec221cc1b115ad072e1cd85912902072a21ac1550a0a057a217c1b116f110a619e841e84d30e94134441f858e3a4a20ac591238e51d4a3c94030fa91036298936e87ff294c1ff9437144910263c7880b06f50ffe5238189146107a62bd867103d203446fc43d986b205ca19acb5905110a8e35b8639066906ce71b81bd036501862fc806081af19cc06b92a505450a361ec8ac8845b0a34116433b854e2f7210dc21b07cd0bb61b3835905d90a8e151833a87f731ac62043f98f1e2c1a1fbc5a922a50fce0c58a3087d70a8c0d8909887d32b8433b8b3887cf0ee493543e594ce19c453543e195b206c457143d98f4a2b0a1ebd1ab14890f3633a8ac4878f02a40538a8c878337f459f41c18e460702196c6710cea2b920f4c79f03d108863ad832c82930524110429985320f021e1c34102b10de62d18a9484ff0de413f43a3840a4fd2032c39b00c90e861d083a315dd0f061e08c0b054e2efa1e0c29d05222f6a10fc46d043d0a661578299054a2f120e5c1cb0096476a142c3b5056608540d58703036a0a121b6c0b507820db21d3c3b307f10b7652782dc86930e9c28940e5859e0d22037c06f01c9028605a80a1078319b45ab421d822e0872074c36701d201c21dec29d17650ebe2e6865e874f131c3a4439d8b4619fc3a28db087070124272436f80d201b4a29421d8b4619fc3a2821c86a301cc27342519eea094213ec2b3042a0e2ca2b827c869f172482f434b8ace0d2a0dac4a503690d36a15824e869715943868372869314dc0c341c38b12070a0e6c1cd16790d1e024938685f71d6c10a82fa864b1bec37a8ae880af188c2fd8056839b07345934317855e0a645764315855e0a6460c4305984231e438a8c6e85fb0bf447f42ff8aa6505a17ed4631a410bd605682cf822a0b3a058c0ad01610bae347872a84570454287806d02ad06a615c8dca81f3062c0ca8a69197603e40d4879d28720b0a07cc0f903520b0ca1c81e523560acc2d4822b0f89073638a8afa81f306a40e6818b0586082c0f281d3167a0ac40c5839723fa2c9c2ca818b15f62c1c45d826111b6146429191b701f251320e6c2b5042a16941de86af039a19fc3a0870881f309341cb83ab0f121cc407c817302de154c2a880ad0a220b3e088801e83530b0c0d482cf031646ac173cb3d0f562cda170c2e116761eac5a042e18f421e9459c42cf83a6075411bc18b04032cfc3d08b3c83530b0c2d481a9145e36b45a291af072e16a48e391ab0682303c19085530aa202b4100801f022a055403685170dba0d7c8d982b9097906a62d48a2f235606a2100c537059d06a60c58b3d031646bc58e82c30fea062c593818b15de062c57d8237058607548d787f50ae6062c1c088bb11c621a459b829d23721b5434f863d05c2152c0d4820085c30b0c0c591af0fea15cc11b81d5166e22ec472884311c621a41c085a504c248ec28c944d082e520c04e80ad07ea08041f7846308c2129c5cd809485bb01c41b9423783162cf40c591af163a062c158823715dd0ac60c58b3e846f0b0c3fa818b164e062c57d85950562098428c8236859f007c04a94ae846f168c0c591af0b52165411b83af15f222ec13088db0a4646dca2687890f16105c398869f260a143407c8e730aa64a3c06042c38316067458842b18b2a09842918900853f1dcc27440b18162007a115c21504550a3e18a870b1cd509e62e6938484db01a4092425b84b605fc595425b84b609b4a1b8ab884db31c40c48b2a84b7089c65b425986aa) (ReplayFast.packedGroup 6 0x4240298b3f0b2e062c07d87a315de044c45d88db236e023c2598b3680a7044c25981090226062c029853b240604fc3ce8aef016f2b8c94584ab1639014e08480fb062e044c0c584ef166e0e845778b270f5a12fc1f68053095e2c5a029cb271176238c41388e110da15e438a805f00a6135c16c83f126ae082458e80b715c5044e0058b310213062407d40b3a65a47f408780b30226055c035844881f704242598109004e002c598800b0fea0b540c587610d3a03fc130838d09de03ec0bd828b26861d2c12f825882f705ec0058c13071a0b542778dfd0e96097c1818191219208dc005819a82f7002c6e240fb80161fd41c68381076600ac19f942105161e743dd80fb11b622ec65740fb801616640b28755100620a40e78e0b019205ec07d82631d8220f2130c00b0fea1d8427781d5057203fc34e802b0e96097c89b825981b2037c07090151fbe09647bd425f80161c7211bc3ad02ca0e043aa8107058a1ce41bd878d100a20244038353105620cc12f828082130424a1b8c0d021250dc5888109286e0324084858503161d8416a82370f8e1c5c130853b2889098615e82990ec20c1434e8ff70956344c9ab4237819204240c58761046e480c9968299057a12ac34c8d1304c23fd45ed867718cd098615e82990ec21a646898ff50ce619c45eb4237819204240c5876105aa0c1434e871705320af47fb84af289a12ac11b81d9093244848868425222d0966033928e846f0c1434e8ff70b0a05cc2db849d04b104260058b310016304c005826503161d8408487f50f9d04260c5800b075a03242cc816504ca1e741c087610eaa13bc0b38c75197a32bc0048109071a0a7445d83b711b6239c401882906f605ec62b80fb067e098c420821104260dcc5fa82cd012b1fd4a41815902aa02b404a418b833a12cc0c5422f8016163a0d4c1891679062e0d48b3d0312062a10cc189166506a60c581a903122bba032c7b500c9073e0058c128353062c0c481a90b2e073ca3c866d05362cda0e7c1890f3a2cdc6a888f30fce0a5456c41a9831606740c482d50352019459f41a98f6a2cfa0cec00b0b1e062a0cdc42f17a90196a3a87d528f218142c881670b4208d4863872b00ca1c14248832e832b002c132418da8aa06320c8c00b166a305c0e78bb118b60324180418d8f6e10520c5c0cb2356052ea1b80f980163302065d1ab18f1009e63a800b833a065465d814b031a009c0cd81910196035c0c5818d004e480c07c894b04b6164c2ba800b0655032e0cd8191031606340139203164e062c0c6802701f2096c2c985750016146c2d5887f236e032c15c802b07f1032e0c5818d0aea009c07c825b0b26146c2d5887f236e002c06582d304520fe20cdc19103362a8c0c6802701f2096c90191af03160e5c2c9857500162c241e1851b097e032c2d58af310fe22048db886b13d23fa438884d709620cda0cdc1912506063401380f904b6164c2ba800b2406062c0d483c30a36032c2d5819b10fe46dc4f441a9831a009c8d7821903162c3c58481e908a906462388ac708e229140c8818d004e08bc3df81a8845f11c45514191845e11d4237818d004e480c8d780f90ae6096c1cf81910316063459c8af116520b820d4c28f068206a2117c00b056108660c5800b1629080639c8b06833708541cb816701ae2bcc19e93d7000a0f9a0c8c18d004e002c1fb40d7856600aa005c00b058502ee46c86b90175032e2c9818d0671018615282af15c10066159838b11b21ae400c827b06da018417d4019842a0acc1c5875b0b4e064446c86b9019609ec10c822f0032316434883e28017035c0058c7281af066c06b414b831629a206bc3f3040231cc3fa91af0ae60edc0c680f904b6164c6fe80d70316052c4a585ab110223745938b1d04c219c457d876923660c84388823d04e90806013818d833a063423340bb80c202ea0c6c18d05ce08dc8d58200831b0b9c1d3818c85cf0b9c11bc475046d06360c5818d15f508de6fe8236851b0d041c494a1284207c40aa835f1cc508060ca828c831b31cc8d5818b031a0802147d16305720d8414741fb83f62ae20d6c29d054e0ab45a1418d835a06341e0838f235231ca1e0c1ad05cf062c17341ad9bfa0f040d682d50f3a169c95592830faa0194a3a82348783062c23641718e5e05c21d4c7570eaa33221cec2cf28a2007a1bbc39d18f50cde1f8944c86570cdc1fc429586ee0a549264301858a0cac18040e589920392180c3a9060107a63cf81e8873b13bc1fd4061a6f601821ccc45f15750d9e1bb839c856b11745ff4233856a08ca147c3991db902ae1cb8c1a80c30d9c14740178eba005a01fc03f00c1009e0c582c3004e1fd462a403380662c5a027cb170cba013c84b402783162b8c013818b164d009e05584b1004d035e0c58b3c804f062c59b82c318e60f040138afb08ea1a741c6830315b210fc06b8e330d310f0623a8b3c8297062c59b40aba89a062c01384750a460b0c0558b3d15f609842ca83c08157009c23a82c318e6148c2b88b3d166e2bec45d80ab0ce6238c2a5886902964f1c58e4475a35631ca239c41d088511be0c5846e88bf062c87b443f967a2cdc1f08b270ce61c5486243f9967e0fe4595441f836243121ebcc6f07e231921e1c18b16150e7e0c58b12873b0e7c7f0410f821e10fa169caf915fa)) (q (ReplayFast.packedGroup 6 0x3484996853111fe017c10d404f809e513202fc57702ae4e7c05782ce809f44ac79f84372241008e240917a8037002c21c4009809e083400c825b072e002410a83b501ae0d2c13e80ad059e0a1402780092872035c1cb83b5041a46bc00c825b0a6a14dc02f91ab04661f12004c717009e083400c825b0036018401180792356002415c802b075e0724040801904b60234038811102ad020608a8081035501e601191ab09620022038c39700e202c4125400980160022011c0610036013c8d7805f0032096c3a2804f076e1d6c106839702ce01e416e802301c901e608a808502ad0186005801b009e08348d7801904b61fd429b805f00c20ae40e9802b0d3a03fca5483af03924ea403c815303da2eb203cc00b04922eb2030d1af0032096c29b84bc80bf075425e402d81c20364783401b8032096c02f800b0036013c8d587f50d3a03fc00c825b0a6e018415c802b041a0e5c0ef808d00f205440b9816f0aa602b494780b101d2110c1ce82d1083600b4128819103a2036420840798036013c106801904b614dc0468061057200ac0ef80788037013c00c825b041a006a055c11500da05cc2a981a28037006c23980818aa64e9a03cc09300160c945d64061a35e12f202fc24d072e05cc0b782f505fd014e89080e11ec5013e38b80d280330064a56804f00a60e4c9f291ab0682082c2148031076a52843e294831d2613bc0b381f102aa4b1405d404f80160064a568d8c80330064a1b804f02123082027c019286e013c00c806100be12cc3ce806500f202043d3818c8103062459f4079a8f219b48ed809d28ea31041bb8b1118de041c2cc84bf095e319428e84f910de219c07a858d18d1017e030804f0f3a0064029805f0966019603280790f5a1e8c663407998ee1e7c63d4065998a33243d38c7880c3013c3ce91fb00a5017e1dc858502ce0e6ca3a87d528f2181439583d90405013e00c9437003212cc027805f00ca017c030804f003231dc6208c7b0f1e23b446e90f9095631a2030c05f009e0064030810d18be331405b8cc880cb062459f8b07016e2cda030c019021a31e202fc04f0032014c27780650b42017c29d9203265a02ac0408189160e2cdc5718061065219cc0bd8079163a120427440818156017c00c80650a764cb404e91fd06ea480c2d0804f00a613bc63b8bdd054e19cc03c84e907de12041fa8c6880f31c443b588e30fca1b4c34f8a492461017e00c8065009e017c03c8189164e22ec47387e7010102ce15782a517f502065838b37055e0d9a03cc019009e019402f87550b421614029816718de12fc2bc88bb11b62c444018c4102ca16641bd854f018a118c38c405f835231e2027c01900f2017c027808103122cdc59f8b27055e0e941f6833115b1020600c807900be013c3b0869d0f8e0c1463b871717ba19cc8d184ab0d31017e2c280b2809f032c03c801909de033459b8b3d055e017c0e582c107c212bc027405f967e0e945938b37235e2c7456c82ab108e12bc4328b1700be0fc404040cd8312032a059d4750a761f1ca2240798032161402984ef00ca02ac059810f0a76480c09f82c102e201e434c80cd17f62ecc654833102f50336066867307d6062456c410f8166043c0c6c189166d043e00c80ab0166019434e87170b0a0abc0c48b270e2a0b040b883e1213503360c48ae2816702ac00c80650b0a014c2778c77016614ec901813f17ba19cc1608171170a01e434c83ea8167006463b80650b0a1a74182871717ba0a9c1608171019a2e1203cd1fd06b24cb408783b90aee02cc03c873f26bd02ae00c8065035200640328c788033002c619800b00a613bc069838d0fea066c00c81bd0d4a03c407f869d0e96097c3ce80f901560674181818d036243220cec0d300a600641da819b071a03c410682328157002c1c08b79174202ac5d8418d80160e045ea8bed17f202ae38a857901550066005818d0ec2034c3fa869d01fe0e3400c83030336052c1328191054206c484d83d51632429a0c6c18d011f002c047418d8032034c9e3800b071a0c0c3fa818d175e2fdc34c8ca701fe1a7420f401980a6034c27794390032113a0cdc05301a606740058761071a00ac15b81e506061fd407f869d278e002c0a5876119d61a6447790c48323002c5d6418b8016315a0bdc2a50cee02a413f94768297002c5fa41138f9e065205bc2af04d102560058b3080a70254a1b8095295a014c05b810983122bea05bc09500a652b461040ab9b4a1db204ac00b1826002c02980ab01a603ec19093e5033a1d8427780950e96097c004810903e20a34689879d016e1bb4598410980160d0415c80930f3a2cc400580c918ae102466140ab8016025402980ab0ec2034c1c6802b28421f1415c84291865034e0058d8c8157042407d8229085102560058053012a02ac3fa8cae8157002c07d8393015606248fe8b228157002c636409580a6025407d822f004e0edc22540958016133402984ef02261d840a5822f004e0edc10680fb068246cc1908a3f015608f405682c90596034c13a80950e4a01a42ff843c8297002c3b084cd077630cc1cb82c7067a3fa436e831d14ca342c1234113821251540a541098016009c8d5821881f7002c61940b78016311c9458bd4811f46ac004405381f6062c029811302122cfc57787a3011e2c9c90180b6811f) (q (ReplayFast.packedGroup 6 0x38ac14580130e221dc2146c34106420e4c945801323660d7c71d428585520a12143c3bd16c50a161568297181504ee0af813a8503039c114c157045109fe036848f02f6108206ec0dd289909f63ce8194822f0a9c156811684f30a840a5427599661c5461e41b38366513205cc00901720642123c4c10ccd08f67c884f51fad08a6099800a841b3dfc7be84f31f0105562ae85b8815b061400540ab81ae002494040898296002603c820d0fea02241c58009003246ac19091c704520d0412d80ad0aaa303c167801f02aa02ac03386dd05964a341434089832a0ae403c8089001108de1c78870846305fc55b422b839a08ac118943701fd08c618282311486013c0c98a9684630664182422b82fe2a5a10dcc37198a1c54658420b8a6a055a104cfbb1f2e50bc13f87631f7103e605180f883ef073c148814a81cb08240bf80e483eb01748e080ec83e708ac058413b8276002a0edccc7106231720d7c1af176506ee0dd8bb883a71af43a581fb151a003c1e6826883a32cfc3cf8b3c83971ca4563413182623c420e2c5cd07f9066e0cd81aa81f703ec5168333032106f618d830f03e60c420ddcba50e2a2dc20d8d0f91176327a0cdc19b0ce630da0d7cc3703622fea0d2c58108ca06920d0c1a1035e2d545cf41af8ce619c45a441a199522d4433b8bb4831b0c84027416b8eb205aa076c61f26c903ae07580ed156d06060c08f710d8a3dda0c0c6bf0d963de20bdc57f2511005e3bd91f1002e0baa0b7c4d1048d05ae3ad80650001046627884f32101043e1c881bb27ad017e02f8c7681eb05fc56140c78b420462054c59d0a6a05d2040d00b01a23f4a009c1cf01460644159814b00260adc159828b018e1fd49e38081015207c2040c0f9010206543ce8e2f02dd031e07a8013056e0acc14581950f3a006c063807081eb004c15b81950f3a0acc1458237041638bc07a93c70731004e15b80e9002601e2086c1cb02fe074a009c2b7032a2d1402583d303ea004c15993d701f228b433993e5064209d474986991d66299496088c31cde083a084cc370336076c0d04107821a05fc0de40d7830205fc087401b803605fc08781b1021902e60a58081836203ea025c1850129004e15b8169056e0654159801307a60c0c03c40138146004c1c48005035e0adc159828b032a1e74083809d19ae012c3fd85c90c1a0204940839904b202fc79380b9018e05ac0878209118619cc1c281f70462438c413853d11c6340c0844081832a1e740d783b5010205ec0c08185043610a49f282ed045e347475988c305121a7c36988b5236e526c35c80d6810302740ca879d076a071410580e5030a063421493e505da08bc68e8eb30462230c4128080838b2d140ca879d1c5e4f940b7c385045e074411885792919041e1c4816f00f1031e140817f030219cc07240a3a35601e2009c38905660adc1da866d0fbe0f6c0b780130f6e1dcc3ba823d038a3044a4a8609000a4a040aa815f040e13f4232846880270ed41c483db0f3a1f7c0b782b3292a00440098c110c1219b400281af056e0a2c13c827d1c4e028c94081550502041c08080c70b4610d43cd87c4850305fc0c080e5014a48841c3427fa8465214a1287fd03ed09f62e48e5284f72cdc59e8671163909a65428673156109961968add0ce62c7a131c3e91635098654583cd155907d615b816987aa0652081c10303ea00440b4425f94fa05fc56c4259822a05fc08341f582063c648f08cfb19c607d4673425186d6001417440c787ce081c063424d808a520a125c19300e10926247856c848f10c48f1887a847b0e54163877307be1f32005c00b07fd03fe00580fe846f002c618423380162122117c00b194d08860058e0a843b002c4fb421b801628ea10cc00b15d5082e0058cbe8413002c55f41f1801632920f2c00b0a490766005852683ab002c29541d380162a6a0e8c00b1939072e0058b04837b002c57b41ab80162f320d4c00b184d068e0058a408343002c616419d8016307a0cdc00b186906360058a548303002c56f417b80162fca0b8c00b146d04fe0058b6e822f002c5a7411580162b5a088c00b175d043e0058a88821b002c549410980162aca083c00b14f503d60058ca281d3002c65e40e580162cca06bc00b17f103368a381ef21b9025e04b90828197068422b40c58b0a471c02740bb8eba1d7c01040a7814e29bc0548a76814f02940538b48813f0d5404f40b780da1082057c00b166a05fc560402d805a02ba03cc00b117101c60058abc80bf2cdc0c08ac2809f034c25980d30956006412d80d3009e01c48d585350b3a16142dc87c700be002410e879d00f2062459e8b1d160e2b8c57d832902f501e663b8bdd18f231a41c280a907ae0fd202fc5850a6a1304996838304420bf2027c0d3096601c432e80092356006412d80d300e2017c29a804f0b3a16142dc87c7022e1e7424c84ab03b206cc05b404f81a612ac069801904b614d42ce85850b72013c37a80710cb9013e06984b301a601c400c825b00be07648d5869d0a6a16742c285b90f3a000400481670f8e1a6410e80b70366125424b848f00f2141c03082bd0166013a05bd32318ca2f8c63f817b193102ce0c481cc815f3cfc06a8ff6810322dc19a407998ee2f745888c6907ae19d483b8177200101c625780d280c302cc19d8c7680bf) (ReplayFast.packedGroup 6 0x37e06f8ffb0556401206fc29705363ffa050c4ed092e0a0a04dc029008a349204bc09702ca037c06c80e1011212cc25584af0cba00cc78180cb1f05025e0b280df01c2022414580ef0832167c25984ab014205c432e8033012e060c7e693f30932055204bc419012e49fc6fa815f017e45ac67e8157040e0ed41a0838b013608540da834b149e14320c1c65d00663bd20b8c4af01110596a1b808882c704547e681559f8e0a5c7e04115822a3efc14c8fc4822b0a6c1558fbc8113045404482a1032103be07781178a7e14dc00c807881df0454077800902aa045c0744155822a03bc03c80df01b2038414580f90ec2055400481f682ab0e343fa83b501e200c48d9815301fe1a7477c8f070dea008c7b58f5109320a647ad40ef8a6a03bc00cc01904b503be08a828b01de054c0aa40ef8966036407081150a760a2c32e80331e0616dc0498f6f06823c3c07786c9093a3da2077cab5186e03bc56141558b6e024a026c04d090249fa0a6d3e50519045608a8137818a498c062824c822b045401340e5859e039414a4135862a060a08ccb7d0e722eea08ac2a903260b2c0628794821b012420280510b9209fa07ac4cf115e214c90581d481cb0efc0c480c50332002a06bcaaf1fa502be256801a813f04540c28170803712cc0098dfd04420a2c15c809f01ea006c12c8233078e02fc15b928101ae02bc14682130eae041c1be822d1046476441e810d07660cfc11b80e5251609dc3ce82d70411006e25982b901ea2214005828d003503d607a84b3002503d625980f500161fd415c828d013e0a2c07c80a301fe09dc0a540f58966012a040c5850101027e25981f081030064a27825a80e70e2ca104029817212bc006c18d01720b7432e800d0102027c15680a90682054c0a680730d3a03d4a1b80bd023200a45648275196603bc82b40bd952e05fc57d402982a6053407a80a907520d04039869d286e0cfc08c83810f3e00a45348ab7153a1ca40b283b10b3622ec1629199017a236c1e583d11dc60d2a08ccb3d02fe2b1a039c57f214613040398136805302a41a0833f029a054c3cf800100521a7408c8c4d01de1c5482b411982a605343cf800100520dfc0b180f501520ea41a0833f064e0eac1628eff164e166c05e8553289e0f2c1e8834b042220f446d84ab036102f60a9814d0f3e0004014859d026a1cc43c484ab11da23740d840298b3a15fc169836f098200a4272409f8102054c0a680b9031a003407a80a90b3a0d04a1b833f064e2eec5b88a7d16fa2ee43cf82c5017a3bfc04f92cf174903d62a480c7092e154c12e409f80da2dc43c384ab053a2e749dc869d0376027c5d240bd8b3a514c12e80f5174902060c680b9001a02a42ce82dd0cba0d04a1b833f029a054c1938c371586317466282c5010202f4a29825d196203d62a98eff0f3a513a05ecc3700da1e1c255829d19524ee434e821b1962027e077833720810206a1b8ac317660d0461b80a90b3a0cfc96782d10a261a7410d8cb107aa13b407782f2801b02e4255818d05ba02e4a1b814d02a6065c00683d107aa1ef418f803304b6197408c806d17d2023421080450b920d34557823d1f9900ce01980bd01e900360a980b9031a0b740cb825b068250dc0a6833f288a032c2bf809f001a071c159831f0ffa1a6432e80810932046410b80bd035d00360cb94450afe1544a1b80cb02aa096c6b7800d01031a740408c371952086c55a82411585069e07a8b368103197405e808104f605fca1681a7156d02f601982ad02fe29f2006c34f001a02dc253400d801a206407b817c813f02e40c6943701960d0405e838b07ba0d8478b809e817b06340a980b905ba065c1a094370196096c32e814d067e1a643fe80bd041a35bc0e3831f0232085c01981af02fe074a05ec7fd0196197403687d108420a8c55780bd035b06b414382a117f50836557827901b2083216ec4b301710b4e2bf8378806700cc56c42d185fe513a165c2cb14b90b3e0c98294859b40f40b68fc08313062453142cb831229d20c6c18d058d0b2627a8f8c858f498c126429d809200f420140b381660c1201ec57f00790a1685b90b3052e42b20aac55502a909e67d48f8b09e63e9a126ca6903262c42125d10922260a5c88e41f3a20e0a6c882418d818a02e20c1c183050a0a745ad4183850a2e0a076c4cb030502f634c8fa11f2a3eb47d581ef034102e604c833f01a5026604c80ed004d02660c8800904f20d0400487fd017201e41a0800902ce0e34a41824d0fea46ac9d38019278e1a7407f85530aa2155c12d8de7017a426c09a8a4f01320f241b940b9868202e2076c15304960efc0c680ed0032471c9f2825b0aa615441468c0f03e50b0e8a4913f052e45120f2c42303c9075621181d4857b108c20942b18846103a157c43328990ab6322944c855710c4a2642a78a425132152c42d28990a6e215944c8533109ca264297884a5132132c4372899046608c8264815702ac13540ed877e013a02ec05d01d909461ae825080eb02ec03a4295961205fc54f4291832606241f28a628037006c12c4143828613cc278906e8233046483e84f723050a3e835814309ea446210ac21507160ed41b94265a0f645bc27a917880ff01fca26426384ca098a146c14b03e2034c03c80f90682471c2b78321013a19dc146879d0126)))) (q (q (ReplayFast.packedGroup 6 0x7f40a090ce831f00a402280e9008e021c06480af059629c409b81b0831703a481d8fbd215643940b682d903d62a741658a7105f204dc177819f22b5000e02280e9010e011c0ba80af09de049c0018115031605cc155816d215608141d183bf0595062e82290b102da081452e801b0065000e8ab916f050a411c7e382d909a2000c3f9887303b1061e89d9141228605bc81a417d8096023208dc11b20f105ee057814a82f305dc0fc865882eb02bc024802908a23492052c65d0a2618a406480a5069105ce0b982970556411a0b9d03d053640ea0b8c0c902e1052e260814a82e302ac123416b840e04942018281007900260fb800882d307cc004405f80be00220a9c717001104be0978008829b082c004408181020022086c10d001100f601e800882974ee40044147832e0022063c0c7001105160bd8008827f069400440a98152002209ed44f001103160628008826f05d4004413382fa0022082c1050011046617180088227428c0044111a86e0022003c007001104267f78008820f52b400440ffa94a002207ed4ab001103ee3f0800881f350c400440f1a88a0022075c271001103a69ab800881c34b840044025804a0022069c549001103262ce8008817716b400440b98a5a0022059c53b001102be29a8008815b167c00440ab8afe0022052c7b90011028e3e08008813f1ef4004409d8b72002204cc5b7001102562da8008811f16c400440898b5e002203fc583001101f62c0800880f301e488394cf1e7101e613282ab1e6901c6664873918bd013e2558008808704f409c8f60808300242b285570abe0dc42b48071000b00249d08005008616dc1b2807907ba0f6c973800100821d6c3ac804f14ae532404c4079a742001402180788083002403e93a1000a010c3ac853b0d3a01fc020815301663422020c0090eb214ec34e80010eb60104541926115e501fe00485b700fa4e84002804306ca0f6c1ee804f02a6532404a407d80124e8400280430b6e1d742ab807d289e14ec02a816b02f2508467f87590d3a1d6c0dd81891dd901f600593a1000a01fc021c0090eb214fc22d85390d3a002c02181391b5e063c032c1cb0455010e3ac869d1a123364075822a800b00249d085b70eba1d6c002853f0a66116c22084b108b211340058043044e4b840328d0d031e07ea032c25b0eb6019403e811880cb04e46d9404385aa1d643ad806501120c2a002c009011e00042db800506ca1d643ad836b05e20274a6485ff07ba02ec316804302e10276004808f00024e842db83650eb21d6c02a816b2942295c04cc07f012b00cc67e408fa5ce0942044cd111d5a3b4c1e28e9880f30024259816a80e316e4257812e80ab12cc004404b895e0022018c461036500ae1d991b527b1009e98d80112755002604a80088027099488940098026002416a8a2f011201e403780590fea46ac047802b01fe1a741db8f3f01321112009c09d004d002607c87610226012c005803100120534038817f002609f407c80e900aa052a009c3410026381c10c4031820e03e43b0809d033a012c0d18009033606ac044827d00de01643fa810911c6209c01882b5076a111405c80ff0d3a3cfa018c00903560e1494581ff006206a204ec195077e028c3e7407b83a22cda037d43701490166a1b8059003228ba02cd43703e21fd48d5806f00f61a7407f853701f613bc055844d0962110422c8345227e09f48a691450c2e062c02c82bd10b647bc9a9800b00fa04fc07e811080f750dc67f819080df01bc03d809d015a002a04ec07d024e50dc04f406fa78e0e3404e800b00fe02bc03780c902e6154c0c392b71a2d01be0579437013a002c03f84b1032a01ec070800b071a059c09d817302660f2c2ab806f1ab50326078800a815f50dc04e800b002602bc12b80c9138a034a04ec4ef286e46ac09380890012025425e822f0d32105c04e807b223e445406a831900b20ac47fa885f23ea482c88581e509a240b204ac01b012902be057816881e301ec070c14701c5034e0a380d5028a3fe2064c147057d02b600c833f262502ae052802b145d0296057801304ae0aec0048a2e8143028429a845301420cfc09b40a181a6028401580788143034c004809d802602bc9e1404f815e0f72018c09d014a47a4038401b896612b405680890036013c004828d02fe01c43fa80f90ec21a7407f8031039e03247fb8d13290500c63fa84b3095a0024146802b01f21d8407f869d071a022425880f100621bd405080992256445c0958f3e809f12cc069401b896612b400d80e1044602ac0f8804e81c312b4259801b015a0384135404f809e29820fbc7bd1ac507ce057937883e34f94517828d0012034a0a1c143051d04c60bf813083ab075409840e5892a3caa02fc29101ca017c3388c7883ab05fc131412f8f3a16d409741d3a3b61a620e3c1c703a60a6c0958f6083a73d641329170838f3d9c8bf82a522e906f60da8f611e9e0aac7b341b5836a45841329164836b533c157917e836339bc1778a650cb506be4c88ecd031304645d4413184c22a3433a8268825304c409c81291e2904c60989018830704e47a7417197722eec3d18b8480ab02940b84043837a0154021417184260a4c11d41659f820a5c7e64155849607cc14c82ab22210386146804e8143126405040df81be3ff48018299200d) (ReplayFast.packedGroup 6 0x6c7b380b3011e026409e804f01763404013811f0c7a00e401184030802089400a85cd01d9009e013801b07de06f401a811f1a0200fc78a8f670132013c02a8497093206047828ca902ee0cdc59280b30252002a01fc08f00ee0294058812700c100d6a6780d50932402a013c04f006a009c7618e8b0c02020a013c03f006a047c247849900ba009c0a28023245e3f4c067900a804f047c02192170932125c3e8802703c6016a02ec055006a19748b2405ba17a402c8c490f12316415402e91c300b500fe01a811f1e9e3d9c6808601009e100420280ab002245cc98d4035823e00d47a78d01007e3dcc0278043836e02b424784dc807f010c01f800f119208a201fc6ff009e340431e811f242e3c8404084cd015647140f1803f1e21020690b8f2100863d84680863d023e008c20184011dee004478885c909a60b7c01f8055055a078c6548c37230e0c841e340438086140c04081290135020602184fb1a02047c09f40438c7a013c3e88f2f1a02047c90b81211e42078c78880ab09be136c05684a11ee615b4782805b093e20340fa8f70806b047c0408043006a013c09080ab09b602c6056848f000900d601a85030251010e040803504ca010c828403584ca18f405880c10fa2111c8778499009e125c804800b242e461400c90b9123a206c40780351116033c11180bf1f9d030613280b11d6a047c06480c10156130412440c180463f3c24c80cf201102c6027809b801602cc0578120810318f408f81b501360294005863d036a0264040907722da015424c849720020b1c0bb80fb01a601ea052c08f01764aec2478005001602cc932409b830640fa01cc03922ca3d3c0959158807302c4a6782991eb1004e009803881230294048809a816b02ac05d84db000902c68ba94c51ecd02960528091224d0296048918f0d92462204dc09b233e1b1c899409b8da21b1489740918122026c35f86cd2269026e04891950d8644b2048c6c10d9e1b2c894401381220a9400940919e6e0a6c79d4005825e15b404e835d000901ae05a83632366040c0d0406181ce026a01bc6ef006d00e688e8f390256444201bc061006e1a6405182c0806f018432e806b013200dc0188091012a19b43ce800102a6029405183d5069e057401780e51d0a3abc1578038814b054c16340618cba01ac04c80370062123c04a80890cda1e7400080b5025e01843b982810cba00c41148077092a13a45664061814a026432e806b006e01e4030803109321f1c0b08134814b024404c865d00d600dc03c806107164f6404b40618d32028c030407980f2442488e82af1e7500de048806b013219b43ce80010216030c30380a5016a00dc34c869701461ddc33480b0806f08a409d860701820f443bb8391284e1f1c1a18313006d0306244932d0c0e0d3405182c6814b1224996813b0cda1e7400083d51bc608e412180b102020292058d387002208a409d80b102d60d0c0e1817081630c24186409b892a0472048c0950122289406081d28123002c46a865d00d602642448031091e1264005808902ce04bc14091ab0d320914058841d04b60a9c071406b868e025404c879d0002024400680cd00d2349400a811b0ace01ac28480e5159a0a7c1a7406b8cba0d1c04c811b019a024404d80e9001a3494023802f00d60a1409881e70ee650a42608699021e0312098c2ef0261046e32e83470132033408d8091001a349402380950706079c177809b01d200bc0358285026302f416f82d90585046e048800d0112102c2478003025e0da41b18f5501890336048800d01320562052c2cb03260292062c069040e0232052c17f15a1021634c8bd9014e04c4107406b82e6413a022c0c5058d00be16381690065000e0018175005202bc0648069243601b4042806b0e0602842a9809d005e029406f90eb20f605dc8a182f7160d00be31e80df005e0114155907502f24392022d07921d2046c0bb81f9159d00be89d82ab2281000e0ba817b005202bc277812702fa021c02280470142000c09b802f019a427c0b790a0826f40cc81b801b055640e2066c0e909de00bc31e818709da03347d990db02da07bc53e40cd8c7a05bc7da80cd02da063a017c02f003644f2017c01b01d2451c2688267156d000e057802902fa056402280e9010e0284023817502f6049c00184ed0a16006c0178137031606440ca819703d629cc53c82f909a2460a0cbd0ed09a22ada0cac19502da13447e641918322064c1d14191840a063e53c8337009e29da0c5c0e9026e062c0749169059a439c17c8a9c831708141d183bf03260b2a09bc18b040a063c1559043026e408a0c7d053204e04de17c81368317416481482f903d604de567817f14e500be074818b005e406c81082ab203d00be09b816d005d062e7cd8f9d05563e6209bd08921160874846402f826e062c856802f215d062e15584d121820be454c4137a16e42ec017c1f905f229ca00dc0550cb9000e0148045010e0284023817502f603240578003005e062c09b90b1203a1344593801b0cb904de06480af005205d40bd8087008a011c0508003005e062c0748191204a07ac0cb818f059629cc16d813705f2412c0cf904c832f065419b817f009e2b520c8c2d9019202bc014817502f6011402380a1000600bc0c58191031e05b47e284d1032b05fc593419183d6)) (q (ReplayFast.packedGroup 6 0x3dc0278a8f0802009a009c055000602cc08b800500320d0419f800d0062000404780bb00260c7c2ed80e101ee034c01281190baa1244027806b00e9004e00180bb011e015408b865d001a0d0405981330026001c07d8109218e08d4302803b06c60084382848f01de0372009c0030132015408b865d001a0cfc1a08019000a02cc0008035252e007401380130186024200ec0350b92173400080030176023c02080550166045c002801906820cfc006803109321084016848f003a040c6b540358002000c05d808f00aa02cc08b800500320d0419f800d0062197401a8027093200dc01c81c8806f00b432e814901b2374a016c69d037600b201ac003022e02cc02140318cba0b940f081df0b9208d40088007080e009a00cc001003100160008019076a000c0598055000a028ca1c94a1009e03aa015c74b035d00160278004805300cc0f68189232d009e34e8063006645dc8b394c51ed5004e3a5869d03b6086c8cb8f7b025645f2002c00301de045c02a800500260264a1c4013817e2abc0154005856619740198699017e075406b4003828e012c002804f000500161838012800700140138003000200640098aaf056635ba013c003000a126403380010032032c9f98162800b001400180010032032c02a8027006a0c8c036815b0fa202dc1a78013000600a40008055011a056410383b327020c74144835704a60aea013c0030002012402884050b9202dc2ad803c800b000c00080190026032c02a825b004e125c24e80310cba00d40248405252e0acc00240318006127424b80010032004c0658027028200c41e980f10156014401ac0df01a2058a018c055002600c434c862f0002006401a83b504de1d2c3a3820303aa047a01ac00100aa4b72018c00100aa0acc96e40278026000400180190052034c01280c701fa002485a8497028202ac03e838b017e009c0288163093a0172013c0bf00aa1a6422882bb0ffa095c0ea820f014e3f4c7e48fc31d363e8a009c04f0026000400180290126096c04f80a3003201548b580bf071647549ec874b012e09b40a191f90246318462f8c5d189207a460240138026000400180290126006402a8031010e011c32e8037049e05645578001000600a4049825b004e058c1d993d906ae3d52018c001000600a4049825b0146006402a804b006e03cc018802727b20d5c01581ad0d120232018c00100322aba015c69903aa3eb2013c0a300aa1a6404f80010e96025c7d88fad03b604b403840138006012400080290126096c04f8a4b003201042288405021a07140658451242e24441278005955e018403493f28007000c19f815e8007000c01380050096025c009400582ae01dc002804f0002012c0b54005804e000c000803100b6022404a804b091e00d43e88059000a057414088c900ee00ac092405b8096009c04980598006009c19f809700f1014e019804da01e03447eb40278096009c24b80d302be000c000801900aa0cfc18f803304be007c67f8f6c804f000402780030062009c055840302be055c008833f02d5009e05688210139000e02a80808003015404081110142012c01380a90002014c0268003081602bc04b81548003000c20580af019202ac00084c106a21032029c04b004e013401480030816015402780af0152032c02d80d101be2f046b791d504e60212026c04f08a20142013c0a9004e0d04029833f012e0134032805922563cec34e929f01aa041424c8ff280b302a4013834100a60cfc04b804d00ca015402c8f3f0d3a4a7c0888105087600ca02cc05500b2017a032c711004e0d04054811300c90136013834101520f5403780f900c602a4013834107aa03e434e806f00a6020c7b580db01aa3f54026900c810701bc041405380a60532032c1cd02fe04440324053804e0cfc0578031068202a427780550a1604440a581330d3a025c02983d50116018c8c0916720ae4664268823100f5022e088808380aa017e025803280a71a74093805f00c640bc029816f2219018e0e680bd02fe072a02fc0792256442488e80f51e75009e057815e803f07ec0bf8b2b04022cfa000c04b009e015405580b301e2020c000818d006e008c3bf810700bd000602a80ab016603c401b877f01061f1c0af8159000200541c180470382009c261835b0116337c03140018166057c0ac806900aa02ac07880370efe020c3e380890f3a000401e84c10986131400f809b09d21c8c045821f00c7018c136409b8ace158c26e8c3e810702cc1a0815f02b201a4046834107120054023802727ae09b2020c35d00810206025865c80c3018404081d71f89020627882c880c33e4c7e884f31f95017606880de80b7102c08a816480730154247804f002a00445668421000a17242e98c0306da1a5a01ac03500723abc1578e8480730994a678e80806b33ec67b82ab19dd009e26080b9015603241c1836f0119002e512800b030a06640888b108047009c08f80350036071c01c80bb011e016c027800b015e02cc01184010806173400a84cb000a124c112405b8272415409590488087013c2004035804e00d400d81c6806b00d47b38055257d00d602780350016015404c8d01004e047c31e8039242e53540948f111e423dcc16f804308d612442498181186e08940838dce8087023c05d856d016a07742e68400806b) (q (ReplayFast.packedGroup 4 0x14001805501320aec049400f813201ca000c0030032000408b800d005d000600080030e96006400f8007000a02cc02a8011002e3b3c766804f011e026424e919b0026464ca13800f0d82069a008c0170002000c3a58019003e001c08b80b300aa3b3c766900f0132466c027807b02ee42040a7803f040e3db42019179298a45a2003c00d003200140018117016600043ac807f0146001c1c783db06c6005c008871f002600bc00a40178006045c00d40158002006401280ff003e1d2c00680a3012603ec294804c80272e6c05680ec8023001c00180b3046a03fc0008003004a1d2c00680a301260e3c07d8019000a045c02a82550066078411f8245002235bc00f805280231d2c5d581891fae036c7b6400d8032001400181170166000402a8341067e197400983d507920f3c15d800d00fe009407d8239002e00cc015400d8682000c0598055000a004c15d83d5022e006419f800d02a200c4000801d0266004494b80330d3a018c32e80212322465c8cc81bf0372076c3608022802302ec04780410d3a19740278401004e123c00880630042072400a8acd0ada00cc76440218cba00a2008c65d009e100434e82230022072401980631ed6459c8cb907f21e6015c85f401d80260f540018055022e1974006833f068200640598001063e) (ReplayFast.packedGroup 1 0x160114003800d0032000c0598055000203f4004869d00c60e2c027869903aa02fc5578fda8003000c000800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34980 : (runProg 6 (evenMask 217) (s34980,get4 s34980 0) p34980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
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
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h79 h80 h84 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3430,Z7132,(R u1 Z3 1)⟩,⟨Z1002,(R (R Z4709 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1759,Z5526,Z1759,Z1759⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z160 8),Z3759,Z7386,(R u8 Z160 8)⟩,⟨Z1196,Z5089,Z1196,Z1196⟩,⟨(R u104 Z1963 104),Z5760,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2760,Z6542,Z2760,Z2760⟩⟩,⟨⟨Z522,Z4082,Z7641,Z522⟩,⟨Z1381,(R Z5248 u79 79),Z1381,Z1381⟩,⟨Z2223,Z6012,Z2223,Z2223⟩,⟨(R u49 Z2907 49),Z6741,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4308 u84 84),Z7820,(R u16 Z780 16)⟩,⟨(R u29 Z1507 29),(R Z5368 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z6166,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3216,Z6894,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7209 u74 74),(R u65 Z27 65)⟩,⟨Z1091,Z4916,Z1091,Z1091⟩,⟨Z1815,(R (R Z5605 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z6424,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z255,Z3813,Z7515,Z255⟩,⟨(R u8 Z1213 8),Z5143,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u103 Z2016 103),Z5800,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2789,Z6580,Z2789,Z2789⟩⟩,⟨⟨Z562,Z4156,Z7670,Z562⟩,⟨Z1410,(R Z5292 u79 79),Z1410,Z1410⟩,⟨Z2251,Z6050,Z2251,Z2251⟩,⟨Z2991,Z6801,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4358 u60 60) u124 124),Z7846,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5398 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R Z6210 u74 74),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3267,Z6959,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3596,(R Z7254 u74 74),(R u1 Z44 1)⟩,⟨Z1135,Z4986,Z1135,Z1135⟩,⟨(R u104 Z1849 104),(R (R Z5660 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2640,Z6456,Z2640,Z2640⟩⟩,⟨⟨Z298,Z3847,Z7555,Z298⟩,⟨(R (R Z1253 u72 72) u84 84),Z5186,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2842,Z6654,Z2842,Z2842⟩⟩,⟨⟨Z580,(R Z4210 u79 79),Z7698,Z580⟩,⟨Z1451,(R Z5312 u79 79),Z1451,Z1451⟩,⟨(R Z2289 u124 124),Z6086,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3042,Z6828,Z3042,Z3042⟩⟩,⟨⟨Z929,Z4510,Z929,Z929⟩,⟨(R u16 Z1623 16),Z5422,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2493 49),Z6248,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3306,Z6995,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3649,Z7313,(R u1 Z102 1)⟩,⟨Z1167,(R Z5062 u79 79),Z1167,Z1167⟩,⟨Z1868,(R (R Z5706 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2681,Z6496,Z2681,Z2681⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3876,Z7583,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1330,(R Z5218 u79 79),Z1330,Z1330⟩,⟨Z2179,Z5976,Z2179,Z2179⟩,⟨(R u104 Z2872 104),Z6688,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z618,(R Z4274 u84 84),Z7749,Z618⟩,⟨(R u93 Z1490 93),(R Z5336 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6124,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6864,Z3158,Z3158⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4610 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1658 u80 80),Z5466,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2518 113),Z6292,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3327,Z7066,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3464,Z7153,(R u1 Z11 1)⟩,⟨Z1006,Z4716,Z1006,Z1006⟩,⟨Z1763,Z5537,Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6396,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3767,Z7491,(R (R Z188 u72 72) u84 84)⟩,⟨Z1200,Z5097,Z1200,Z1200⟩,⟨Z1968,Z5772,Z1968,Z1968⟩,⟨Z2773,Z6550,Z2773,Z2773⟩⟩,⟨⟨Z533,(R (R Z4110 u60 60) u124 124),Z7646,Z533⟩,⟨Z1389,(R Z5259 u79 79),Z1389,Z1389⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨(R u113 Z2933 113),(R Z6748 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4314,Z7833,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1527 93),(R Z5372 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),(R Z6178 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3234,(R Z6914 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7221 u74 74),(R u65 Z31 65)⟩,⟨Z1111,(R (R Z4921 u79 79) u84 84),Z1111,Z1111⟩,⟨Z1822,Z5621,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3818,Z7521,(R u8 Z263 8)⟩,⟨(R u8 Z1218 8),(R (R Z5154 u60 60) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5811 u60 60) u124 124),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2815,Z6592,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z566 16),Z4170,Z7674,(R u16 Z566 16)⟩,⟨Z1414,(R Z5296 u79 79),Z1414,Z1414⟩,⟨(R Z2266 u60 60),Z6058,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2995 u124 124),Z6807,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4378,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z6218 u74 74),Z2435,Z2435⟩,⟨Z3274,Z6975,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7260 u74 74),(R u65 Z65 65)⟩,⟨Z1140,Z5014,Z1140,Z1140⟩,⟨Z1853,(R (R Z5677 u60 60) u124 124),Z1853,Z1853⟩,⟨(R Z2650 u60 60),Z6468,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u8 Z308 8),Z3852,Z7564,(R u8 Z308 8)⟩,⟨(R u93 Z1286 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2849,Z6662,Z2849,Z2849⟩⟩,⟨⟨(R u16 Z584 16),(R Z4234 u79 79),Z7715,(R u16 Z584 16)⟩,⟨(R u29 Z1468 29),(R Z5318 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),Z6094,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3047 u124 124),Z6839,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4544 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1637,Z5434,Z1637,Z1637⟩,⟨(R u113 Z2506 113),Z6260,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3313 u124 124),Z7004,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,Z7332,(R u65 Z116 65)⟩,⟨Z1172,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1172,Z1172⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5722 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),Z6508,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z455 u74 74),Z3880,Z7598,(R Z455 u74 74)⟩,⟨(R Z1354 u74 74),(R Z5224 u79 79),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R Z2186 u74 74),Z5984,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z2877,Z6696,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4293 u84 84),Z7757,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5340 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),Z6136,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3179,Z6870,Z3179,Z3179⟩⟩,⟨⟨Z990,Z4652,Z990,Z990⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6356,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,Z7095,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7165,(R u65 Z19 65)⟩,⟨Z1042,(R (R Z4726 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1788 u39 39),Z5577,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z6404,Z2575,Z2575⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3793,Z7498,(R (R Z192 u72 72) u84 84)⟩,⟨(R u8 Z1204 8),Z5120,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5780 u60 60) u124 124),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2779,Z6560,Z2779,Z2779⟩⟩,⟨⟨Z542,(R Z4128 u84 84),Z7653,Z542⟩,⟨Z1395,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1395,Z1395⟩,⟨Z2238,Z6028,Z2238,Z2238⟩,⟨Z2946,(R Z6759 u74 74),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z790 16),Z4330,Z7837,(R u16 Z790 16)⟩,⟨(R u93 Z1531 93),(R Z5378 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),(R Z6186 u74 74),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3245,Z6926,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R Z7237 u74 74),(R u1 Z36 1)⟩,⟨Z1118,(R (R (R Z4934 u60 60) u79 79) u124 124),Z1118,Z1118⟩,⟨Z1832,Z5643,Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3824,Z7532,Z290⟩,⟨Z1223,Z5163,Z1223,Z1223⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5847 u60 60) u124 124),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u103 Z2823 103),Z6632,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u16 Z570 16),Z4182,Z7680,(R u16 Z570 16)⟩,⟨Z1424,(R (R (R Z5304 u60 60) u79 79) u124 124),Z1424,Z1424⟩,⟨Z2272,Z6066,Z2272,Z2272⟩,⟨Z2999,Z6815,Z2999,Z2999⟩⟩,⟨⟨Z894,Z4414,Z894,Z894⟩,⟨(R u29 Z1569 29),(R Z5411 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u104 Z2472 104),(R Z6226 u74 74),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3284,Z6980,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7273 u74 74),Z88⟩,⟨Z1145,Z5036,Z1145,Z1145⟩,⟨(R u104 Z1857 104),(R (R Z5695 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2654 u60 60),Z6476,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3856,Z7572,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1299 93),(R (R Z5197 u79 79) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z2858,Z6670,Z2858,Z2858⟩⟩,⟨⟨Z601,(R Z4246 u79 79),Z7726,Z601⟩,⟨(R u29 Z1477 29),(R Z5323 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6102 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z6845,Z3051,Z3051⟩⟩,⟨⟨Z958,Z4568,Z958,Z958⟩,⟨Z1645,(R (R Z5440 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2510 113),Z6272,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,Z7020,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7342,(R u65 Z126 65)⟩,⟨Z1179,(R Z5075 u84 84),Z1179,Z1179⟩,⟨Z1943,(R (R Z5740 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2748,Z6516,Z2748,Z2748⟩⟩,⟨⟨Z480,Z3885,Z7618,Z480⟩,⟨(R Z1358 u74 74),(R Z5233 u79 79),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2197,Z5992,Z2197,Z2197⟩,⟨Z2881,Z6708,Z2881,Z2881⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4299 u84 84),Z7777,(R (R Z719 u74 74) u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6148,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,Z6874,Z3183,Z3183⟩⟩,⟨⟨Z994,Z4680,Z994,Z994⟩,⟨Z1723,(R (R Z5496 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z6366,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3412,Z7111,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7183 u74 74),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),Z4906,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,(R (R Z5581 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z6412,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,Z7507,(R u65 Z226 65)⟩,⟨(R u8 Z1209 8),Z5131,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5786 u60 60) u124 124),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2784,Z6568,Z2784,Z2784⟩⟩,⟨⟨Z558,Z4146,Z7658,Z558⟩,⟨Z1406,(R Z5280 u79 79),Z1406,Z1406⟩,⟨Z2242,(R Z6036 u74 74),Z2242,Z2242⟩,⟨(R Z2969 u60 60),Z6794,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4350,Z7841,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1535 93),(R Z5383 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z6194 u74 74),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3261,Z6949,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R Z7242 u74 74),(R u1 Z40 1)⟩,⟨Z1125,(R (R (R Z4949 u60 60) u84 84) u124 124),Z1125,Z1125⟩,⟨(R Z1844 u40 40),Z5648,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2617 113),Z6448,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3829,Z7547,(R Z294 u72 72)⟩,⟨Z1242,(R (R Z5180 u60 60) u124 124),Z1242,Z1242⟩,⟨(R u104 Z2070 104),(R (R Z5857 u60 60) u124 124),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u103 Z2833 103),Z6640,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4192 u79 79) u84 84),Z7687,(R u16 Z576 16)⟩,⟨(R Z1439 u60 60),(R Z5308 u79 79),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2279,Z6078,Z2279,Z2279⟩,⟨Z3018,Z6822,Z3018,Z3018⟩⟩,⟨⟨Z908,Z4450,Z908,Z908⟩,⟨(R u93 Z1590 93),(R (R (R Z5415 u60 60) u84 84) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2484 u80 80),Z6238,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3298,Z6989,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R Z7281 u74 74),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z5054 u60 60) u124 124),Z1154,Z1154⟩,⟨(R u104 Z1861 104),Z5700,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2677 u84 84),Z6486,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3868,Z7577,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1321,(R (R (R (R Z5205 u60 60) u79 79) u84 84) u124 124),Z1321,Z1321⟩,⟨Z2159,(R Z5964 u74 74),Z2159,Z2159⟩,⟨Z2868,Z6678,Z2868,Z2868⟩⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R Z4258 u84 84),Z7736,(R (R Z614 u74 74) u80 80)⟩,⟨(R u93 Z1486 93),(R Z5328 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z6116,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6851,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z4584,Z979,Z979⟩,⟨Z1654,Z5459,Z1654,Z1654⟩,⟨(R u113 Z2514 113),Z6282,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3323,Z7027,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3732,Z7363,(R u65 Z130 65)⟩,⟨Z1184,(R Z5081 u84 84),Z1184,Z1184⟩,⟨(R Z1950 u40 40),(R (R Z5750 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2755,Z6528,Z2755,Z2755⟩⟩,⟨⟨Z485,Z4050,Z7625,Z485⟩,⟨Z1369,(R Z5243 u79 79),Z1369,Z1369⟩,⟨Z2212,Z6004,Z2212,Z2212⟩,⟨(R u104 Z2885 104),Z6728,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨Z741,(R (R (R Z4303 u60 60) u84 84) u124 124),Z7785,Z741⟩,⟨(R u29 Z1502 29),(R Z5358 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2335 45),Z6156,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3206,Z6880,Z3206,Z3206⟩⟩,⟨⟨Z998,(R (R Z4698 u60 60) u124 124),Z998,Z998⟩,⟨Z1736,Z5502,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6378,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3420,Z7121,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,Z7138,(R u1 Z5 1)⟩,⟨Z1003,(R (R Z4710 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1760,Z5527,Z1760,Z1760⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z165,Z3762,Z7390,Z165⟩,⟨Z1197,Z5092,Z1197,Z1197⟩,⟨(R u104 Z1965 104),Z5768,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2762,Z6544,Z2762,Z2762⟩⟩,⟨⟨Z524,Z4084,Z7642,Z524⟩,⟨Z1382,(R Z5252 u79 79),Z1382,Z1382⟩,⟨Z2224,Z6014,Z2224,Z2224⟩,⟨(R u113 Z2921 113),Z6742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4309 u84 84),Z7821,(R u16 Z781 16)⟩,⟨(R u29 Z1508 29),(R Z5369 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6168,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3228,Z6895,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7217 u74 74),(R u65 Z28 65)⟩,⟨Z1095,Z4917,Z1095,Z1095⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z257,Z3814,Z7516,Z257⟩,⟨Z1214,(R (R Z5145 u60 60) u124 124),Z1214,Z1214⟩,⟨(R u103 Z2021 103),Z5807,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2796,Z6582,Z2796,Z2796⟩⟩,⟨⟨(R Z563 u79 79),Z4164,Z7671,(R Z563 u79 79)⟩,⟨Z1411,(R Z5293 u79 79),Z1411,Z1411⟩,⟨Z2253,Z6052,Z2253,Z2253⟩,⟨Z2992,Z6803,Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4360 u60 60) u124 124),Z7847,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5399 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6212 u74 74),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3268,Z6966,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7255 u74 74),(R u1 Z45 1)⟩,⟨Z1136,(R (R Z4988 u60 60) u124 124),Z1136,Z1136⟩,⟨(R u104 Z1850 104),Z5666,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2644,Z6458,Z2644,Z2644⟩⟩,⟨⟨(R Z299 u72 72),Z3848,Z7556,(R Z299 u72 72)⟩,⟨Z1254,(R (R Z5187 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2844,Z6656,Z2844,Z2844⟩⟩,⟨⟨Z581,(R Z4212 u79 79),Z7699,Z581⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5313 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),Z6088,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3043,Z6832,Z3043,Z3043⟩⟩,⟨⟨(R Z930 u84 84),Z4534,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1624,Z5426,Z1624,Z1624⟩,⟨(R u49 Z2496 49),Z6252,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3310,Z6996,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,Z7318,(R u1 Z103 1)⟩,⟨Z1169,(R Z5064 u79 79),Z1169,Z1169⟩,⟨Z1871,Z5713,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z6498,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,Z7587,(R u1 Z408 1)⟩,⟨Z1335,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1335,Z1335⟩,⟨Z2183,Z5978,Z2183,Z2183⟩,⟨Z2873,Z6690,Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4276 u84 84),Z7753,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),(R (R (R Z5337 u60 60) u84 84) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3169,Z6866,Z3169,Z3169⟩⟩,⟨⟨(R Z985 u84 84),Z4614,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,Z7082,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,Z7158,(R u1 Z15 1)⟩,⟨Z1007,Z4720,Z1007,Z1007⟩,⟨Z1765,Z5538,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6398,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3769,Z7494,(R Z189 u72 72)⟩,⟨Z1201,Z5098,Z1201,Z1201⟩,⟨Z1969,Z5775,Z1969,Z1969⟩,⟨Z2775,Z6552,Z2775,Z2775⟩⟩,⟨⟨Z534,(R Z4122 u79 79),Z7647,Z534⟩,⟨Z1391,(R Z5261 u79 79),Z1391,Z1391⟩,⟨Z2235,Z6022,Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6753 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4315,Z7834,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1528 93),(R Z5375 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R Z6180 u74 74),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3235,Z6920,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7224 u74 74),(R u65 Z32 65)⟩,⟨Z1114,(R Z4922 u79 79),Z1114,Z1114⟩,⟨Z1826,Z5623,Z1826,Z1826⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3820,Z7522,Z267⟩,⟨Z1219,Z5158,Z1219,Z1219⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5840 u60 60) u124 124),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u103 Z2819 103),Z6596,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z567,Z4172,Z7675,Z567⟩,⟨Z1415,(R (R (R Z5300 u60 60) u79 79) u124 124),Z1415,Z1415⟩,⟨(R Z2268 u60 60),Z6060,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z2996 u124 124),Z6811,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4402,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5408 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u40 40),(R Z6220 u74 74),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3278,Z6976,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R Z7262 u74 74),(R u65 Z67 65)⟩,⟨Z1142,Z5015,Z1142,Z1142⟩,⟨Z1854,Z5688,Z1854,Z1854⟩,⟨Z2651,Z6470,Z2651,Z2651⟩⟩,⟨⟨(R u103 Z345 103),Z3853,Z7565,(R u103 Z345 103)⟩,⟨(R u93 Z1287 93),(R (R Z5193 u79 79) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5874,Z2133,Z2133⟩,⟨Z2851,Z6664,Z2851,Z2851⟩⟩,⟨⟨Z585,(R Z4236 u79 79),Z7718,Z585⟩,⟨(R u29 Z1470 29),(R Z5320 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2303 45),Z6096,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3048 u124 124),Z6841,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z934,Z4556,Z934,Z934⟩,⟨Z1639,Z5436,Z1639,Z1639⟩,⟨(R u113 Z2507 113),Z6266,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3314,Z7007,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,Z7334,(R u65 Z117 65)⟩,⟨Z1173,(R Z5071 u79 79),Z1173,Z1173⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5724,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,Z6510,Z2731,Z2731⟩⟩,⟨⟨Z471,Z3881,Z7599,Z471⟩,⟨Z1355,(R Z5230 u79 79),Z1355,Z1355⟩,⟨(R Z2187 u74 74),Z5986,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u104 Z2878 104),Z6700,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4294 u84 84),Z7761,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5342 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6142,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3180,Z6871,Z3180,Z3180⟩⟩,⟨⟨Z991,(R (R Z4662 u60 60) u124 124),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5478 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6358,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7101,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7169,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),(R (R Z4728 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R (R Z5578 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6406,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3794,Z7500,(R (R Z193 u72 72) u84 84)⟩,⟨Z1205,Z5122,Z1205,Z1205⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5783 u60 60) u124 124),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2781,Z6562,Z2781,Z2781⟩⟩,⟨⟨Z546,Z4130,Z7654,Z546⟩,⟨Z1396,(R Z5266 u79 79),Z1396,Z1396⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨Z2952,Z6772,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4334,Z7838,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1532 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),(R Z6188 u74 74),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3258,Z6930,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7238 u74 74),(R u1 Z37 1)⟩,⟨Z1119,(R Z4942 u84 84),Z1119,Z1119⟩,⟨Z1833,(R (R Z5644 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6442,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z3825,Z7533,Z291⟩,⟨Z1229,Z5173,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5851 u60 60) u124 124),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u103 Z2827 103),Z6634,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u16 Z572 16),Z4184,Z7681,(R u16 Z572 16)⟩,⟨Z1427,(R Z5305 u79 79),Z1427,Z1427⟩,⟨Z2273,Z6068,Z2273,Z2273⟩,⟨Z3011,Z6818,Z3011,Z3011⟩⟩,⟨⟨Z905,Z4418,Z905,Z905⟩,⟨(R u93 Z1580 93),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2473,(R Z6228 u74 74),Z2473,Z2473⟩,⟨Z3292,Z6982,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R Z7276 u74 74),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5048 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨Z2660,Z6478,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z356 8),Z3857,Z7573,(R u8 Z356 8)⟩,⟨Z1304,(R (R Z5198 u79 79) u84 84),Z1304,Z1304⟩,⟨Z2152,Z5958,Z2152,Z2152⟩,⟨(R Z2864 u40 40),Z6672,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z611,(R Z4248 u79 79),Z7729,Z611⟩,⟨(R u29 Z1483 29),(R (R (R Z5324 u60 60) u84 84) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6106,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z6847,Z3105,Z3105⟩⟩,⟨⟨Z959,Z4576,Z959,Z959⟩,⟨Z1647,Z5441,Z1647,Z1647⟩,⟨(R u113 Z2511 113),Z6274,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,Z7022,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,Z7346,(R u65 Z127 65)⟩,⟨Z1180,(R Z5076 u84 84),Z1180,Z1180⟩,⟨(R Z1945 u40 40),Z5743,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2749,Z6518,Z2749,Z2749⟩⟩,⟨⟨Z481,Z3886,Z7620,Z481⟩,⟨(R Z1359 u74 74),(R Z5236 u79 79),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨(R u104 Z2882 104),Z6712,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4300 u84 84),Z7781,(R (R Z720 u74 74) u80 80)⟩,⟨(R u93 Z1499 93),(R Z5352 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),Z6150,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,Z6875,Z3195,Z3195⟩⟩,⟨⟨Z995,(R (R Z4682 u60 60) u124 124),Z995,Z995⟩,⟨Z1733,Z5499,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z6368,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3413,Z7112,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7205 u74 74),(R u65 Z24 65)⟩,⟨(R u93 Z1082 93),Z4910,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),Z6414,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,Z7509,(R u65 Z232 65)⟩,⟨Z1210,Z5133,Z1210,Z1210⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5787 u60 60) u124 124),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2785,Z6574,Z2785,Z2785⟩⟩,⟨⟨(R Z559 u79 79),Z4148,Z7659,(R Z559 u79 79)⟩,⟨Z1407,(R Z5281 u79 79),Z1407,Z1407⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R Z2970 u60 60),Z6795,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4352,Z7842,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1536 93),(R Z5385 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),(R Z6196 u74 74),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3263,Z6952,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R Z7248 u74 74),(R u1 Z41 1)⟩,⟨Z1132,Z4961,Z1132,Z1132⟩,⟨(R u104 Z1845 104),(R (R Z5650 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2626,Z6450,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z3830,Z7550,(R Z295 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5183,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u104 Z2073 104),(R (R Z5861 u60 60) u124 124),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2835,Z6644,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z577 16),(R Z4194 u79 79),Z7688,(R u16 Z577 16)⟩,⟨Z1440,(R Z5309 u79 79),Z1440,Z1440⟩,⟨Z2281,Z6080,Z2281,Z2281⟩,⟨(R Z3020 u60 60),Z6823,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z926,(R (R Z4458 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1592 93),(R (R (R Z5416 u60 60) u84 84) u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6242,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,Z6991,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3644,(R Z7285 u74 74),(R u1 Z99 1)⟩,⟨Z1155,(R (R Z5055 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u104 Z1862 104),Z5701,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6488,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3873,Z7578,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1322,(R Z5208 u79 79),Z1322,Z1322⟩,⟨Z2164,Z5966,Z2164,Z2164⟩,⟨(R u104 Z2869 104),Z6680,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z615 u74 74),(R Z4260 u84 84),Z7739,(R Z615 u74 74)⟩,⟨(R u93 Z1487 93),(R Z5329 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6853,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z980,Z4588,Z980,Z980⟩,⟨(R Z1655 u80 80),Z5460,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6284,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,Z7028,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z7364,Z141⟩,⟨Z1186,(R Z5083 u84 84),Z1186,Z1186⟩,⟨Z1956,(R (R Z5751 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2756,Z6532,Z2756,Z2756⟩⟩,⟨⟨Z512,Z4052,Z7629,Z512⟩,⟨Z1370,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1370,Z1370⟩,⟨Z2217,Z6006,Z2217,Z2217⟩,⟨(R u104 Z2886 104),Z6734,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨Z750,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7789,Z750⟩,⟨(R u29 Z1504 29),(R Z5359 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2337 45),Z6158,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3207,Z6881,Z3207,Z3207⟩⟩,⟨⟨Z999,(R (R Z4700 u60 60) u124 124),Z999,Z999⟩,⟨Z1737,(R (R Z5503 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z6380,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3422,Z7128,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3462,Z7139,(R u1 Z9 1)⟩,⟨Z1004,(R (R Z4712 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1761,(R (R Z5529 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3763,Z7489,Z176⟩,⟨Z1198,Z5093,Z1198,Z1198⟩,⟨(R u104 Z1966 104),Z5770,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2764,Z6546,Z2764,Z2764⟩⟩,⟨⟨Z525,Z4094,Z7643,Z525⟩,⟨Z1386,(R Z5253 u79 79),Z1386,Z1386⟩,⟨Z2225,Z6016,Z2225,Z2225⟩,⟨(R u113 Z2927 113),Z6743,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4310 u84 84),Z7823,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1509 29),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),(R Z6170 u74 74),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3229,Z6896,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7218 u74 74),(R u65 Z29 65)⟩,⟨Z1107,(R (R Z4918 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1820,(R (R Z5614 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3816,Z7517,(R u8 Z261 8)⟩,⟨(R u8 Z1215 8),Z5147,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u103 Z2022 103),(R (R Z5808 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2809,Z6584,Z2809,Z2809⟩⟩,⟨⟨(R Z564 u79 79),Z4165,Z7672,(R Z564 u79 79)⟩,⟨Z1412,(R Z5294 u79 79),Z1412,Z1412⟩,⟨Z2264,Z6054,Z2264,Z2264⟩,⟨(R Z2993 u124 124),Z6805,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4364,Z7848,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6214 u74 74),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3272,Z6971,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R Z7258 u74 74),(R u65 Z62 65)⟩,⟨Z1137,Z5007,Z1137,Z1137⟩,⟨(R u104 Z1851 104),(R (R Z5669 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2647,Z6460,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3849,Z7558,Z300⟩,⟨(R u29 Z1255 29),Z5188,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2845,Z6658,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z582 16),(R Z4214 u79 79),Z7702,(R u16 Z582 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5314 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),Z6090,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3044,Z6833,Z3044,Z3044⟩⟩,⟨⟨(R Z931 u84 84),Z4536,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u16 Z1625 16),Z5427,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2502 49),Z6254,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3311 u124 124),Z7002,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,Z7320,(R u1 Z104 1)⟩,⟨Z1170,(R Z5068 u79 79),Z1170,Z1170⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5714 u60 60) u124 124),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2708 113),Z6500,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,Z7588,(R u65 Z446 65)⟩,⟨Z1344,(R Z5220 u79 79),Z1344,Z1344⟩,⟨(R Z2184 u74 74),Z5980,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u104 Z2874 104),Z6692,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4280 u84 84),Z7754,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),(R Z5338 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3175,Z6868,Z3175,Z3175⟩⟩,⟨⟨(R Z986 u84 84),Z4616,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5472,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3335,Z7083,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7160,(R u1 Z16 1)⟩,⟨Z1008,(R (R Z4722 u60 60) u124 124),Z1008,Z1008⟩,⟨(R Z1786 u39 39),(R (R Z5539 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6400,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3773,Z7495,(R (R Z190 u72 72) u84 84)⟩,⟨Z1202,(R (R Z5099 u60 60) u124 124),Z1202,Z1202⟩,⟨Z1975,(R (R Z5776 u60 60) u124 124),Z1975,Z1975⟩,⟨Z2776,Z6554,Z2776,Z2776⟩⟩,⟨⟨Z536,(R Z4124 u79 79),Z7649,Z536⟩,⟨Z1392,(R Z5263 u79 79),Z1392,Z1392⟩,⟨Z2236,Z6024,Z2236,Z2236⟩,⟨(R u113 Z2939 113),(R Z6757 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4316,Z7835,(R u16 Z787 16)⟩,⟨(R u93 Z1529 93),(R Z5376 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),(R Z6182 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z6923,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R Z7233 u74 74),(R u65 Z34 65)⟩,⟨Z1116,(R Z4926 u79 79),Z1116,Z1116⟩,⟨Z1827,Z5633,Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z281,Z3821,Z7525,Z281⟩,⟨(R u8 Z1220 8),Z5161,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5842,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u103 Z2821 103),Z6600,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z568,Z4174,Z7677,Z568⟩,⟨Z1416,(R Z5301 u79 79),Z1416,Z1416⟩,⟨Z2269,Z6062,Z2269,Z2269⟩,⟨Z2997,Z6812,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4406,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2466 104),(R Z6222 u74 74),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3279,Z6977,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7263 u74 74),(R u65 Z68 65)⟩,⟨Z1143,Z5023,Z1143,Z1143⟩,⟨(R u104 Z1855 104),(R (R Z5690 u60 60) u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2652 u60 60),Z6472,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3854,Z7567,(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 Z1292 93),(R (R Z5194 u79 79) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z5930,Z2136,Z2136⟩,⟨Z2853,Z6666,Z2853,Z2853⟩⟩,⟨⟨Z599,(R (R (R Z4242 u60 60) u79 79) u124 124),Z7720,Z599⟩,⟨(R u29 Z1473 29),(R Z5321 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6098,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3049 u124 124),Z6842,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z936,Z4564,Z936,Z936⟩,⟨Z1641,Z5438,Z1641,Z1641⟩,⟨(R u113 Z2508 113),Z6268,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3315 u124 124),Z7016,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,Z7336,(R u65 Z118 65)⟩,⟨Z1175,(R Z5072 u79 79),Z1175,Z1175⟩,⟨(R u109 Z1917 109),Z5733,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z6512,Z2734,Z2734⟩⟩,⟨⟨Z475,Z3882,Z7612,Z475⟩,⟨(R Z1356 u74 74),(R Z5231 u79 79),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2188 u74 74),Z5988,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z2879,Z6704,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z682 16),(R Z4297 u84 84),Z7762,(R u16 Z682 16)⟩,⟨(R u93 Z1496 93),(R Z5345 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6144,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3181,Z6872,Z3181,Z3181⟩⟩,⟨⟨Z992,(R (R Z4664 u60 60) u124 124),Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5489,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6360,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z7106,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7170,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4732,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),Z5579,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,Z7501,(R u1 Z195 1)⟩,⟨Z1206,Z5123,Z1206,Z1206⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5784,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2782,Z6564,Z2782,Z2782⟩⟩,⟨⟨Z547,Z4132,Z7655,Z547⟩,⟨Z1401,(R Z5267 u79 79),Z1401,Z1401⟩,⟨Z2240,Z6032,Z2240,Z2240⟩,⟨Z2965,Z6774,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4336,Z7839,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1533 93),(R Z5380 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),(R Z6190 u74 74),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,Z6947,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R Z7239 u74 74),(R u1 Z38 1)⟩,⟨Z1121,(R Z4945 u84 84),Z1121,Z1121⟩,⟨Z1834,Z5645,Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,Z3826,Z7537,Z292⟩,⟨Z1231,Z5174,Z1231,Z1231⟩,⟨(R u104 Z2067 104),Z5852,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u103 Z2830 103),Z6636,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z573,Z4186,Z7684,Z573⟩,⟨(R Z1436 u60 60),(R Z5306 u79 79),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2275,Z6074,Z2275,Z2275⟩,⟨Z3012,Z6819,Z3012,Z3012⟩⟩,⟨⟨Z906,Z4442,Z906,Z906⟩,⟨(R u93 Z1581 93),(R Z5413 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2475 104),(R Z6230 u74 74),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3293,Z6985,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3639,(R Z7278 u74 74),(R u1 Z90 1)⟩,⟨Z1147,Z5049,Z1147,Z1147⟩,⟨Z1859,Z5698,Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z6480,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3861,Z7575,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1307,(R (R Z5199 u79 79) u84 84),Z1307,Z1307⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R Z2866 u40 40),Z6674,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4250 u79 79),Z7734,(R (R Z612 u74 74) u80 80)⟩,⟨(R u93 Z1484 93),(R Z5325 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6108,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6849,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z960,(R (R Z4578 u60 60) u124 124),Z960,Z960⟩,⟨Z1650,Z5449,Z1650,Z1650⟩,⟨(R u113 Z2512 113),Z6276,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z7024,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7353,(R u65 Z128 65)⟩,⟨Z1181,(R Z5077 u84 84),Z1181,Z1181⟩,⟨(R Z1947 u40 40),(R (R Z5744 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2750,Z6520,Z2750,Z2750⟩⟩,⟨⟨Z482,Z3935,Z7622,Z482⟩,⟨Z1360,(R Z5240 u79 79),Z1360,Z1360⟩,⟨Z2199,Z5996,Z2199,Z2199⟩,⟨(R u104 Z2883 104),Z6725,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4301 u60 60) u84 84) u124 124),Z7782,(R Z721 u80 80)⟩,⟨Z1500,(R Z5353 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6152,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3198,Z6876,Z3198,Z3198⟩⟩,⟨⟨Z996,(R (R Z4684 u60 60) u124 124),Z996,Z996⟩,⟨Z1734,(R (R Z5500 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z6374,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3417,Z7113,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R Z7206 u74 74),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),Z4914,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),(R (R Z5595 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3810,Z7511,Z247⟩,⟨(R u8 Z1211 8),(R (R Z5135 u60 60) u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5797,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2786,Z6576,Z2786,Z2786⟩⟩,⟨⟨(R Z560 u79 79),Z4150,Z7667,(R Z560 u79 79)⟩,⟨Z1408,(R (R (R Z5282 u60 60) u79 79) u124 124),Z1408,Z1408⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨(R Z2972 u60 60),Z6799,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4354,Z7844,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1553,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2409 109),(R Z6200 u74 74),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3264,Z6953,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7251 u74 74),(R u1 Z42 1)⟩,⟨Z1133,(R (R Z4963 u60 60) u124 124),Z1133,Z1133⟩,⟨Z1847,(R (R Z5651 u60 60) u124 124),Z1847,Z1847⟩,⟨Z2628,Z6452,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z3842,Z7552,(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),(R (R Z5184 u60 60) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z5863 u60 60) u124 124),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2840,Z6648,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z578 16),(R Z4198 u79 79),Z7691,(R u16 Z578 16)⟩,⟨Z1442,(R (R (R Z5310 u60 60) u79 79) u124 124),Z1442,Z1442⟩,⟨Z2283,Z6082,Z2283,Z2283⟩,⟨(R Z3023 u60 60),Z6824,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z927,(R (R Z4460 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1594 93),(R Z5417 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2491 49),Z6244,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3300,Z6992,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3645,(R Z7291 u74 74),(R u1 Z100 1)⟩,⟨Z1158,(R (R Z5057 u79 79) u84 84),Z1158,Z1158⟩,⟨(R u104 Z1863 104),(R (R Z5702 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6492,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z365 8),Z3874,Z7581,(R u8 Z365 8)⟩,⟨Z1323,(R Z5213 u79 79),Z1323,Z1323⟩,⟨Z2170,Z5968,Z2170,Z2170⟩,⟨Z2870,Z6682,Z2870,Z2870⟩⟩,⟨⟨(R Z616 u80 80),(R Z4272 u84 84),Z7740,(R Z616 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5330 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6120,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6855,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z982,Z4606,Z982,Z982⟩,⟨(R Z1656 u80 80),(R (R Z5461 u60 60) u124 124),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2516 113),Z6286,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,Z7029,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3756,Z7377,(R u8 Z158 8)⟩,⟨Z1193,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1193,Z1193⟩,⟨Z1957,Z5754,Z1957,Z1957⟩,⟨Z2757,Z6534,Z2757,Z2757⟩⟩,⟨⟨Z513,(R Z4056 u79 79),Z7637,Z513⟩,⟨Z1375,(R Z5246 u79 79),Z1375,Z1375⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨Z2888,Z6735,Z2888,Z2888⟩⟩,⟨⟨(R u16 Z778 16),(R Z4305 u84 84),Z7794,(R u16 Z778 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z6160,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3208,Z6885,Z3208,Z3208⟩⟩,⟨⟨Z1000,Z4702,Z1000,Z1000⟩,⟨Z1749,(R (R Z5507 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3424,Z7130,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3463,Z7152,(R u1 Z10 1)⟩,⟨Z1005,Z4714,Z1005,Z1005⟩,⟨Z1762,Z5532,Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3765,Z7490,Z182⟩,⟨Z1199,Z5096,Z1199,Z1199⟩,⟨Z1967,(R (R Z5771 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2770,Z6548,Z2770,Z2770⟩⟩,⟨⟨Z531,Z4096,Z7645,Z531⟩,⟨Z1388,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1388,Z1388⟩,⟨Z2229,Z6018,Z2229,Z2229⟩,⟨(R u113 Z2928 113),Z6745,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4312 u84 84),Z7825,(R u16 Z784 16)⟩,⟨(R u29 Z1510 29),(R Z5371 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),(R Z6172 u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3233,(R Z6911 u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R Z7220 u74 74),(R u65 Z30 65)⟩,⟨Z1108,Z4919,Z1108,Z1108⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3817,Z7519,(R u8 Z262 8)⟩,⟨(R u8 Z1217 8),Z5151,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u103 Z2029 103),Z5809,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2810 u39 39),Z6588,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z565,Z4168,Z7673,Z565⟩,⟨Z1413,(R (R (R Z5295 u60 60) u79 79) u124 124),Z1413,Z1413⟩,⟨(R Z2265 u60 60),Z6056,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z2994 u124 124),Z6806,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4375,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5401 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6216 u74 74),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3273,Z6973,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R Z7259 u74 74),(R u65 Z64 65)⟩,⟨Z1138,(R (R Z5009 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1852,Z5675,Z1852,Z1852⟩,⟨(R Z2649 u60 60),Z6466,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u8 Z302 8),Z3850,Z7559,(R u8 Z302 8)⟩,⟨(R u93 Z1281 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2847,Z6660,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z583 16),(R Z4229 u79 79),Z7712,(R u16 Z583 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5316 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2294 u124 124),Z6092,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3046 u124 124),Z6834,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4542 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1628,(R (R Z5428 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u49 Z2505 49),Z6256,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3312 u124 124),Z7003,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,Z7330,(R u65 Z115 65)⟩,⟨Z1171,(R Z5069 u79 79),Z1171,Z1171⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z6506,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,Z7591,(R u65 Z447 65)⟩,⟨Z1348,(R Z5223 u79 79),Z1348,Z1348⟩,⟨(R Z2185 u74 74),Z5982,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u104 Z2876 104),Z6694,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4285 u84 84),Z7756,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1493 93),(R Z5339 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3176,Z6869,Z3176,Z3176⟩⟩,⟨⟨Z988,Z4649,Z988,Z988⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z6354,Z2522,Z2522⟩,⟨Z3339,Z7092,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7161,(R u1 Z18 1)⟩,⟨Z1009,(R (R Z4724 u60 60) u124 124),Z1009,Z1009⟩,⟨(R Z1787 u39 39),Z5554,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),Z6402,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3774,Z7496,(R Z191 u84 84)⟩,⟨Z1203,Z5110,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5779,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨Z541,(R Z4126 u84 84),Z7651,Z541⟩,⟨Z1394,(R Z5264 u79 79),Z1394,Z1394⟩,⟨Z2237,Z6026,Z2237,Z2237⟩,⟨Z2942,(R Z6758 u74 74),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4326,Z7836,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1530 93),(R Z5377 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),(R Z6184 u74 74),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3242,Z6925,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7235 u74 74),Z35⟩,⟨Z1117,(R Z4933 u79 79),Z1117,Z1117⟩,⟨Z1828,(R (R Z5635 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6438,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z282,Z3823,Z7529,Z282⟩,⟨(R u8 Z1221 8),(R (R Z5162 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5844 u60 60) u124 124),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2822,Z6630,Z2822,Z2822⟩⟩,⟨⟨Z569,(R (R Z4178 u60 60) u124 124),Z7678,Z569⟩,⟨Z1418,(R Z5303 u79 79),Z1418,Z1418⟩,⟨Z2270,Z6064,Z2270,Z2270⟩,⟨(R Z2998 u124 124),Z6813,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z883,(R (R Z4410 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1568 29),(R Z5410 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u104 Z2469 104),(R Z6224 u74 74),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3280,Z6979,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7272 u74 74),(R u65 Z71 65)⟩,⟨Z1144,Z5024,Z1144,Z1144⟩,⟨(R u104 Z1856 104),Z5694,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2653 u60 60),Z6474,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u8 Z354 8),Z3855,Z7569,(R u8 Z354 8)⟩,⟨(R u93 Z1293 93),(R (R Z5196 u79 79) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z5954,Z2150,Z2150⟩,⟨Z2855,Z6668,Z2855,Z2855⟩⟩,⟨⟨Z600,(R (R (R Z4244 u60 60) u79 79) u124 124),Z7725,Z600⟩,⟨(R u29 Z1474 29),(R Z5322 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),Z6100,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3050 u124 124),Z6843,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z941,Z4566,Z941,Z941⟩,⟨Z1643,Z5439,Z1643,Z1643⟩,⟨(R u113 Z2509 113),Z6270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3316 u124 124),Z7017,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,Z7341,(R u65 Z125 65)⟩,⟨Z1178,(R Z5073 u84 84),Z1178,Z1178⟩,⟨Z1924,(R (R Z5735 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2742,Z6514,Z2742,Z2742⟩⟩,⟨⟨Z478,Z3884,Z7613,Z478⟩,⟨(R Z1357 u74 74),(R (R (R Z5232 u60 60) u79 79) u124 124),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R u104 Z2880 104),Z6706,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z4298 u84 84),Z7776,(R (R Z718 u74 74) u80 80)⟩,⟨(R u93 Z1497 93),(R Z5347 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6146,Z2329,Z2329⟩,⟨Z3182,Z6873,Z3182,Z3182⟩⟩,⟨⟨Z993,Z4668,Z993,Z993⟩,⟨Z1712,Z5490,Z1712,Z1712⟩,⟨(R u49 Z2526 49),Z6362,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z7107,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7181 u74 74),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R Z4904 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1796 103),Z5580,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2578 49),Z6410,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,Z7506,(R u65 Z221 65)⟩,⟨(R u8 Z1207 8),(R (R Z5124 u60 60) u124 124),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5785,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2783,Z6566,Z2783,Z2783⟩⟩,⟨⟨Z548,Z4134,Z7657,Z548⟩,⟨Z1404,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1404,Z1404⟩,⟨Z2241,(R Z6034 u74 74),Z2241,Z2241⟩,⟨(R Z2967 u60 60),Z6793,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z793 16),Z4345,Z7840,(R u16 Z793 16)⟩,⟨(R u93 Z1534 93),(R Z5381 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R Z6192 u74 74),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3260,Z6948,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3581,(R Z7241 u74 74),(R u1 Z39 1)⟩,⟨Z1122,(R Z4947 u84 84),Z1122,Z1122⟩,⟨Z1838,(R (R Z5647 u60 60) u124 124),Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6446,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,Z3827,Z7546,Z293⟩,⟨Z1236,(R (R Z5175 u60 60) u124 124),Z1236,Z1236⟩,⟨(R u104 Z2068 104),(R (R Z5854 u60 60) u124 124),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u103 Z2832 103),Z6638,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z574,(R (R Z4190 u79 79) u84 84),Z7685,Z574⟩,⟨(R Z1437 u60 60),(R (R (R Z5307 u60 60) u79 79) u124 124),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2277,Z6076,Z2277,Z2277⟩,⟨Z3017,Z6820,Z3017,Z3017⟩⟩,⟨⟨Z907,Z4444,Z907,Z907⟩,⟨(R u93 Z1583 93),(R Z5414 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u104 Z2478 104),(R Z6232 u74 74),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3294,Z6986,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R Z7280 u74 74),(R u1 Z91 1)⟩,⟨Z1148,(R (R Z5051 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1860,(R (R Z5699 u60 60) u124 124),Z1860,Z1860⟩,⟨(R (R Z2676 u84 84) u124 124),Z6484,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z359 8),Z3866,Z7576,(R u8 Z359 8)⟩,⟨Z1311,(R (R Z5203 u79 79) u84 84),Z1311,Z1311⟩,⟨Z2157,(R Z5962 u74 74),Z2157,Z2157⟩,⟨Z2867,Z6676,Z2867,Z2867⟩⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R Z4254 u84 84),Z7735,(R (R Z613 u74 74) u80 80)⟩,⟨(R u93 Z1485 93),(R Z5327 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z6114,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6850,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z962,(R (R Z4580 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1653 u80 80),Z5455,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3320,Z7025,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3730,Z7357,(R u65 Z129 65)⟩,⟨Z1182,(R Z5079 u84 84),Z1182,Z1182⟩,⟨(R Z1948 u40 40),(R (R Z5747 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2754,Z6524,Z2754,Z2754⟩⟩,⟨⟨Z483,Z3958,Z7624,Z483⟩,⟨Z1368,(R Z5242 u79 79),Z1368,Z1368⟩,⟨Z2209,Z6002,Z2209,Z2209⟩,⟨Z2884,Z6726,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4302 u60 60) u84 84) u124 124),Z7784,(R u16 Z729 16)⟩,⟨(R u29 Z1501 29),(R Z5357 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z6154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3199,Z6877,Z3199,Z3199⟩⟩,⟨⟨Z997,Z4689,Z997,Z997⟩,⟨Z1735,Z5501,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6376,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3418,Z7115,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7208 u74 74),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),Z4915,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1810 103),Z5603,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2588 49),Z6422,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3811,Z7512,(R u8 Z251 8)⟩,⟨Z1212,Z5139,Z1212,Z1212⟩,⟨(R u103 Z2015 103),(R (R Z5799 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2787,Z6578,Z2787,Z2787⟩⟩,⟨⟨(R Z561 u79 79),Z4152,Z7668,(R Z561 u79 79)⟩,⟨Z1409,(R Z5283 u79 79),Z1409,Z1409⟩,⟨Z2247,Z6048,Z2247,Z2247⟩,⟨Z2979,Z6800,Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4356,Z7845,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5388 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6208 u74 74),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3266,Z6956,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R Z7252 u74 74),(R u1 Z43 1)⟩,⟨Z1134,Z4974,Z1134,Z1134⟩,⟨Z1848,Z5658,Z1848,Z1848⟩,⟨Z2638,Z6454,Z2638,Z2638⟩⟩,⟨⟨(R Z297 u72 72),Z3843,Z7554,(R Z297 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5185,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),Z5864,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z6652,Z2841,Z2841⟩⟩,⟨⟨Z579,(R Z4206 u79 79),Z7694,Z579⟩,⟨Z1445,(R (R (R Z5311 u60 60) u79 79) u124 124),Z1445,Z1445⟩,⟨Z2286,Z6084,Z2286,Z2286⟩,⟨Z3038,Z6826,Z3038,Z3038⟩⟩,⟨⟨Z928,(R (R Z4502 u60 60) u124 124),Z928,Z928⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨(R u49 Z2492 49),Z6246,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3305,Z6994,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3647,Z7311,(R u1 Z101 1)⟩,⟨Z1161,(R Z5058 u79 79),Z1161,Z1161⟩,⟨Z1864,(R (R Z5705 u60 60) u124 124),Z1864,Z1864⟩,⟨(R (R Z2680 u84 84) u124 124),Z6494,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3875,Z7582,(R u16 (R u8 Z367 8) 16)⟩,⟨Z1327,(R Z5217 u79 79),Z1327,Z1327⟩,⟨Z2176,Z5974,Z2176,Z2176⟩,⟨Z2871,Z6684,Z2871,Z2871⟩⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z4273 u84 84),Z7748,(R (R Z617 u74 74) u80 80)⟩,⟨(R u93 Z1489 93),(R Z5335 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6863,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),Z4608,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1657 u80 80),Z5464,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2517 113),Z6288,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3326,Z7034,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3758,Z7385,(R u8 Z159 8)⟩,⟨Z1195,Z5088,Z1195,Z1195⟩,⟨(R u104 Z1962 104),(R (R Z5758 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2758,Z6536,Z2758,Z2758⟩⟩,⟨⟨Z518,Z4062,Z7640,Z518⟩,⟨Z1380,(R Z5247 u79 79),Z1380,Z1380⟩,⟨Z2222,Z6010,Z2222,Z2222⟩,⟨(R u49 Z2895 49),Z6736,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z4306 u84 84),Z7818,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1506 29),(R Z5363 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6164,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,Z6892,Z3209,Z3209⟩⟩,⟨⟨Z1001,Z4706,Z1001,Z1001⟩,⟨Z1751,Z5516,Z1751,Z1751⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3427,Z7131,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34980 ok34980)
