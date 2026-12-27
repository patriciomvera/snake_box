import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s16358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 711654509474201628) (lf 57349) (lf 57349)) (node (lf 810742502000967812) (lf 138004280148036) (lf 810742502000967812) (lf 810742502000967812)) (lf 1958087) (lf 3391773)) (node (node (lf 9739988966106397196292) (lf 94566322110508) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015240155303) (lf 747674506507845644) (lf 105015240155303) (lf 105015240155303)) (lf 6241755165) (lf 3178861)) (node (node (lf 46732801187861) (lf 138004279656456) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1044936279626022948) (lf 101717107957927) (lf 101717107957927)) (lf 16577781959) (lf 107213926793256)) (node (node (lf 101715094446217) (lf 91269867290656) (lf 101715094446217) (lf 101715094446217)) (lf 4228309039) (lf 974905) (lf 774702701744422928))) (node (node (node (lf 1204363) (lf 85770229252124) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 127557845606488) (lf 31339370061863) (lf 31339370061863)) (lf 9003002018649834406036) (lf 3260711)) (node (node (lf 42334217805837) (lf 864790090944610356) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189333009) (lf 1098956382188863502) (lf 26941189333009) (lf 26941189333009)) (lf 843877) (lf 3383707)) (node (node (lf 7822230220957885309060) (lf 891797947766325260) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772715033) (lf 9076861052532334362712) (lf 31339772715033) (lf 31339772715033)) (lf 130307833233580) (lf 819749701120606252)) (node (node (lf 85837127663780156267462668) (lf 1130512369127571492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4362543153) (lf 1148555360443678910) (lf 819741997224149008))) (node (node (node (lf 11074084997) (lf 1144001175227203614) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 1099008061853302892) (lf 59926672416805) (lf 59926672416805)) (lf 9076770979996205891734) (lf 3424565)) (node (node (lf 9961376916589078724614) (lf 8322285644) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3691421747) (lf 9076545764274534137878) (lf 3691421747) (lf 3691421747)) (lf 1990819) (lf 10939760656)) (node (node (lf 118209782161559) (lf 127553751859214) (lf 118209782161559) (lf 118209782161559)) (lf 94905178124558540946620442) (lf 16577896691) (lf 819754099167117364)) (node (node (lf 35736342749213) (lf 1062940781927301158) (lf 35736342749213) (lf 35736342749213)) (lf 11953940561512599404548) (lf 8389533761) (lf 7516979216))) (node (node (node (lf 4764852231) (lf 8322121768) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486564) (lf 127552475889672) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1007699) (lf 3293509)) (node (node (lf 26940249612301) (lf 139646433460336) (lf 26940249612301) (lf 26940249612301)) (node (lf 134702322458773) (lf 127555160375328) (lf 134702322458773) (lf 134702322458773)) (lf 16443547845) (lf 878307490923020316)) (node (node (lf 31337759301641) (lf 1062934734143586324) (lf 31337759301641) (lf 31337759301641)) (lf 4362575917) (lf 8523800691) (lf 117655261069347)) (node (node (lf 87045020344130017658339344) (lf 1130537658700693552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1777863) (lf 3293449) (lf 7895981166252251250712)))) (node (node (node (node (lf 155659) (lf 85769423487004) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 1130537660042870852) (lf 30239724216359) (lf 30239724216359)) (lf 1071978770662473870) (lf 3359007)) (node (node (lf 9740061028098951421956) (lf 1144008871808598060) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 131403519221903) (lf 8707655913298387664908) (lf 131403519221903) (lf 131403519221903)) (lf 6510338135) (lf 3342701)) (node (node (lf 117108257235091) (lf 1130537656016338952) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 1044931881713664038) (lf 101717107859607) (lf 101717107859607)) (lf 7449976939) (lf 105564055535656)) (node (node (lf 972878684850651272) (lf 107762541953056) (lf 972878684850651272) (lf 972878684850651272)) (lf 12953575607) (lf 729145) (lf 83569326358544))) (node (node (node (lf 7158066364012550996100) (lf 774706000279437342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1130534362850115672) (lf 26940786647049) (lf 26940786647049)) (lf 1761367) (lf 3424553)) (node (node (lf 95118293049483) (lf 98964368916532) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695672361) (lf 6789194530728616263694) (lf 62125695672361) (lf 62125695672361)) (lf 1925349) (lf 107212852920336)) (node (node (lf 47832447000599) (lf 138004279689228) (lf 47832447000599) (lf 47832447000599)) (lf 3825541145) (lf 1957999) (lf 94568939520044)) (node (node (lf 8117414155484147122316) (lf 1071946881670430756) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557171377) (lf 1040509) (lf 94560953106448))) (node (node (node (lf 13221601413) (lf 783720896249823272) (lf 13221601413) (lf 13221601413)) (node (lf 90673421184014633310388236) (lf 1130537662861443182) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 48934106603545) (lf 3473719)) (node (node (lf 10671480967) (lf 963886876812034132) (lf 10671480967) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 747687700647411744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7315693637) (lf 783715955561054232)) (node (node (lf 118208171532423) (lf 1130534357884059662) (lf 118208171532423) (lf 118208171532423)) (lf 2056381) (lf 2007157) (lf 98966986260532)) (node (node (lf 35736342749201) (lf 1130538757541249062) (lf 35736342749201) (lf 35736342749201)) (lf 15369543813) (lf 3162371) (lf 139646433460240))) (node (node (node (lf 10134560903) (lf 7516979240) (lf 10134560903) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 9002749773083725561864) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 2056413) (lf 3227975)) (node (node (lf 10035244966473436872712) (lf 698140414741495816) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 9002857884217955877012) (lf 127555697311776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7986864231) (lf 89620667662364)) (node (node (lf 48929945329673) (lf 1107970730417373204) (lf 48929945329673) (lf 48929945329673)) (lf 4094009373) (lf 140204310421719) (lf 10939760736)) (node (node (lf 1368227) (lf 1130512370469748792) (lf 1368227) (lf 1368227)) (lf 14564253833) (lf 3162383) (lf 864774697781821464)))) (node (node (node (node (lf 1138821) (lf 774704905331245084) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 127556637646918) (lf 819750800901554310) (lf 819750800901554310)) (lf 14430134419) (lf 3244321)) (node (node (lf 1006739467) (lf 819750796135940142) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 6493929531958414721038) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1827031) (lf 3342703)) (node (node (lf 117108525703317) (lf 698139315498287116) (lf 117108525703317) (lf 117108525703317)) (node (lf 7010591510958326464662) (lf 9076861025044543668262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1941613) (lf 10939662376)) (node (node (lf 1286299) (lf 16846225440) (lf 1286299) (lf 1286299)) (lf 12819292335) (lf 1007723) (lf 774704900767711248))) (node (node (node (lf 2483101701) (lf 783713203023888414) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218129416) (lf 138004548878444) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 65426780905495) (lf 3359023)) (node (node (lf 94568470126730) (lf 100063075106870) (lf 94568470126730) (lf 94568470126730)) (node (lf 91880723694654925561987088) (lf 738671705165398036) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1925351) (lf 94568939094032)) (node (node (lf 84022336846697872777953286) (lf 85221680873486) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719513) (lf 17114718383) (lf 107213927448620)) (node (node (lf 86441664369572614550798350) (lf 828753601303609382) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115624304816) (lf 1040497) (lf 94563100622864))) (node (node (node (lf 7231862348606289805445) (lf 94565516541992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 639585916024897544) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 3473723)) (node (node (lf 9346855575561) (lf 116556554960980) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 1062939679260966944) (lf 64325255864341) (lf 64325255864341)) (lf 6778560549) (lf 89620399226904)) (node (node (lf 7896026202252887867526) (lf 792718756500865044) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 2056383) (lf 8389566517) (lf 100066497790006)) (node (node (lf 53328528777241) (lf 1130512369932877872) (lf 53328528777241) (lf 53328528777241)) (lf 1468229558381068294) (lf 3293443) (lf 702645112269930520))) (node (node (node (lf 11208351879) (lf 139646433361960) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 1044931879700398088) (lf 61026184060943) (lf 61026184060943)) (lf 1826971) (lf 3424599)) (node (node (lf 10134659219) (lf 792718755695558664) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 6494001601647080685604) (lf 65424767508503) (lf 65424767508503)) (lf 6912794663) (lf 810737553727979550)) (node (node (lf 84628054252200188107210772) (lf 828747553654112278) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12953559213) (lf 140204310192311) (lf 10939760752)) (node (node (lf 29140078338053) (lf 1062950677531951160) (lf 29140078338053) (lf 29140078338053)) (lf 15638143173) (lf 3440913) (lf 9371900836136794882072)))) (node (node (node (node (lf 1138823) (lf 864776896805077020) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1071965573368102982) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 64327135043605) (lf 3309861)) (node (node (lf 1155085) (lf 1144009971320225838) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 828740400520101902) (lf 1450033) (lf 1450033)) (lf 1826975) (lf 3187075)) (node (node (lf 6641530511650192507012) (lf 747682759690207244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813353) (lf 9076870037741356564528) (lf 31339772813353) (lf 31339772813353)) (lf 68726792233005) (lf 139648916504616)) (node (node (lf 1286173) (lf 792723704772952100) (lf 1286173) (lf 1286173)) (lf 17114325167) (lf 8389566573) (lf 85769423388688))) (node (node (node (lf 4630683653) (lf 7896161313535881281566) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 138005085749364) (lf 15772000427) (lf 15772000427)) (lf 135804250415255) (lf 3178801)) (node (node (lf 25839664226315) (lf 105560633245760) (lf 25839664226315) (lf 25839664226315)) (node (lf 105564995961004) (lf 9076861015148939018260) (lf 105564995961004) (lf 105564995961004)) (lf 1990891) (lf 107215269134352)) (node (node (lf 87421443301511) (lf 792718756098211854) (lf 87421443301511) (lf 87421443301511)) (lf 499755) (lf 7584210993) (lf 819750800632234030)) (node (node (lf 999903581552459926) (lf 972868789379727398) (lf 999903581552459926) (lf 999903581552459926)) (lf 581699) (lf 1024113) (lf 105561438289936))) (node (node (node (lf 2617319431) (lf 105559559241768) (lf 2617319431) (lf 2617319431)) (node (lf 103915728511117) (lf 792708304429383688) (lf 103915728511117) (lf 103915728511117)) (lf 14564384921) (lf 3178821)) (node (node (lf 26939175854089) (lf 1144031961552912470) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973740197) (lf 891803990382395424) (lf 101716973740197) (lf 101716973740197)) (lf 15638241445) (lf 89620666974236)) (node (node (lf 13745439023113) (lf 972862741596012564) (lf 13745439023113) (lf 13745439023113)) (lf 1400987) (lf 134706416484532) (lf 13087014988)) (node (node (lf 35736342700049) (lf 138004279984176) (lf 35736342700049) (lf 35736342700049)) (lf 15503909063) (lf 3178761) (lf 711652311524687896))) (node (node (node (lf 13356032135) (lf 864785692898099244) (lf 13356032135) (lf 13356032135)) (node (lf 91277957880799342247591950) (lf 9076861008551869251592) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 1663131) (lf 3440993)) (node (node (lf 15944596496403) (lf 1130512367248523272) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855654) (lf 7969786163542802956324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15638257831) (lf 89620801781790)) (node (node (lf 101715094462613) (lf 138004279771158) (lf 101715094462613) (lf 101715094462613)) (lf 12684992669) (lf 974965) (lf 139648916504700)) (node (node (lf 88255274414891845003001860) (lf 1130512371275055172) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15638143113) (lf 3162391) (lf 83571206127640))))) (node (node (node (node (node (lf 90117) (lf 711654510547943452) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 1062957274601717828) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1630351) (lf 3440925)) (node (node (lf 9740061023700435124228) (lf 7896161321232462676012) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318524477583) (lf 792710503452639244) (lf 97318524477583) (lf 97318524477583)) (lf 8389369885) (lf 3195245)) (node (node (lf 83418980840614172431630340) (lf 1062934733338279944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 1099005863434027044) (lf 135802102669491) (lf 135802102669491)) (lf 16577781927) (lf 95668450738216)) (node (node (lf 119309428007061) (lf 96767425511456) (lf 119309428007061) (lf 119309428007061)) (lf 4228309023) (lf 7986683961) (lf 783709901133381648))) (node (node (node (lf 1335435) (lf 1144000075715575836) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 138004280311896) (lf 26940786663433) (lf 26940786663433)) (lf 9002984002601856041108) (lf 3309863)) (node (node (lf 80999653353768227677749252) (lf 954862083492184116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 9076536752677232869390) (lf 62125695688745) (lf 62125695688745)) (lf 843811) (lf 3408255)) (node (node (lf 1237015) (lf 1130512367516958732) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 1108015266275442796) (lf 3825655849) (lf 3825655849)) (lf 15906717868) (lf 94563100622883)) (node (node (lf 846763051944411276) (lf 972867689868099620) (lf 846763051944411276) (lf 846763051944411276)) (lf 4362477601) (lf 1148555360443547838) (lf 864777994168942608))) (node (node (node (lf 13221568645) (lf 86869741010974) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 1130537662727225452) (lf 59926672416781) (lf 59926672416781)) (lf 9076798002144061472918) (lf 3359031)) (node (node (lf 9961448974183116652550) (lf 139646433230924) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 6789194535126662774806) (lf 12282405043) (lf 12282405043)) (lf 8929278100447367282850) (lf 89620398538776)) (node (node (lf 100615985488019) (lf 138004279705614) (lf 100615985488019) (lf 100615985488019)) (lf 1564861) (lf 16577880243) (lf 954862087988478004)) (node (node (lf 53328528793629) (lf 1071947981182058534) (lf 53328528793629) (lf 53328528793629)) (lf 11953940565910645915652) (lf 925793) (lf 8322285584))) (node (node (node (lf 4764917767) (lf 139646433067048) (lf 4764917767) (lf 4764917767)) (node (lf 8707655931444491223180) (lf 1062924286098145288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1827037) (lf 3342661)) (node (node (lf 26940249612297) (lf 698134917183275016) (lf 26940249612297) (lf 26940249612297)) (node (lf 6936804533563976614036) (lf 1062946276330831904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16443547813) (lf 89620667432988)) (node (node (lf 48929945346057) (lf 1071941933398343700) (lf 48929945346057) (lf 48929945346057)) (lf 4094074925) (lf 8523800663) (lf 10939662432)) (node (node (lf 303139) (lf 1107982275759226928) (lf 303139) (lf 303139)) (lf 1908935) (lf 3326217) (lf 783709904489005080)))) (node (node (node (node (lf 286739) (lf 6420241642551826022428) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1107993270875504708) (lf 56628540203047) (lf 56628540203047)) (lf 5839167571) (lf 3440927)) (node (node (lf 10268778631) (lf 94566322405420) (lf 10268778631) (lf 10268778631)) (node (lf 131403384971407) (lf 9002803818478277361676) (lf 131403384971407) (lf 131403384971407)) (lf 6510338079) (lf 3162479)) (node (node (lf 99516339626131) (lf 1107970729612066824) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 9002803832771928522790) (lf 135802102669479) (lf 135802102669479)) (lf 16040960235) (lf 13086851112)) (node (node (lf 237595) (lf 108862053597216) (lf 237595) (lf 237595)) (lf 12953575599) (lf 1024123) (lf 83570400100368))) (node (node (node (lf 1089541) (lf 86867861372958) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1130537661385048152) (lf 31338833158153) (lf 31338833158153)) (lf 65426915254343) (lf 3457321)) (node (node (lf 95118293049477) (lf 864791190456238134) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605713) (lf 9002803819577788989454) (lf 35737416605713) (lf 35737416605713)) (lf 1990885) (lf 107212987154448)) (node (node (lf 47830836371475) (lf 1062934733606715404) (lf 47830836371475) (lf 47830836371475)) (lf 94298575369917379513745432) (lf 69826572574767) (lf 94568939651116)) (node (node (lf 18144022421519) (lf 1098968479434702884) (lf 18144022421519) (lf 18144022421519)) (lf 869299194305118384) (lf 8523849841) (lf 95660598951952))) (node (node (node (lf 11074183301) (lf 864785690750451752) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 1130538762373087342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510288983) (lf 3277113)) (node (node (lf 11745222791) (lf 9371909876321398472788) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 792723697592205344) (lf 1482805) (lf 1482805)) (lf 7315693605) (lf 810737553325326360)) (node (node (lf 118209782210711) (lf 85222083526676) (lf 118209782210711) (lf 118209782210711)) (lf 1564851) (lf 8389566579) (lf 1144013272338382900)) (node (node (lf 53328528793617) (lf 828759098861748272) (lf 53328528793617) (lf 53328528793617)) (lf 1026937276495052932) (lf 3187075) (lf 5829873772398985314328))) (node (node (node (lf 11208302727) (lf 8322285608) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 7969741112153366380552) (lf 1433647) (lf 1433647)) (lf 1810587) (lf 3260743)) (node (node (lf 10035244966473436856328) (lf 85221278220296) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1499191) (lf 127556636950560) (lf 1499191) (lf 1499191)) (lf 7449927751) (lf 89620801191966)) (node (node (lf 31338296188937) (lf 738675561106538518) (lf 31338296188937) (lf 31338296188937)) (lf 8389107757) (lf 140204310421687) (lf 8322285635)) (node (node (lf 1400995) (lf 1130522266074546232) (lf 1400995) (lf 1400995)) (lf 1777861) (lf 3244303) (lf 864774698855563288)))) (node (node (node (node (lf 1204357) (lf 783712103512260636) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 138004280164422) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1744981) (lf 3178789)) (node (node (lf 9597722763) (lf 864786792409727022) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 738668406630514702) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17114587351) (lf 3482023)) (node (node (lf 117108257235077) (lf 698140415009931276) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 9076626843361478115376) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 68727060930637) (lf 13087146024)) (node (node (lf 1302683) (lf 129752774836256) (lf 1302683) (lf 1302683)) (lf 12819292319) (lf 2089211) (lf 783712100156669968))) (node (node (node (lf 4630585349) (lf 810734800788160542) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 130857454231662) (lf 3154485291) (lf 3154485291)) (lf 103367511432038939215151126) (lf 3408175)) (node (node (lf 774704907278172292) (lf 100063880413238) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91882494582086001678942224) (lf 792714901499150356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1990887) (lf 95668450738192)) (node (node (lf 84023517438318590189256710) (lf 137998239006734) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288703129) (lf 1144045712696983726) (lf 1144008874291871788)) (node (node (lf 86441664369572064459407374) (lf 882796796832153638) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 106115624272048) (lf 1040481) (lf 963864884028997648))) (node (node (node (lf 1105927) (lf 94566321848360) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 6051198663690790535176) (lf 103915728511141) (lf 103915728511141)) (lf 6510288921) (lf 3350935)) (node (node (lf 18143082831885) (lf 117655261151318) (lf 18143082831885) (lf 18143082831885)) (node (lf 64324987297813) (lf 1107975676205760544) (lf 64324987297813) (lf 64324987297813)) (lf 15906709733) (lf 1144003925751349272)) (node (node (lf 7896026205551422750854) (lf 828747553519894548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466539) (lf 7852433461) (lf 1144014371850010678)) (node (node (lf 35736342732817) (lf 972874286937866288) (lf 35736342732817) (lf 35736342732817)) (lf 12027736550504384708614) (lf 3350935) (lf 9371648634557661675544))) (node (node (node (lf 13355835527) (lf 783720899605282860) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 9002803816279254106120) (lf 61026049777679) (lf 61026049777679)) (lf 1728715) (lf 3318163)) (node (node (lf 12013723795) (lf 828747552714588168) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 7969741127546529169444) (lf 30239992635415) (lf 30239992635415)) (lf 16040927463) (lf 819744752982736926)) (node (node (lf 84628054252200188107210760) (lf 882790749182656534) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953559197) (lf 1144050111280365782) (lf 8322416707)) (node (node (lf 55528894341157) (lf 1071957876786708536) (lf 55528894341157) (lf 55528894341157)) (lf 1908953) (lf 3457297) (lf 83570400690200)))) (node (node (node (node (lf 1204359) (lf 9371810766343270563868) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1130534361642156102) (lf 26940786663461) (lf 26940786663461)) (lf 134704470204565) (lf 3326245)) (node (node (lf 24740957921293) (lf 95665834033198) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365801) (lf 891790796242812942) (lf 26941189365801) (lf 26941189365801)) (lf 17114587295) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 792718755963994124) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 9076861034940148318264) (lf 31339772813337) (lf 31339772813337)) (lf 110016382146554406048989228) (lf 783720904101576748)) (node (node (lf 18143888187405) (lf 828752501791981604) (lf 18143888187405) (lf 18143888187405)) (lf 17114325151) (lf 114852565098911132447113276) (lf 1144000075715018768))) (node (node (node (lf 4630814725) (lf 963857188119035934) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 135255500742774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798002144061571270) (lf 3211569)) (node (node (lf 25839664226311) (lf 105561438552128) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879694508) (lf 1098960780235374614) (lf 11879694508) (lf 11879694508)) (lf 1925315) (lf 13086851088)) (node (node (lf 100615985504407) (lf 828747553117241358) (lf 100615985504407) (lf 100615985504407)) (lf 516147) (lf 7584194609) (lf 95668451278894)) (node (node (lf 999903581552459918) (lf 1130522264866586662) (lf 999903581552459918) (lf 999903581552459918)) (lf 1614019) (lf 1024097) (lf 1144019866924613648))) (node (node (node (lf 4764803079) (lf 105561438289960) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 828737101985218568) (lf 130304007577741) (lf 130304007577741)) (lf 14564368537) (lf 3195205)) (node (node (lf 26940249612303) (lf 8322416736) (lf 26940249612303) (lf 26940249612303)) (node (lf 101716973625493) (lf 972868784883023904) (lf 101716973625493) (lf 101716973625493)) (lf 16443613413) (lf 774708756574732316)) (node (node (lf 48929945346069) (lf 1130522263658627092) (lf 48929945346069) (lf 48929945346069)) (lf 2056363) (lf 1103514964915290292) (lf 13087146060)) (node (node (lf 53328528744465) (lf 1062946279485440048) (lf 53328528744465) (lf 53328528744465)) (lf 14430036103) (lf 3211529) (lf 783709901133512728))) (node (node (node (lf 1122313) (lf 954857684640301100) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169870) (lf 666609712812425228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9224371956932425629850) (lf 3514795)) (node (node (lf 29139004465171) (lf 972862740790706184) (lf 29139004465171) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 1044931881579446308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16577847527) (lf 89620801880094)) (node (node (lf 119307280507029) (lf 1062934734277804054) (lf 119307280507029) (lf 119307280507029)) (lf 1564735) (lf 7986913369) (lf 702645106632753168)) (node (node (lf 88255274414894044026257412) (lf 972885282054144068) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1044953874094915720) (lf 3277079) (lf 1143997876692451352))))) (node (node (node (node (node (lf 90119) (lf 774704900767809564) (lf 90119) (lf 90119)) (node (lf 1026915284114751620) (lf 1071964473856475204) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1958031) (lf 3473693)) (node (node (lf 9740061028098481635332) (lf 94565516967980) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 1098955282677235724) (lf 131403519221927) (lf 131403519221927)) (lf 14832803997) (lf 3244397)) (node (node (lf 83418980840616371656237060) (lf 1071941932593037320) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015777091735) (lf 9076861023945032040484) (lf 105015777091735) (lf 105015777091735)) (lf 15503777959) (lf 98966985670696)) (node (node (lf 119309428007049) (lf 138000520839200) (lf 119309428007049) (lf 119309428007049)) (lf 4228243487) (lf 958553) (lf 819738698689216528))) (node (node (node (lf 1597579) (lf 85770229383196) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 1062968269717995608) (lf 31338833174537) (lf 31338833174537)) (lf 9003002017000365523092) (lf 3326247)) (node (node (lf 81000833945388945089052676) (lf 98963563479092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688721) (lf 6494001589552452780046) (lf 62125695688721) (lf 62125695688721)) (lf 106994141370981130044981282) (lf 3506559)) (node (node (lf 30238650343447) (lf 972862741059141644) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638497305) (lf 9076870070726705397868) (lf 31339638497305) (lf 31339638497305)) (lf 130307833233580) (lf 94568939356204)) (node (node (lf 990895282651873428) (lf 127554355945508) (lf 990895282651873428) (lf 990895282651873428)) (lf 96716463925156082222497824) (lf 1148555359906676926) (lf 963857187447488528))) (node (node (node (lf 10000375941) (lf 1144001175227334686) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1108015261108060268) (lf 59926403915789) (lf 59926403915789)) (lf 9076798001593970114710) (lf 3408183)) (node (node (lf 9961448981879765196806) (lf 8322416716) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12148170899) (lf 9076590800270807924758) (lf 12148170899) (lf 12148170899)) (lf 1876069) (lf 107212584583192)) (node (node (lf 118208171532435) (lf 1062934733740933134) (lf 118208171532435) (lf 118208171532435)) (lf 1548459) (lf 16309182643) (lf 98966986031156)) (node (node (lf 18144022437905) (lf 1098969578946330662) (lf 18144022437905) (lf 18144022437905)) (lf 97926681115943859833552900) (lf 925761) (lf 8322416656))) (node (node (node (lf 4765048839) (lf 116556554731560) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488486540) (lf 7969732104954111623176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1810643) (lf 3162439)) (node (node (lf 82208726765350394861289480) (lf 698136016694919176) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9002857885867424759972) (lf 1071953475719790624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15369543845) (lf 89620667564060)) (node (node (lf 18143619751945) (lf 1130534358286712852) (lf 18143619751945) (lf 18143619751945)) (lf 4094074909) (lf 8523800631) (lf 7516979267)) (node (node (lf 319523) (lf 882806692436803640) (lf 319523) (lf 319523)) (lf 1630345) (lf 3195149) (lf 810731502253277208)))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704902915325980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 1130538759554515012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430150867) (lf 3473695)) (node (node (lf 10268778629) (lf 810743596881182766) (lf 10268778629) (lf 10268778629)) (node (lf 131404458746023) (lf 9003074034455920082956) (lf 131404458746023) (lf 131404458746023)) (lf 6376054815) (lf 3285391)) (node (node (lf 86321931657349) (lf 1130538755527983112) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669463) (lf 9076590809066900946982) (lf 135802102669463) (lf 135802102669463)) (lf 16040943787) (lf 10939531304)) (node (node (lf 253979) (lf 118757658394656) (lf 253979) (lf 253979)) (lf 12953575583) (lf 1040507) (lf 1143997876691730448))) (node (node (node (lf 872488965) (lf 6420241643651337650206) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 1130538760896692312) (lf 31339370061833) (lf 31339370061833)) (lf 48934106488855) (lf 3391789)) (node (node (lf 774704907278172292) (lf 963870383332311094) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695672337) (lf 9076590795872761413646) (lf 62125695672337) (lf 62125695672337)) (lf 1876163) (lf 10939072528)) (node (node (lf 30238650327047) (lf 1071941932861472780) (lf 30238650327047) (lf 30238650327047)) (lf 106115288719541) (lf 13503521126143666995246) (lf 107213927350316)) (node (node (lf 86440483642843358226989070) (lf 1107975678689460260) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 869299194305118384) (lf 8523849825) (lf 117653515862032))) (node (node (node (lf 13221666949) (lf 94563100622888) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1130538762775740532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 53332287348761) (lf 3359035)) (node (node (lf 11745353871) (lf 116556554829908) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 828752495148040224) (lf 31339638464533) (lf 31339638464533)) (lf 7852564549) (lf 819744752580083736)) (node (node (lf 6715326495144419672198) (lf 738675560972320788) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564843) (lf 7852679253) (lf 963870386754863158)) (node (node (lf 53330676293663) (lf 882802294390292528) (lf 53330676293663) (lf 53330676293663)) (lf 1630279) (lf 3195139) (lf 7084252369413516525592))) (node (node (node (lf 13355786375) (lf 139646433230888) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 1044926382142177288) (lf 26941189316623) (lf 26941189316623)) (lf 1827027) (lf 3293511)) (node (node (lf 1543675923) (lf 738675560167014408) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 127557845057568) (lf 31339772698647) (lf 31339772698647)) (lf 7449927719) (lf 774708756708950046)) (node (node (lf 48930482233353) (lf 747682760361295894) (lf 48930482233353) (lf 48930482233353)) (lf 8389107741) (lf 140204310323415) (lf 13087244384)) (node (node (lf 1466531) (lf 127555698122808) (lf 1466531) (lf 1466531)) (lf 1908933) (lf 3375377) (lf 864774699660869656)))) (node (node (node (node (lf 1335429) (lf 810733701276532764) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1062958374113345606) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 64327403610181) (lf 3195173)) (node (node (lf 11476787339) (lf 95665028595758) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 747675606019473422) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14967038111) (lf 3252619)) (node (node (lf 99516339626117) (lf 85221546655756) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 9003074054247129382960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 68727060930605) (lf 10939760680)) (node (node (lf 1269907) (lf 130852286480416) (lf 1269907) (lf 1269907)) (lf 17114325175) (lf 2056435) (lf 864776894657298448))) (node (node (node (lf 2483134469) (lf 819742000042917918) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 138004683096174) (lf 11745468587) (lf 11745468587)) (lf 135804250415303) (lf 3440943)) (node (node (lf 94568470126724) (lf 1144014369366736950) (lf 94568470126724) (lf 94568470126724)) (node (lf 91882494649641645491159056) (lf 6125057704176870785044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1892547) (lf 98966985670672)) (node (node (lf 84023517546404981246148614) (lf 738675560569667598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 101717040857240) (lf 7584211053) (lf 1144021519279570988)) (node (node (lf 855771350710796430) (lf 891803996086911014) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115490054320) (lf 8523751521) (lf 94565516541968))) (node (node (node (lf 1006706695) (lf 95663954444328) (lf 1006706695) (lf 1006706695)) (node (lf 97318390243469) (lf 738665108095631368) (lf 97318390243469) (lf 97318390243469)) (lf 14564384981) (lf 3375425)) (node (node (lf 26939175854093) (lf 117656066457686) (lf 26939175854093) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 792724797103849504) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16443580645) (lf 734173611149213724)) (node (node (lf 1253401) (lf 891797948303196180) (lf 1253401) (lf 1253401)) (lf 1466523) (lf 134706416615636) (lf 105564055928896)) (node (node (lf 53328528777233) (lf 1130522265537675312) (lf 53328528777233) (lf 53328528777233)) (lf 1761479) (lf 3449251) (lf 711652306692849688))) (node (node (node (lf 11208417415) (lf 7896017206044386557996) (lf 11208417415) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 1044936277746974728) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 2056403) (lf 3375457)) (node (node (lf 7748434236364146507923) (lf 882790748243132424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1044926384021225508) (lf 65424633159703) (lf 65424633159703)) (lf 16577798375) (lf 878307491057238046)) (node (node (lf 84628054252200188107194376) (lf 1130522263792844822) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12685058221) (lf 1144050111280365750) (lf 13087244400)) (node (node (lf 88253503491431971867082756) (lf 1130537659237564472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1777801) (lf 3358995) (lf 83571205996568)))) (node (node (node (node (lf 1335431) (lf 963856088607408156) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 1130537660177088582) (lf 31338833174565) (lf 31338833174565)) (lf 9003002018649834406084) (lf 3162407)) (node (node (lf 42333143965709) (lf 1144009971320356910) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189365777) (lf 127552878542862) (lf 26941189365777) (lf 26941189365777)) (lf 6510338137) (lf 3416479)) (node (node (lf 7822230220957885309074) (lf 828747552983023628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825655861) (lf 9076861041537218084932) (lf 3825655861) (lf 3825655861)) (lf 15906717924) (lf 878297596391964716)) (node (node (lf 85837127663781805736280084) (lf 882795697320525860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1581121) (lf 8523800687) (lf 86864103194640))) (node (node (node (lf 9463472261) (lf 86868935573534) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 138005219967094) (lf 1417261) (lf 1417261)) (lf 8191327264458147414166) (lf 3244337)) (node (node (lf 25840603766799) (lf 1144019866924875840) (lf 25840603766799) (lf 25840603766799)) (node (lf 12886352046) (lf 9076536757075279380502) (lf 12886352046) (lf 12886352046)) (lf 1925283) (lf 13087014928)) (node (node (lf 118208171548823) (lf 882790748645785614) (lf 118208171548823) (lf 118208171548823)) (lf 516139) (lf 1990771) (lf 95668451377198)) (node (node (lf 8191210140077751713934) (lf 127554490163238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1630403) (lf 1024065) (lf 117655261069328))) (node (node (node (lf 1543626759) (lf 1144019866924613672) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 882780298318970888) (lf 130303739076749) (lf 130303739076749)) (lf 1007709) (lf 3227973)) (node (node (lf 18143082815497) (lf 139646433362016) (lf 18143082815497) (lf 18143082815497)) (node (lf 134702591025317) (lf 127554489204768) (lf 134702591025317) (lf 134702591025317)) (lf 15906676933) (lf 810737553593761820)) (node (node (lf 18143619768329) (lf 127553751908372) (lf 18143619768329) (lf 18143619768329)) (lf 9224227824150015983770) (lf 134705476960436) (lf 116559172304980)) (node (node (lf 53330676293657) (lf 1071953478740197424) (lf 53330676293657) (lf 53330676293657)) (lf 14564253893) (lf 3227913) (lf 83570400231448))) (node (node (node (lf 22541666230281) (lf 963864884029259820) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943850287122137102) (lf 1044916486805815308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6510321741) (lf 3162467)) (node (node (lf 29139004497941) (lf 1130522262853320712) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 9002803831672416895012) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16040911047) (lf 1144003926154002462)) (node (node (lf 101715094462601) (lf 1071941933532561430) (lf 101715094462601) (lf 101715094462601)) (lf 4362592303) (lf 7986913337) (lf 711652306021711888)) (node (node (lf 99517413499013) (lf 1130522266879852612) (lf 99517413499013) (lf 99517413499013)) (lf 1663115) (lf 3424537) (lf 1143997876692549656))))) (node (node (node (node (node (lf 548871) (lf 85768349745180) (lf 548871) (lf 548871)) (node (lf 1026919682161262724) (lf 1130534361507938372) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 16040648847) (lf 3522845)) (node (node (lf 9740061028098951421958) (lf 94566322274348) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 105015240155279) (lf 9002749775282748817420) (lf 105015240155279) (lf 105015240155279)) (lf 1826911) (lf 3309933)) (node (node (lf 86321931657363) (lf 1098963530357309448) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505339063) (lf 6789194543922755797030) (lf 135802505339063) (lf 135802505339063)) (lf 15638249700) (lf 100066497314856)) (node (node (lf 972861642219094152) (lf 101165472088096) (lf 972861642219094152) (lf 972861642219094152)) (lf 8523341871) (lf 7852466233) (lf 864774695634010128))) (node (node (node (lf 1335443) (lf 1144000075715706908) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 1130533263338471512) (lf 31339370061861) (lf 31339370061861)) (lf 9003002018649834291348) (lf 3375401)) (node (node (lf 81000834017446539126980612) (lf 98964368785460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 9002758783581515202574) (lf 26941055115281) (lf 26941055115281)) (lf 1892581) (lf 89620398407696)) (node (node (lf 47830836387863) (lf 127553751842828) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 9076897092324469669996) (lf 3825639465) (lf 3825639465)) (lf 15906668716) (lf 107213927055404)) (node (node (lf 990895282651873420) (lf 1062939682415673380) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115691389105) (lf 9408965512754617893054) (lf 86867861291024))) (node (node (node (lf 11074117765) (lf 1144001175227432990) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 1130538762238869612) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1777753) (lf 3424567)) (node (node (lf 10671480971) (lf 139646433361996) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 9076861016248450646038) (lf 16308936883) (lf 16308936883)) (lf 7852630117) (lf 774708756306296856)) (node (node (lf 100615985488007) (lf 1071941932995690510) (lf 100615985488007) (lf 100615985488007)) (lf 1548443) (lf 9224480056519836713138) (lf 98966986162228)) (node (node (lf 53328528793625) (lf 1107976778201088038) (lf 53328528793625) (lf 53328528793625)) (lf 14295801989) (lf 794689) (lf 139646433361936))) (node (node (node (lf 9597689991) (lf 1144030862041055272) (lf 9597689991) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 1044925282630533128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1810635) (lf 3211591)) (node (node (lf 10035244966473436872716) (lf 698139315229851656) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9002857885867424759956) (lf 972878680487821344) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1892455) (lf 107212853608476)) (node (node (lf 31337759285257) (lf 1130537656821645332) (lf 31337759285257) (lf 31337759285257)) (lf 8389107765) (lf 7986667575) (lf 13087146080)) (node (node (lf 1351843) (lf 891813891691561016) (lf 1351843) (lf 1351843)) (lf 15638143175) (lf 3244301) (lf 7896026202248525037592)))) (node (node (node (node (lf 1106053) (lf 7895981168451274506268) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 1130522267014070342) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 16309215443) (lf 3490079)) (node (node (lf 83572078723204) (lf 7896026214343152943150) (lf 83572078723204) (lf 83572078723204)) (node (lf 131403384938639) (lf 9076861010750892507148) (lf 131403384938639) (lf 131403384938639)) (lf 8523603999) (lf 3309935)) (node (node (lf 99516339658901) (lf 698136016963354636) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 1044936279760240678) (lf 135801968320663) (lf 135801968320663)) (lf 9224444023324234301610) (lf 13087014952)) (node (node (lf 221203) (lf 15570526240) (lf 221203) (lf 221203)) (lf 17114341567) (lf 1007731) (lf 711654505045000208))) (node (node (node (lf 1409359877) (lf 774706002426953758) (lf 1409359877) (lf 1409359877)) (node (lf 10920724719606218145800) (lf 129757942603884) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 65426915254295) (lf 3457325)) (node (node (lf 85771370446980) (lf 9371909859828724056118) (lf 85771370446980) (lf 85771370446980)) (node (lf 62125695639569) (lf 9076861011850404134926) (lf 62125695639569) (lf 62125695639569)) (lf 1876131) (lf 13086556176)) (node (node (lf 47832447049751) (lf 698140415144149006) (lf 47832447049751) (lf 47832447049751)) (lf 101717107974297) (lf 17114718443) (lf 94568939749420)) (node (node (lf 86441664369572614550798358) (lf 792724804284579878) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115624304824) (lf 8523849793) (lf 7516520464))) (node (node (node (lf 13221798021) (lf 94564442800168) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 630578716770140168) (lf 97318390292645) (lf 97318390292645)) (lf 5973401625) (lf 3391803)) (node (node (lf 783713206178758790) (lf 1144030862041153620) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 127554354970656) (lf 64325255864357) (lf 64325255864357)) (lf 7852564517) (lf 107212585041944)) (node (node (lf 7895918115861830975622) (lf 747682760227078164) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564827) (lf 8389566549) (lf 963877534855512118)) (node (node (lf 18143888220177) (lf 891809493645049904) (lf 18143888220177) (lf 18143888220177)) (lf 1468220762288046086) (lf 3219847) (lf 702645111196188696))) (node (node (node (lf 10134610055) (lf 8322416680) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 9002758780282980319240) (lf 61026184060967) (lf 61026184060967)) (lf 2056415) (lf 3342663)) (node (node (lf 82814444134824463330082835) (lf 747682759421771784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 1108015258624950304) (lf 65424767508519) (lf 65424767508519)) (lf 7986798663) (lf 783715955963707422)) (node (node (lf 48932092846089) (lf 792718756635082774) (lf 48932092846089) (lf 48932092846089)) (lf 12953559221) (lf 140204310323383) (lf 139648916504672)) (node (node (lf 29140078370853) (lf 138004280049720) (lf 29140078370853) (lf 29140078370853)) (lf 1613961) (lf 3408145) (lf 7896161310237346398232)))) (node (node (node (node (lf 1597573) (lf 819740900531290140) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1130533262130511942) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 48933972254741) (lf 3227941)) (node (node (lf 7453250302387237781643) (lf 95665833902126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 792711602964267022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2089183) (lf 3449251)) (node (node (lf 117110136283269) (lf 738675560435449868) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 9076861030542101807152) (lf 1515577) (lf 1515577)) (lf 62129722466349) (lf 13087244328)) (node (node (lf 1269899) (lf 747687708499165220) (lf 1269899) (lf 1269899)) (lf 12819226783) (lf 2056427) (lf 85768349646864))) (node (node (node (lf 4630618117) (lf 864777996316704798) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 134155989114996) (lf 11611234443) (lf 11611234443)) (lf 119311441649815) (lf 3457327)) (node (node (lf 1171471) (lf 100063880544310) (lf 1171471) (lf 1171471)) (node (lf 106114751783085) (lf 6493992585651732906004) (lf 106114751783085) (lf 106114751783085)) (lf 1892515) (lf 100066497314832)) (node (node (lf 118207768879251) (lf 747682759824424974) (lf 118207768879251) (lf 118207768879251)) (lf 105565532897432) (lf 62129856946225) (lf 810743601377476654)) (node (node (lf 999886538786652302) (lf 1130512369261789222) (lf 999886538786652302) (lf 999886538786652302)) (lf 565315) (lf 8523751489) (lf 105559559241744))) (node (node (node (lf 1543577607) (lf 954862082686615592) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577765) (lf 747672307484590088) (lf 130304007577765) (lf 130304007577765)) (lf 119311441764505) (lf 3547567)) (node (node (lf 18143082831881) (lf 117656066588758) (lf 18143082831881) (lf 18143082831881)) (node (lf 93091568025198314593337380) (lf 828753594659684384) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15638241477) (lf 878288799225069596)) (node (node (lf 18143619768341) (lf 1130512368053829652) (lf 18143619768341) (lf 18143619768341)) (lf 2056371) (lf 134706416615604) (lf 105564056027200)) (node (node (lf 53330676293661) (lf 127555161251888) (lf 53330676293661) (lf 53330676293661)) (lf 15503909063) (lf 3482023) (lf 711652310450946072))) (node (node (node (lf 13355901063) (lf 810742497369554988) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169894) (lf 1062977064535949320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1728667) (lf 3408225)) (node (node (lf 1220629) (lf 891797947497889800) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 9002758795676143108132) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15638257863) (lf 89620801650718)) (node (node (lf 84122774184073) (lf 127553751924758) (lf 84122774184073) (lf 84122774184073)) (lf 12685058205) (lf 1112522164304265398) (lf 139648916504688)) (node (node (lf 88255274378863047984037892) (lf 891820488761327684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1908873) (lf 3277077) (lf 1143997876692320280)))) (node (node (node (node (lf 1597575) (lf 85769423945756) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 1130538759688732742) (lf 22542605918217) (lf 22542605918217)) (lf 8117540287063797563540) (lf 3227943)) (node (node (lf 42334217707533) (lf 819754094670823476) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 1062927584633028622) (lf 62125695688749) (lf 62125695688749)) (lf 12986944728738600517664) (lf 3539325)) (node (node (lf 7822230218758660702340) (lf 882790748511567884) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558569) (lf 9076861042636729712710) (lf 35737953558569) (lf 35737953558569)) (lf 130307833233580) (lf 810742501865848876)) (node (node (lf 85837127663781805736280076) (lf 891802896575283236) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35737953509409) (lf 115457101795695841518534718) (lf 783713199668314128))) (node (node (node (lf 10000343173) (lf 86869740879902) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 1130534364192292972) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061571222) (lf 3309873)) (node (node (lf 81604190059559036492267526) (lf 105561438683200) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12886352044) (lf 6494001593950499291158) (lf 12886352044) (lf 12886352044)) (lf 1990851) (lf 10939662352)) (node (node (lf 118207768879239) (lf 1130512367651176462) (lf 118207768879239) (lf 118207768879239)) (lf 417835) (lf 7986913395) (lf 1144009973803499566)) (node (node (lf 18144022470673) (lf 138004279902246) (lf 18144022470673) (lf 18144022470673)) (lf 1613893) (lf 8389533793) (lf 117656066375696))) (node (node (node (lf 2617368583) (lf 7516815400) (lf 2617368583) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 972852292208558088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1007711) (lf 3260741)) (node (node (lf 26939175837705) (lf 139646433460320) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025301) (lf 891809487940616224) (lf 134702591025301) (lf 134702591025301)) (lf 15906676901) (lf 819744752848519196)) (node (node (lf 48930482233367) (lf 138004279754772) (lf 48930482233367) (lf 48930482233367)) (lf 1548349) (lf 2023543) (lf 116561319788628)) (node (node (lf 53330676293649) (lf 1098975076504469552) (lf 53330676293649) (lf 53330676293649)) (lf 15637995717) (lf 3260681) (lf 774702703892070424))) (node (node (node (lf 79790579942186610048679940) (lf 94565516804140) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318524510375) (lf 738667307118886924) (lf 97318524510375) (lf 97318524510375)) (lf 6510321693) (lf 3309923)) (node (node (lf 46731190542357) (lf 127553751810056) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9076590807967389319204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040911015) (lf 94568939094056)) (node (node (lf 119309428007063) (lf 90170355646496) (lf 119309428007063) (lf 119309428007063)) (lf 4362592287) (lf 974937) (lf 83565568262160)) (node (node (lf 125906229502117) (lf 127556503429188) (lf 125906229502117) (lf 125906229502117)) (lf 59928551661581) (lf 3375389) (lf 7084261378811794538524))))))
set_option maxRecDepth 524288 in
private def p16358 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2d4a07ac19501e9151e2ca8546847707ac11d45a38b26168a2d2c5930b4908560f48214842707a410941a38322068a0d4c1910351081e0f382068407079c101420583ce0812108c1e904210b260f682c88403079c10041b7832606da0dec193037906d60c981b4861f01d41874b4380ea2e62597c071177915c61ca8570816b164c05a434580f22d0a134c33506de0cda131c263068a09a21c8c391165d2f4e165811e968f01ac5d347d583561f52312c6530c490c3e0f4830f168d2f462398444860309ac061427f83d20c2c2818212842f07a410b8215060209fa5d3c1e9174d0f0e1db83c2972307945da827317212f3e0688082843301d40f4830f04312f3600180828a6307a42984b8383ca2e0a298c3090a612f2e1b783b0974f140c5d34b5d96ba0212004c009018503160d580c48d071a6c3414bc9818617a634c85e89783090c26483ff178117ee02d815901da0bd421885fb041d0ad60f282b48d2314b431286530d212f1e12183ff014d04c600481308c9b1a8432683408267057c099410381da056c20b803902052e4e0f2822317252f1632d8bb4978719a40404ba989a6021a334c5e30ca619bc1e7c3b9079d17ae176820e884f07a4298442388461194213413380c20ee421681ab07a604cc33480090d2a17ac05f467187a2196e06186710cd118e626a8bac8c3b196c34d806517510ad610682b50c7218722fcc6990bf12f06284851a860f0c0c1838b88977f150c1ae4bbd85062d425ddc4b5096e00a25c3cb870cd92ee626a8b3e976f13ac2964bb589d60f425d9c4f70a0d2ec60bc8334971b016c5c64baf89a62eb627a850697572d740404ba98cce2daa044c4d30a0d021e28585208003021c0008088974f0c2c10b4ba582f22d325d1c4f116b52e862698b9f89f2141a5aecb5d0cb52e760198442973713bc5ad420f83ca13c41074b9989f22d4a5cbc1e9042d2e561d082b4972709b41064b918cda2e1c1064b8f877210b41e74b8d877213bc21583d297170e6c24d81b897130964128835c970f19cc3114b85897214ca5c1c26f0419110e1db84cd082a0f0a220c44108da110a099c3b907a604cc2ae866a8d1b13bc21883d28bc319cc2f0461f8c3e19c634a85ea8c43004c007814c8bf704d4310855d8d1a17ea298c0790ce10e661cc85308ab3079c02382008a4f157425585588a47149c25485228c5f1a4c3174b81846609ea270c54109c2155a5bfc0c700511fb625387eb895214ca3ecc38d075d07de0f18035048a07da049c093019d1f5e1c683b08f9f1f3c3f981cb0fb11f3e0e281db1079086628182188b9f1fb42df87ea839f173c0e746478d2e191a0e7c1cf0f9e06fc3eb41cf838a073c4004b7d890a2ca25bdc26104d208dc05740cd872e03325bcc5750ae60c3c21e47cd861a10f20d3c191034d048609081df03b607543e64b77812602ba5bac197032202ba5b9c1eb046e00a23c4c77d0ef6070c3c44907920e15ec47d4b5b80b62d6a5b8c05b00622d6a5b7c19b10392db600e84c296d713c41e8c3b907a12da61dc806507a52d9e1a3835904bd2d960f484ff09852d8e33e85d896c313fc035821495bf019c56f4b5f8106185630a8b5d8d36176a31ec6950c7918e634c863896b70ee41e88b598106199633286990bb12d5e40f87c1037e20f25aac4f30a0d0f061db83c096971a643324b3395c22b7410d8ace95d7078c0fb4adf846a025406740b589360e6c2d240b18162004405a40e78396039a09dc393027515c62c984930ae2168a56cc18d070604940d741b9832606e22eac593071e1692219c4330baa182a46ec5b90b5223723f4c8410b5620f23e5c5b9103d173e0ed81d503961f2a2dbc7f30fea16ac3fb43b387660ed645e88b90b5622ea1d9c3b311ba16bc46d43b38b6e170446f41d98fe61fd42e087e8824304843e781d30fd104860e781d91031047608e801302410d0e1da83430765173600685cf0b992a6e15b8b328bfb1a5c2fe41bb80b2016c02a805301ba037c0dd8a9b15be2b641418b5115d506ee06f80dd00b2016c02a805303762d2c5aa840316a22a725a9c1e916a52d5614183e315392d4e184821696a307a427c8214969f15041868576969b03c40a845a78b26169a325c68d0c952d2e2018a9487970eec1e549498776079c02780288d171a6434549479292251c23d46618ce6198230dc69b0c29174e2a085768503174c30d4097832e025a13fc28104fe0d72304c40308020a52089c1130c112d262c9821909fe140c2d34b478a06085a5a2c0f10299044e3508674821304240898028834b12140d241bb952e100c56f40cd8932064c06681ba8a63164c24b85310b492d0e0f4850504312d0632e85e78d2a179a59dc191167517de34685f68d0b1a543424b3f8a82155259ec69b0cb519c62828216800f001c00084c90a360f0434286950cb918b634e862c8bab17543384b3b86e6069a59cc6610ce618622d0c5930b412cde2538574966b13ec2ba4b3386e20eaa598c1eb03da0d722ebc5d70be6039a300c69d0c012cbe161823506ea0d72596c27b067e0bea09dc193027606e233ec6990c39172e2e5867d094918de34986368c631a8431846a5832606ea33dc6a10c11183e352867b0c1d2cae0c5809b033e039c2f7c6010d3a17ba0d2c19102220692594c1910349143e287835908f5) (q (ReplayFast.packedGroup 6 0x13341cf8b1b164a2c14114807f0bb62cf430d81f905a62ae40c18be8873f2f0453c8033000608b45b185db0c360b3c59c41e197922c8a0ccc19915de06ac1cf81e097932e4c0014b83978229e401984130785106e022841b0795291e5e08a79045a00c406c805500fe176c30d85d9169607e425084d1163a2f0453c8055148d2ce65828b2589b22d52523c3df1671143611f87a88953143411d43a996aa000a1c8c003050a13fc591821316aa000c2548533092e0e542d142e185060aea0b6c02d00aa2f3a02ec04b05c22f72001cb23178229e40b68b170006038c5774003964a0ea458f816d162e017400186951621000e5c18b1d164a0ea458f84eb178229e4001805d148e2914038839116e22c121c8c04f07212e0e59283a9163e13ac5e08a7900ba00cc5ad43a98806000a062c4ed1705000e0b68b17164a2f0453c8aaf04e203640018b1b179219f42f483a916222d0c0628ac69793000c58d8b95178229e40b68b1701b2015402e85d901052e565e08a79005600c40178b051572193e26c853985b6081a001cbc114f205b458b80d900ba2c9429c800300662c741f88b2102de193c2ec80008c9f2f0453c80d904e201545e443a989da193a167c2cf075114e60b68b17164a01741388bc114f2036402a8b630bba18f429c8b9496c72f040418a788753133c0fc416d978229e40b68a8f07c62c7c5f68b2509d62f0453c816d151e00b402e8b5a857f1364283416d978229e40b6802b00622f94582416d82da0afc02e8bc114f20ea45888b630bb202125b1cb2509da0afc02e867d169608341398aaf08062ce61e88b1e875305b415f805d164a2f0453c8b2f155e02142ec8b4b17322f5a15fcbc114f2016402a8b11165e2aba12cc417167105b65e08a7907e62c840b68aee84a705ac577421796c6083202ecb25178229e45238a4500ba003c5918253151e011c582821f045208ac5888b17163613e410b83a904b20afa129cb230056003c5e08a7904a62c5c111822d0452037c5888b1b160a13e45a1804b172e2b1c55c82eb00ae056407680810bb217e409a83e3163e10b4332c3f31641094e591802b001e2f0453c82531622087c582804b15722fbc1298b1109b22ecc58f84ed178229e402c83f3164205a43324bef978229e45f6c0dd15dd2f161f38b2084a72f0453c8b2f16a22abc1358055012203445e28b1f04a60c160408bc90bb1094e5e08a7917da2f0453c8b4307ce2c6c0b78b2080bb2c9402e8a8f178229e41298b23060a2c1410f822b16222c6c5a18bed97ce2b1a182cbc114f2291c52284d9040e08141ba8bed158e2fbc588822504462c6c58b824f06092fbe03a8390860b2fb45638155148e291416c835d074e0c1419b4bed978229e40b0815916360b6c55c425384a62c7c1f18b2297d3110c5904be38a0a0852129cbc114f22f8c557825316450a1e127835c84a72f0453c8a47148a2fa458b8b2f1622087c1128b0516361364103820504a6093c16c835d050e0e9c15e4be9978229e45238a45044608a45888b0500e20e425f1c02d01a22f82332c66507a104ce06b8aee80bb2f0453c8be3160a087c5888229162e2c8c1158b1b00622f0453c8b2f155e01545a18ac709f22c9457780d702ba06ac5f4826b02662e5c175805d17d717640404be996862b1c5e08a7902ba2cbc55780d716a201e458f8aaf178229e45f0c05517c12f9e0ae8aee82672c945978aaf00f22c7c2758b43158e09ac5e08a7907e62bbc59080d702652f8e5e08a7917c62c441118b1716462f9612a80be97c72c8c26c8b9e97c32e64332c665010103160628aee806b00d411f8aea97bf00e416681f897bb138c103413188c610fa05fc4d90409017602e85e90bf204c405f4bdb882e0f0a59cc4d115d62ce41e1439189f213645cb8215040e0e441024bd989ca081a5ebc3e3163d2f5612a820497a701a40be808e97830fdc5914bbd893206e234cc03b078607e42098bd28d2b13c4032826f0d310a3e14786948cb70cc41d5406180c22e64138865a85c70b0c17140c580ba03125a0c4c9012200dc12180a716820f025dac4d316a92e4e26a8b5497230e541ae4b8785be10725bcc49b0d492d8626683c2969309b410640c384da030a595c373165126861c981b4933f0b1407a46a1850a2d820dec49b037911ee4cf89a108f51a7624c81b68d372e1c107461f80c2187a34cc62516d5187e5b584f104da1892061c0c30c3e0832312c66f0c4a083234bc2850d2b13fc10a469389320e6c352468d8a062de233fc369165519ce2758b908cdb07a45a4450f8b2e143a32bc03d011d194e033808e8ca314dc5e0464f80b22e4a2f5c3b90d19166e03285ea833b062c0ce41ad831a06b20d8c18d0361162e2c5859a83f7078c0fd41f583c607d20fcc1e303f1067e0c5819e8343062c0d043c5876e0f120d9c18d036506be0c681ae87a70ee41e9420d83ca08322cfc58d0b3d181e32b86068bc7194c2f145d18ce61742321c6730cd918ae349862a8be71a4c2f946418d2e1902314c6970c51172634e85c881df1a8407746118d42190a2fac6950c21179634d85e4801b1a6400644a58cfe12921a0c65106811726327834081df17d4077400d8b9200322e8c5d100192e660308bb4841f01941074b6183d22d820fbc4cb03ed2dae0328b6a95370e2c54d4b5380ea) (ReplayFast.packedGroup 6 0xd1c1ac82650e3a1a443928b250a6e037c3da473583362042398c72d068e0d64132871d0d221c9429b8b25122e238c114834706b20994428472d868e0d64132871d0d221c94592872d122e1cc410d87348e63132c29b802b0322064c57586170c7a2c9c4878271101620b415981bf12291cb638e8043068e0d6413286910e4a14dc592819703261cb439881f70c2e1a1431e8651100a033c49e480584e20354159473180862d444ce472d808614dc396873113391cb6021821b100a0ffc39648058a6e21fa392cb25125a26a44028905008628141ff884d04361c92402c92d032208a4402899512c601345aeca0516a30ffc4264995932a24b2348c71d068e0d6413281950322065c4a4804b0d222814496896307fe090c5a4c80d132b066c4ca472593862d445194691832e06544a4871d00820d1c1ac82650a1214dc39288e30d221cd648c821509f2249a348c2230d211c9629b82430e4a1cc61ff887e8e4b090c47a87250e5b26cc10a84f913fd1c96137822310911a4613784ed00b21a44106471d868e0d6413287270e5a0d1c1ac8265032a11c41a781970e4a2c9438e829303d200a42d287350b521cc238ecb250e3a2c9c23c819508e2065c59181e900520ef42044b27832e064c0674b25964e2c944954b27847e090c4d34b23964609c413689c2964711e4238846b08ee24dc13789468e4b0d1c1ac826513b61c9448d472d868e0d64132872d13b6246c5918725933209140ca81970e4a0ffc4e683bb005207a44d783ef11e2087c37f4b23868e0d6413287268e5b0d1c1ac82650e4e0d3c1a3835904ca2c9c2028291164606540cb8b4904861cb438e802907761c941ff89b304da24f25a4c919121e245c13682410e391cb65918243068e0d641328b23080a0d3c59382910dfe2c9c0ca819716ba090c38e82a30e5a2d22393c195032e1c9a5aec9190436245c05f892696931cac0144727840a079c25680288e4b06540cb87250e4e00a25a2cb45043608a44774b45932e088c4764b39934a086c4de4b23868e0d641328b27032a065c49589c1164600a40f389a7047e086c37f4b23868e0d641328b27138224ac1dd83bd1406285401b84f100ca2c8c4d3823f09a2086c57586130cfa2d242028944964f06540cb81e9005212b4593892b167208144d34b39945e2ce411483f712052ce611f8700964f2c9c120853b0e592c9e25683bb164e090c39383ff040a2672593c205122d1c760ca81970e3a1c6c0144b258482245a591c4ad04092c8620189208fff077c3ff4b1f85ba080a050c0a1033d1dee23f819c83bb075c0ee877a829305140a48028963b103422a841e81d70a9c03e80ea89670e4c24a814b0371115e25984a70ab50ce623f81d5162d06de24a813d036d093624a813d0371092612683390491044622b8110963712445e88408962f0da404d819e96231ffc3ca81c30f451ffe0ea81cb0ffd2c2624b85a284970a6c119824a8223044420f4b058a06084a07ac41101e92bbe1b78333075d2b1e038821095730e3c1d74aaf89261752547c4df0409078626d81e10a4129e62598b848c1f0c2403a8b448367167c30781b2948f125c2ea47dd86e62df216bc33f05ad196e1c4865a8fb70ccc1a147d58c8e182a3c0c4ff04251a6610f8b088ccb099412f84df040d185608782e688370dc415b841a8beb082417c45f38c6e192228cc3890761067607e819c89731464412441b87160ec21d4c2c10c9908060258200873f0e2419883ae81cf027c05e829d0362039c1c8c5f30c190d06268803485a7059c5ef861500010b3e278820c851f00d406f8b5e837702140dd800081e309ec31b83408007000c20280f0851b13c45b84253806605bc5ae8442833310645b0413380e20a3a078cbc114f203c458881990266087c146804b1609078625c855a82672f0453c8aaf00aa094c58e80330266020c2ec8b4b01e22c44001840103c10a360cc80f116222f0453c821f044a2c1458d864f1645094e1f68b22805f00bc5ed419983322ae2099c133155d06665918bc114f206640b48664833303c45888bc114f20e7c582821f005e2abc02a80850bb22d2c2ed8b3d01e22c440cc81e196d62c7a0cccbc5178229e401783a9098a135c0cc4133978204cc53c419997b62c72078cbc114f22abc02a800307222c5c06c8b2301e22c6c5ca8b4317262b1c59381991572056459c8229099e0b4c03f861503f1066659180f116360e4458b8bc114f206d45828229033106d6025864e83332c8c0788b1b172a2f0453c8aaf07222c5c06c805516be000c59180f116362e4c59384cf16862b1c5ca8bc114f22bac5f381e107222c5c00187dd053e1f6c1468b2301e22c6c5a18ac703c22abc57781b50fa903c60f08b23178229e45578391162e036402a822d164a2c140188b630bb6177459e85f501e22b1c0b08b21148e2c7416582cd09a22ae45c18199023903c65e08a7904a62c8c5e08a7907222c5c1168b25160a00c4557805501b22d8c2ed861b059e2c9c26a8b3d03c2291c1668ab901e2106c5478263047e1e0220dc41b008a2c742688698971f12543524b2596460e7e592800283c32c8c0f0839f16392c865e08a79045a036402a803116c617641f88b4b16420f7c5c78b1e873f135c1d441e182aa2c8c5e08a79155e0e4458b80d900aa000c01981e1164e))) (q (q (ReplayFast.packedGroup 6 0x28ba006c007068e0d64132871d001a280c495802b01f2269c0258a2f140603e44d3807f09b2088c5cf89c080ff280c07c89a709b2258403f85db0bb2177c59e8b4b0c96066452083e3142a2dac4e084f904062c7c5cb82cb13e20bac0b381bb87420caa03fc0df00fe020c512805b07ce285207cc0df04520d0430c85e101f2285402d808281f308a41a086190bc205b42018944801b24ac0278b25001901fe0b481ba801b010c48180df009e269c114804d12c200ac1e483c7001a176c2ec861b16962bac0fa84cf059628bc52083df07e228545128b8d0ab61504522400d8002020c0b4805b144a0f7450a40078e3a0d1c1ac8265001a01fc003804301f20fdc4ff40f984860ffc3d8884d055e21fa003c00d00fe03e41ff800681f30acc47a4007800e00341a3835904ca01fc121840511ca03543d840a387e623fa03fc4e911c500d620f841710f50036003800d006a10044904035801a001c38e8405121e249c279807f00560364493805b0106176c59e861b0146245c2658034814706540cb89490096247c48884c9005e0fcc492407f924e08a415f8916806b2c945758916801b001c38e803508f600342028940801b016c1dc80df048600ac048843713fe013c02689a512ba078c11481f70c26185c30c800d0bce178405180f900fd10de06f843688f7100450841c38386263a113c6190bc206ea01ac71d006a089a053c54f110100d611484cb006a185c2f380df048600ac23d80a7000a0a3a23dc02b07da0ffc265822907c60a3c02d89f6844f089c121807b068e0d64132850f168a11ea287c2430e3a0d1c1ac8265032a11ac23b81971292012c26c850f0a362c7c2128537044626cc4a789c507fe106443d4537909a214c28988508a37090c4d889e504462d42287c243068e0d3c18b822d075a0e84425422784860d1c1ac8265044e08b423dc53b10a1089e00384f3057e089a21bc3ff1681089e4cd8ba7135a0fcc5c989a30af626aa0fdc35508ee2e9c23d40078e3a005400b834706b2099423c8471069e11ac1aa84770a1e1a44149800703f608a4116851b044e26a4519843713e5146e1aa8477122e249c48e843789b213e45d3851a844f11ac23c871d08e211dc2878359069e1a44149800703f608a41168227052a00ac00a8017068e099406f84370a6e0ffc392453784861ec2296c19b131d10de21b89ff099219441ff86870cc20f0221bc4eb0772090c28484f9086e266c4f284d9099219441ff84c30d021c8c29e85ca886f13e41aa847716862e9c21b84d90a37130c23dcb1f0a8d10de23883cd08ee11144ce896b135a0ffc218887c844f013c1f689a483f707ec11382b387da23fa113c1fb11c60d1c1ac82650e3a1a4415985370a1209ac47a86510d021a2c5db843683f71c740208b2500860d1c1ac8265069e1a44149800705660644238847703f6179448f822713fe27945a38b4307f2282c4b989fb087e10bc407887d013a1eca0fdc359069e1a4438e8041164a11ac23c803f0a6e1424003829304d600ac1a3826508e211dc0fd89170ca21a04345852d09d6182423d41fb8a6e089c0fd83ff09d30fdc49341fb899214240c8880d0a361a0434386890d161984140852d078a07ec27384e902022e5c4a9830b12d10ace0c8892d120a090c021803f140a258c1ff8b48800f1a4438e802b000e0acc2f2824109962bac309868b0c7624140218a048c7709ac1ac834f0a1214dc29684eb086e010c30489f6886f0d641a7860911ed0ace1a3835904ca09ac159834f052a10dc31d85090a6e18fc47186510d0218243458bb711ed18fe020891701c225fa31dc905008226a221bc4c90056090457586130c2e1a2c342843716a224b221bc5090a6e14b432884eb16410ace01584370a6e18fc47180430082247c592891709920acc575861b0c7518fe29b8243056618ec341861b0ca207dc2f2c5e5009e010c47645e591ea01044ce4437925a2414121804316b9001e1ac834f0d220a4c14a826b0e3a00ac0038b250c7e132c57586130c2e1a2c31e8437056614dc49684031432016c147443786b20d3c13580df125a182428485370a5a13ac490400786b20d3c348829304d61c741a38265000e037c49686090a1214dc49084eb00b614b41e886430d1d001e0258197032a2524135802b000e179421b4621861218822f2c537032e06544a480830bb6177459e863d0566090c48f8911099200bc49283f3124d10de4968a0504862d42003c197032a252400280070002176c2ee8b3d0bca18f421b892d178e281221bc05b0a6e0acc121891f12222484264802f07c22492003c05700b6065c0ca8949032605543968007029e053421b830912aa059c4f3443780ae001c2988731086e059c0b78958800f14dc2848913000e25ca398c5370a1224744f2800784860ffc003472d80ae016c4b18a1912fa059c29889f28e4b100c4fb463f805611e4238846b08ee2c9448b89a901be14dc159863b0c7e1a0c2f08651133a01344a6872500fe016c201847a8e4b06540c9815502ce05644cd896b06120532348c6910e5a1cc439a834706b2099438e87250a6e2c944284735968a085427c89a48e631cb43488731168a08a410a84f911fd1cc6398872d068e0d64132871d0d221c9429b8b25032207dc30b86850ca21ed447a804d11ce1cd447547b58e62) (ReplayFast.packedGroup 6 0x280c0e089a709a200ec2ed85d9167a2d2c5ce83c3171a29042098bb91489075e03d822703ee111c1fd8a15140607044d3803b04e2075c14680a513820c3c52241d780f6089c0fb844707f60a044a2806f03ae0992140c0d7132509c60e089a7043e08ac4e08b4313e1075e1138a1500b607044d38b2f1382087c27881d684cb07041ac83470322098405880048383070450a822787c628ba0e0c1c1043328941f98a2e8383089c020890300b6012c4b08047125600ac0b482190382020210cc22700820f340fb844707f6136448182190bb1089e113805d145e0fcc512822703ee11dc235841f09b2081c16e89f10b062cfc5224227945e0fdc48183e3142a07dc50183f3144a13645208b9d0cb208665a58b8d175a29120fbc3ed145d075e0cb8193019e09ac14183d10c4a27020e6c04916e9070606e8992833706540cb81e900f200a20b3c4d100762d7c57540bf8322064c05f81910326059a06ac5b30b8e1eea061c07917c502fe05f878f039a1e5a05fc1d703821e9a051c9bd0446275a03bc005001e23c403b88e500e223fc1a38359017e099448188e30486101447788f106b20d3c482829304de028a05fc8ff000a01dc472807300e201bc26988ef11e20d641a78bb5120a0a4c1378bad11d223bc47b8471069e0d5423b890b062a111421882f5111d028e05f8b45109101de00280a311ee01dc47488f100f223bc136834f016e0d6414880d48147030c05188fa81ab034c0c988eb03561e7a061c0b711c623c40698005001e0d640c8834f11d6035403a88ef052209b40618793168a08840cd88ff11e6193c47340d5888e0f342388477032623a421e81ab085a1e92061c00511e213c4471809101a6014c06140d381aa00140fb891b01ba034c4788067127107de07180e101b6238c033890e81ab00144c1891501aa037c498806711d5070e0c881930d521aac0e086b882cf2c443db405f895a12bc014400d80be030a002c00503ee249c0068359068e079c00a81e904be059a002c1f7124e00340e1822703ee249c002800d06b206541a381970d5e00a4020825f0a1a26920e1c1f7124e00340ca8191032e064c10c802904e21aa435581c30d7909c615786e7013a1d6a10cc00503ee249c0068359068e010401f825f134a257411f8219044f03844c74219832214b43c841fb833625720fbc3f7000907d6020872682db250413689bc82cf2ce44d2823f032a065c37f8701005105961118ba2823b2e7c4da4101935227cc0da8962800f100c4a04005801a001447f810106b2001c1a78403052a04744938941146609c406f87aa823b088c5f189bc820300140068927000e0d641a78a1102020a4c5198a1109d623fc06f802d131e016c0c98b5b07a208b433789ed0bc602040aa816502ba25743078976823708b44f64101800a001c5198927001a01845938940800b001400383e3010d03e648c89c3136a018449b400586b200142698007069e2c9c5cf8292818300b4019891e810f11e42388408800f00140038ba9010d029e018802d122d021e0028007014e003449388ff13fe00b40608087134a0d0426886190bc20a3c0b6805b01f1021e26f808681f3284420389408183142c1118229045a26f44d289ed03d213fc26f872703f6005c2614007801a0d641a3825f020203e4493823d000e065c0ca894908020fea052c05b16b22e32003c0df005a065c0ca894913fe1004508805b0182139c01a84fb09fe012c51d89bd12ba088c2fd808312ee17640038b4b08520292060c4011422016c06f802d018228ec2778b9b044626f40998215128209ac08d40c1880228441db8167023a03020b3c223045a26f45d389ec8183016c06f802d010603042ee826b0c7a0ac208ec3a3131d0306016805b010617642f48b4b0bb610144a08b5b079e2dac04880c1094626f42e68219025625da08dc0910ce103e62798005068e0d6407c825e820300141a3835904be23fc27980f989be141a053c4dd010d018604880d500c1029602d83d280a306540c8846b08ee046c5c38118801b275c006803501120012026c22502de021201ac195032e2eea006c00509a6246c1ac8347069e00ac1fb88f107e6274c04484b109e613e427b84f50a4226bc14989cf13c6097c02c800d171a012c33789510bc605a4040400d832e064c06880cf1271001e0ca834f06aa064c0a7815302fe0c4a002c34706b2099438e800713b6246c00289cd001a0fc44eb400d808623c4026895113a605a40278999048a00ac0c8847108ee0034115821f078e275c4e589af174e2d0c27c89e3087e25bc5cb842f101e1f844418101065e21d2006c22703ed0016003891b13b61c7426483ff006a09144cc804b12a20104478802b0782197433185e70bc6014400280dd130500160408005001a0292028c04b12a201044788165130500d6003891b13b60ffc38e834706b20994028804b13ae0fcc4a883bf08d611dc01a89d280a30efc003891b13b60ffc38e802b068e0d64132899901f223c40288167023a045c16f887b014e277a0b3c8f113320ffc4e5822b109904761ff84c9023a05540bc896f1306015c06e8bab078104761ff8193105e13240c887df023a104c1e28663050207dc10f89af0c1e25bc093816310fa11544e940f98322203401f8951001b066c4c14007800e003403fc90307ee)) (q (ReplayFast.packedGroup 6 0x2cf430d83c3033207e42098a3705960782043c03b0322065c5088087134a097402380b2810f07344ff8b75008a257404380a781c6263a043c4d100b600cc004803b0326020c16985db0bb227b459e861b16960f0c0cc8bdb03f2104c51b8a210596136c2ad8541147617ac4bb817f0c41018612e80b280a300ac5ad402d800a0184038805101a6275c5088927137a00b40b2406180a2284401d89d71282249c0308a33010e137c285851c810f0144002805301a600241ac834f03262d9c05380830bb617645a58a110772021c148807513ae2694493894112ee078c147823f01221734250882902560f4a051c935173226a2043c9d701a600243d58b6701a61ea414f87ae80f313b4062820d04e624e2028c9d7000a01cc03c800902da0d3c002807306b201e414880d30f55002601d800900a2021c05180dd006a001403c8051010e037401a8005014601c406540dd93ae08a44d240cb810e11e423880cb0811021e02880868197142c028835508ee028c27f80cb16a603741148a11128225dc4d2805b01b2137c01a8005124e007c007802d01222d9410382db05ba25742a3815904fe09ac18240dd80a2275a065c11b13ad01fe07c89ae80a3022425884d30a3900d602381c2801300ec06e8009006a2e845d7805100fe032c2bf89c68197087c2bf89ac80ff26e410f89a280bf25fc10f898080a3134c12b80890962148201ac4d3173e00d406e84d300a2017c47488e711f6056c4778471069e0d5423b8bad087e0c5448582f5085e061c3f3405f806a014447488ef01ba23ec269835908e20d3c1aa847700fe055c5d6843f062a242c17a842f115a017c0eb8bb5120a169c457852b111e032c14b405f8e9a1d3c01a84d3175a242c06e8197001e141c48382df08ae042419a4051806a017c028815700ff012c0e0405181ba134c0ca847108ee064c5d6817907da0144007814f176610ea02fc3ed006a239c06e88fb08d611dc20f88f5082e00d447d84d308e20d3c23b8bad1216141c5da84f7120a169c47b843b0856167446540098076037401a805f0012137c0e082570096011c58f802b009e080c16588ff144225744938a3713fe05a420b84cd005e197c2fb852d0209002601a88ff006a0574004800f00e2250403f80d102be249a03fc0dd00be00d40ae807f12ee28840048079142210b44d2803102c6015c5e1400981ba017c01a815d00fe25dc4d280311442058c02b8ba71476054c5f5842f02c6015c5a585e90bf22e3450880c3084e09ac14182eb1282002409a4153806a05740c881c912820344493825b016101fe0ca847108ee064c03a830f061214c421d815280bf00d403f805f13d901fe01a807f01ba070412b8047001e00ac34b82e111fe00d403f89411466015451089ed124e05bc04880d101022f842ec8a110bd20c04061407f80fe23fa0abc15711da23bc10e88f282bf06440cb815e82bb086447f407f80fe27b206ec0dd07e6263a0abc157045608944cb41579362087c4cd40dd806a0fcc0e981f702ae003c038807516ea070402f89ed01ba06440c9894112ee249c0ae81ab0efa1e3c0c181fa82af055c0fb40dd81ae037448741f783a60fcc0fb8219937a087c4d241f784ae148a0e9c3f3010d055e1f0847908e2072434b8408810f00d447f407f844a26f202fc8ff0456269201ac03500be055c04383f700fd021e1f2805f0d4201ac04381c9832e064c14180ce82ef05dc047415f84b602b201ac03507ee27b202fc05f006a0d641a781930432057c033806b052207244b889cb127626c406d81ab04da1e7a0e4c15f006a0d541a7821900d60c44033800f00be0d1c1d581d30392064c0d581f7040b2dd406941f78f460c7c3d041c9926e088449c41c389be0974102415f800a00f40af8195032e070c01481e907ee07da0e1c05f069e00d41a383ab038606440c981c8843301a4002803d16e9017e4c7805f1742260202fc035130e088410e805e83af06540cb874d0e9e00a20e9c96d044208744b7815712d501fe4d2821d1379017e4bf8157130500d603f81d700be2e840f481950322065c0c9808d006a00a45cb8331131e070c0e4c1c90dea074c36b41c9837e0724370405f87ca017a0fac6e3037e1bda02fc1d700fe06140fa83f7131e023402f8219032e064c067817d08e211dc21e818106b206441a78405052602bc29082b7017e1ffc5108a1112ee2574493842d16dd07d61fb807f02fa06140c0898f07de11dc235841f08e210f44a08a21032628444ae89ff12ee105c0d5842d1071075e045807e82bf09740fa407f82be01fc23c847100ce01b40348977176a10220afc07f08e211dc1fb815f03ae25dc18683e507ea10ea0ebc195032605344bb415f832a064c0a7897682af01040e0407f83ae00fc021807f044e055c0af83f912b901fe03f83f9131d01fe1f2807e82bf057c0ab8958844f064c0c881cf0f1101fe2388477024610f4235841f131626344c4807f1295017e0ca819700bd08660ca8197097612f401441f79672275a0ebc3ef07ea0fdc1f2805108ee11ac20f8471024610f44ae89ff142201fc51041c184ae2a3a03fc42d082e056c3f7403b80fe08641138a1500b601ec0fb8a030382269c01d844707f6075c4bd816304ca0214040821f045227044ed8b2f05022512132c07b044e07dc22383fb142a) (ReplayFast.packedGroup 6 0x20dc09cc1390d390a4657d869914e10a3e1ea843c851b13fc2994287892e16942d1852f01dd07e643685b110d1078e15082af1129025e0548096805f0db401741e183f2182a084c1e102120e3c0f1410991ba04220f0c1e1073206ec14388bd0b520422029c40b00a50a1e0f08375056e0ec2140c5a910d907e62fe817283c307840f1c1bb03f107860f081e284eb06e403786a4822b0dd408a80ab034509c60478657007e068a135cad5152e09cc572425d88c6119c204425b854a0a84434423d80d205320f0c1e1047a042415e827f065a1e042d088dc847b078411e832d057901861ba812b04aa0b6c030423d847a078408482bd0666097446e821504d6099412d426b953a086426984d5153e1664550426580ce033c008865284bb237424d80b5080a1a9212dc5b90fe62254458807d0412295a12cc209116108f61138108842b16e40b340718a0601c410a42278b7221a2110c5b90fe508662838b5509ea1682109c529148d00c601885ef01c9083644a85ab11310816102822b044a2b22102ca57043a29520fdcadd044a29820f0c1e1057907e645c85b90211070629485a4830f13ec53c8574821306ec45d818706660cb43fa886b00fa07040fc838b021107e60dd88bb030e0ccc19681c103c70dd41d84109912e06b41508108838321ac3fa807d11660c5c14c82b7074e225c0d688db070208bc313867b0c62184407181c1031f16c446f4187837622ec1ba818707120eba0c3c1e3107e061c0dd88bb153622cc4358897035a02f41508323031d061e0f188b310d606ec45d82b70646061a0fbc781160a16820f1c1bb11760e340f0c375075d077600c80ae83af183405e863704e9074e09282fa839b123c56c41c984fe1e041a28211158e01d603a8b1a82cb126c1cd816481c71fd444b883f01c622ca0d6c1ad1165070e1a982e88383126c05a804903721a94294855f024602dc59641bd86960b1406486a482bb19ec05e815d08be06c20ddc5bd0b8a236a0c3c897107e06b405e8186835b21ac104889682bf07b40af41ab8b2e08e41ae415d831a19ec318815d0c99053e247814e833b2214065881e82cf059c44a419b900202f440941998bae1832064c0c916fd06561c281b0831f2aa45638b0681db02f41c280ec830f2a645638ad682ff126c09d416d82160454014416986fa0dfc4184167817a20f20b2c66d00e22de20b1c7630ece130a0afc2c50051057613a82f3035903be2b780ee82b7224c42c82a1152e056642c889311562b1c0aa4157974a0ba20aac20905422b520a9c2c706b9053e05e81b0829712ac253857682570dd416c8286823b00840a8411b8b7a04462dc88b88213296456a810580d60842080c49b0736169a07cc399111903be2b584c281db12340d840e7816e1a92071c0bd024a06b206ec39306b9011e0238bd481a704bc24681ae8197120c58b40c1870a039a043c07f010d013602c804c817f103408840b383a21dea053c1df03b902961bb861481470d940ce403980722f6a050c18f01dd01de1b4807680630db4018409180720662045c0630bd502261b981a4810f126c05a8049027613ec2bb407f871a093203cc2d7048d01de24080a080db0d8415583a4805f1204017406188d206a202bc14b1341014e21981ae80a306c41c880e88093126c1cd85a28063120c0cf402f813a067a015c39b0379001e17f833b05f900060038001005e23ec03b800903222dd40e680b10056011402388f5047a239c12c88ec805f00c40178031000e0024238847700da01ac045806700d210f4102834f06b20a440c987ab0efe1e743d6812712de25b4136892e800f001c1f4800700020f9c47f400787ea001a018c00f007a0012016c0650ce5001e003800111fd001e00083f911e20024016800709e6022401d402d974200ea003c8f7120a1a54477400180020f8c01d8001005a00c4024800700122dd400280d300a6020c2ec867d00a201c44da80c5080a2862028c049007600040168b750062034c004800500a6020c2ec867d09a62ed450c80790239012601d8001005a0124018c031006606440cb83ed018201844ce4049805a2dd4024401f803e2db2024c03b00022ed402d800901a6020c2ef864b0bb22d2c33e85db000a0ee4003802d00760004269847906b211c41a7846b08ee012414a805109f201d45ad84a1094613ac496894712fa0a3c04880a30b9a081c076821305960404175816103750126069800500e20122028c3cd00fe2c8c167404982ca2d6c27589c2800f00ec01680070002134c00483ed139a0fcc5ba89d30066273c06980a5175a278a017cb75000900b6017802d000e273a016c00f005e00ec000800900b62e845da89af13ba00b43398938805f064400780050092011401780b1047a011c0158009068e0d3c02880e3076202fa028c98d129625fc12c8988805f0fcc000402d86b20d3c1498b26800f0f8c000c00913ae00044de8007142200b405384f100a100b65ba802c800f00b400089bd13ae002402c81cd13fe00cc00380830bb219f406284011465000601689d7039a27fc0048193010e0ef40cd8045008e25744d284d1000e0b4c05989ed00ae25dc310815502fe000451085db167a00ba003c0d9000d02ce01689d7039a27fc04383bd0336011c4d284d1008a257401980090076020c0b385db047a)))) (q (q (q (ReplayFast.packedGroup 6 0x21a02fc03d0042093c03c8371031e0e3c2c9833100be0d741818b0880bf00f40108255056e078c0c98915013223ac13289310336085404e88c08043078c018819d031e00f415b838f03ee03c42c9813b029e086425584d709a60fdc057802100be23aa057c15d015e03440d040af9526087c54a4021815e2e2200dc0210036033a0d0c1dd14fd06760c7838f1612063c24b81e3007a0adc03c80f104fe04ec0a7818f06620dc42ea8bb5033a0d6402f826702b223aa0cec18f0b2600f41c78079056e03c409d814f0432135c2ea8bb506620c1c0f1809907ee05765288a6314ba293c10a83ff1181053e54e8215028504ee0c780f9892e10142ea409980fa088404c40f1831e02d4202869280f3063c03c80ea804b007c01280ce81d70e6415e40cb85920d7203cc18f007a0dc455c406b81e601aa01ec03d012901ae2a182c8807b03ac0c7838f007a2bbc03c88a700d60aca03cc18f071e03ac01e8aef00f2236c410888705620ab40df883f009202d424d86930abe14a409d81b9016e22cc09180cb112e03ec435808703de12ac10c820315f5032e1608365031608cc1c0827b01e218cc31a845d0c0218b432381a1048e0b3417d4079807a01ac2dc8b5680d701ac0c7838f01d62bbc05a849b0d2605540dc8133068605f404384ab0432080c1488226807b063c01881e300f200f443b88a7102a0dac28a80cb01361814317824b01f100f60f1803d0062053c44382b103de0574541855915950576084818e82ab03ec15d414f8b7201e6018818f11b622944428079068604261cc82ba80f30c5c03c81e302aa1f2a03cc1e3007a00c446d881f114a22140ce828906da026c30286030aa218bc320807881d704241ce81210062078c0a785c103b2221c15880eb114d042608488bb1172048440c88790062078c0aa88a08213063c0848399039e078c01e8031031e0e3c15d834307620c5c1af823110ee229c40a888d106608cc065815d0bfd08c60a781e3007a16e444382b103de08c20a7c1e300621fcc4528325029d04260c7838f093606e40248295021203ec1348342852b063c1c7849b0372012415d8343076209a61868268829f078c01e88db103e1fcc4528885033a0a241b6814f0136181419f8294857f0aec13c42b9902e06fc41a42b3906606fc40a42ab900e06fc4154293906206fc409428b8fea071441f4155855e07bc0aa40eb83de0abc03e832501d5055628a8154851321a40f78884833b067446d42818a9e228a118c86b0fea026407541c1824e2352075c231038203aa09cc0c9027200a20e6c1cd0c16191c2b281d284fb08cc1b185c884f30dcc3eb41d385820c6c0e9426b86ce162a088c4910221096e011801d019d09262a988cc83630e3c0d8423b87020ea2106c54508220b22057c2c90042004c05741b186e20ec20c7c8dd031d03ee05a82890d25028607d80a082bb0e1405e803102ba06c41ca889e83f313dc261418f831e236a0b8c1710c05010e145804283c7089c43541d789b2081a0e0c6290be106ee13e833d04f105a619383290fc9034e1c180d2829f0d9c0a780ca82ab026c12480ca82a7013c5ec414f81fa180c32082d4828f004c00d808e8287225c05e883e8237096c0f1885482230f5420441098d260e5c1d88289016900c6084803111b60e640c7410991ba0e6401841058fe601f443440ff8faa0bda072c4df0a3d038e0a38143005101b62ca815280d700f442782ad10d100f615382af110900c608482d7052600c419682b9130a260c19782c307660e540368a59023600f444b837706ba09c400c806b00ce08ec297826a807b00f41588a8280630b5c018814f066d02560dd811080db046c04c403182120aec018838f179500c6018836f076500c601883b280870254254403180da042416b8293066603941c682bf0086118c13a86a5016e00c404f82d9118100c610880e3149e2a0413881ad00620b12021c1a700860554158404381c6293c0828bbd15022f4c03481ad002600fc021815114f62c742d480fe81cb0b5c19981090526039415f820d013e08cc0e082d903ad05562d482aa80db01b41d9409983f21fd201ec657007a0064056406d813201b41c682b30761038e2db828103f101b608482d705260c5c072814f076a05a4167836100da195433d82df01c608cc16382d2829f04240dd82b902a9039608482d705260ccc10682bf0b6e08cc0a7836b01ca1fa2179c54b0b9503fe41187f701fe233a170c60b02e317f40b842df906222643f181cd11210b5e0dd82d70223044445d41bd893206f206ec2c301b9014e246844900a50b5e1a182b382120aea052c0a506962bba0fcc07d10d5039605e82b3058e07e42f6807d01c9053e159883f11be21ac0a780bd05ad075e41f80e3035a075a16bc07d05ad0b662d488c285af0e4407242d38b5e2102167c879110e16bc4444281859e01f414042cf8b521fda0e0c381070e22d20d8c3850cf618c40d8827b090e0702163c67b02ba053c45a42c5904616ac40f42bf910e16a444442b3870a0e1c42042b1910e026c41042ab9046026c444420d841a225a14bc47508d2107a124c6050c5e092214ac62f048d07ee0fd8ae885270a4c14e82a1109d0a4e42a82a710e5077610f8a8082b7024c0078b7682b3195c01e81dc82ab22ac42c889302b2056c0aa80bd0422) (ReplayFast.packedGroup 6 0x6842cb859503ce005c016850303360654261801f12f20fd4480816100ca044c07280470d2e28c44948a350a6a0ffc3ad406588b21b12016c9ef137e07040328033044a063c27d8a35005a250c06c85d902d5036633e8b4b0b36083c0ab897905d610a40bd80d8802f27bc50085490b2e16541a4846906ae11d40f382e7084a257c10382d10832005c0208857098624042818225137d06860dd808b00b6288c4f78a39147a06840de89bf044a07061fa8900837b138c2ca81bc8343016c0dd8a231472138c0e08a311402164c0d089d9008e24a41ff88630b5221820d0c299034107060728113034106f62aa8455032906ee02d80c51472022c02d8a3d0376016c0de8a0112be024432c8b4b0382140c5b589be838316542c985730aea10a41858157137d06f602d85950b26012c16d81830402131425384df066a15cc185842907ea28044808a31137e00cc0c781570446199c4ec8b3d04aa0f041ff89288377022c1e6859508de164c23a89fd145a031451581bb12b6012c25385730f9a15d20ddc3cd0b2a11d42c9846f0d1a26ec30e8090823f010416d8181028e047a0d6c4e3035906864ec89ef06920d442c983ad0742068442e411387ea044a0d0c8590b5a216a0aec5970b260a14146404b809614e2045c05b011603140d0408b8af228e202dc3f3037613642348475037a07040d6841d03a605744fe8a2b00b6256c0da857d13d5016e277805b0b26106404886591696022c1e98975039e158c433415d838215ec0dd81c107e6157c26c81ad0b062e343338b3d141227d40ae81b5082e259a0aec15d0346070a0e9c9d50af627820e7c223045a26ec5a189ea838313645d683f309b206b45168585149906f61f981bb09b20ee4234847501ca2d542838b9f09ce13d40de81ad083a070c28481c103a6073c5068a4d145a272420a8b9d03ca2344179865883a713242638a08839f142423783cd08ea13d421d84e70b26073c2bc8a2a839f0ee42158b8d11b21d8432185610949070e5218a270af6000a0e0c3f309b206ec0728b550a0e13d429a81bc835b165402e81ac837b281c5148a3f149600cc2648b8d0cce2cf42218039149201744b241bb87ee13640dd89090a0e0fcc27a88fd0af624320ddc4d90b2a01741f981ad852e15520d1c5970a3906862c089ee833b15e451e416d83ce13640b640d781ae264208ec5970b2a0ef408e40858cd202120cdc439032b16542c985030ae503ce2ca85930a0210d42b940c58b2a031206cc06f1699031616e80f2801b01640ca8a130802100c51a894309da031406c8623001a17845e641958d2a187c51a8405128505ae042816b1321063e2ca85930ae615d421482eb0d36055a0b6c5970b2a0ef40fc416987fe0f02072c59704ae03920b3c5970b2a079c1dd84e50985057e1b981a282bb00cc26483c281070164111808282af13c45b44155959a2b5c10f8a5a829f170c3cc411b8b661e6a038c0710235029619980a482930dcc3ec40b386ca02ca0a1c37702da057c174413b817a0652090c491087902662368098823b1414261411b861e2684582410583ce0412089c11313b103760c980dc8227240411689ee81f309bc07c410583d6098207dc4d509b20b9207cc4ed056903c60788a6b04362992078c22904462bca076c4af097a1492008c011001e033a075c113035d02fe2c982c3172102be05780bf043a08ac53640bf961e087c53a40af96022bd41128a66814f029c090879503a21e1a022c4d909aa2dec1318261008a070a04cc4730811006600c811c8063008401887c080f32d5427987ea80d7074c160827d0c8900f60358278806316e43e14021812a00f40c7838f004200c457780ae8043063c1c7839901da07dc01084970b4617542af8529007a026418b8335011202fc03c80eb0b7206b40a18405154d01e608d889502ce21a441e8079116222941c281bb058217cc2fa40ed831e00841b9838f0762063c24b85710b2600841b9838f0322168c1cc803d05760264198830d060e069c24280af0a4e00f407680eb157616e441f81c10fe903b6082889510d220f446987f302d203b4227812703c102fe05f80f081e7138c2ab40f18a82155c25385d281d703ac12488a681d7154414040bf8a4e138424280be815f1f3c2dc828a8133063c010808786e62ae2012c25b004a130a03cc89504b221a201ec021007a09e404a4061815604340d1403d807a063c02480b509f60e6c24d80210322164c1b98b310fb21a4c13a81b900d60ccc138815500c2045429780c700f212b43ac876d0ece1c3c36782190a3a144c03e8a7680f30c340a481bd0ba6055a035c04906e61f641cd849b03720c3434980b50322164c035835d00862e245d881a28043008404a403d831e03ec15e4021804200f40c7838f06e20ebc20d83b1062e0a640788293039e0aac1cf8aef05720acc1608381041201e4043864905f2157c2b385a3092620ec0df881c810f18ac31b822f01ae06ea03cc213031d001e0dd85f3000d0086010809480bf05f40dc4021804200f40d8818e8043063c075803d0042093c03c82b706e2063c1c7803100be0cd4584818f071e07dc0188593010e03e404c835d0a860b240098207094e02ba04cc981013224c2057c18f092e00c42a182c90aee03cc2088459051d026610a81ac810f0e3c2c98193177e)) (q (ReplayFast.packedGroup 6 0x11c1c5801d00460e3406780bd01ae0a9414e872a81af1594556404780020e2c00e8023071a033c38d87370d660e241c58739071e12dc26081e70aea159402381ef0e05011e5518aff01b62b4a01ac48b039604ea001c001023a03b4260838f071212dc2ba8157006a145400140358b621de2002c5b30ef1000e00185510e9615943a04001808e12bc2608001006a0d0c070800506de0dcc06b8557002a079c01180df01c6044c2cc80d881af00d41a1800506e60dbc07180e1000212bc26081850aae039406b83ef0845039625784c10aae00540f3802301bf02b406f400583d607b4002835c81c70054013818102310386075872a81b3079c3a486e90ed203f40e880d881bf037c122824315f9037e5438241151500d600083b106860dcc1b780df095e07a426081e70aae00d438a86ff0a2a1c4206fc0df01c604742cc80e10e92154c22d875c81c716643a486e901fa1b4206fc015004e047406f8119030603860f481e70b321d2438a858503de03c457c40df83d2079c2cc87490e2a07bc55b8ab50446294a06ccab304822ac206bc0e30aa2037a000c0011662035c070836f01b21ad407280f3023a07bc2a885530eba040c15481568207079c2c2845b15f1039625784c10aae07a40f380e50dfe00d601a81431616087c53940e5895e13042ab81030d59036606c84c1095e0dbc2ab837301ca0dbc0a9815d0d6a0554081415d8db20744361410383d2079c0814155822607440b0415383d2079c3a281550e1a040e0f7803481c3000459880d706de0382072c6db0e52074436340e18d620fdc35a84af0982079c35681ef0aae054c58140d981b212dc25781e903ce141c59940d98dfe0dcc1b7835f0db21c1438a848301b2181c34f855104d5036638a8483097a12bc0f3819f0a3e039206bc001166203840ae837306de036400a8023015a035c081415d897a12bc28f8ae281c30004598836f06e6005401180ad095e13042ab815d01da059c07081571519059e0ae84af0982155c0ab8b1482bb12bc2608557002a008c05684bd0a3e05745448b15023a026c36e81618aa21ba20aec4bd095e147c260855701c20ab408e8a8c800b005400e8023032202b400241578e8e15443b841558e8a15443b441538d82154435a41438452086c537413994c22b7410f8ace826b1afc05e873a823f1d5c2e28770823b1c7c2a8872e82271b2c2a886d082071c1438a84af0982155c2a88a8481e7154438a40ef8e2a16f438440eb8b721cba072c0e515a208fc57140e5848a090c565403b92fe091401d40e38e92154c3ae40df8a9e1d0a06cc2a7055e1caa06bc6ff01361b62068c5bb116d016e2b6856900b503261ea8120818b0b840d74053824e014a061c2f105da2c32048cac505de2afa045c48b01d6127a042c577017e15ca00bc0170285020e00b80e28103005c09c4069802e0a1a032c0170191018e00b80ee80bb005c5b9405b802e130a014c0170051016637586ef05361bb202acae114c2088c56e404f955a2c341398b18809b06140be8440808f0d241d84017808e16ec00b404b88fe075433f4047897612d425684bf02c616e43b640398736093201acafd15ee088c5344033840a0552016c1d5093d007e1c68b8e802f170c3ba400b8016007c0a982dd07da27bc2c4801f0016054c00b82dd13d6059c2c08a2d09ea288a00fc00b002e007c272804b08d211d4210804f0795007e00b800b07da28e44f785871445005e1f5800a801b21c42d6886e8017002c006801700ca284a00bc16d07ee23e2006c0350016165c2ca846908ea079c00689f914260edc26484d9002e06d40628957084a287404884190cb200b400f84c2805b139c27984f509f2286c50f89b70a1214fc0f285ca802f002c4f483f3141e005c27a8583143d005e00589e909b200d42cb859503ce130c00b87170e26144c385401783ce16542cb84d90986002c4fc822d044a27444db8b2f008e24fc49183ff01a21aea006c16d1402003400b803913de08944df802d02da030c141894300aa079c08e84e3147227bc019816f173a198c2f180d7010100e60b680c514720f842c28a22802f00340b68a01006a005c0628a39007203cc0ce40399472280423484751446107420a859910c9005e01984c902da27bc02d89bf00b20f84511804d04a6176c51c8b3d09c6017400b8039008e29f202dc16d13de079c061811d0506138c4a18a3900aa094c016c3e1144500360b6835b06a2016c01689d9001a26fa02dc16d13b2088c02d89be806f01a40bb4035801600d450b84df034500d62cb859503ce0ef40b68a01146200d426f80e51252047426189d9006e26fc27384fd146a09bc031806587ca2402031c22301be016410b808280b70d6c1a8802d8c12030a00fc5990ebd005e01b81688017016c0058447079a0fec0058447035a002c223805b08d211d420e8a011472005c2c389ee802f10542668447079a11bc23a811f12be00e432f85f7002e10f44bc842d02061544464401780822f4a005c08b00b628f45118a01034206ec2ca83510b260d5c00b84a709be15cc2ba8a31085210e417589790622070403189ef0066058400581130109002e005815d1469002e4f781610066018c26683b909d614241e986670cd6190c59e855d078604d4005854d0949005e045805b147a06ec4f78a231402) (ReplayFast.packedGroup 6 0xdc428c409d810a009c13c800701c5022601381b10109020e2dd85c31135009e013805d810a039405f4027810a01743f68b5514f2124405f8371000e02240d2839f0aaa01d459a80a5040e037c09c80c703020274013405d810a02fc02e838f0ae203ac1b8819101122bbc0418097015b02b4054405d810a0a641a68239046e094405f807f00ba14cc1ec84fb008e0dc4044815f075e025c0c1844080bb021405f825100ba03ae04280e580fe0a64023c04f0b76170c412889b008e2312034c5bb0b86234202ec2370112057c0438b3b012e060c083846500b9008e0068069004502fe00380bf01c7037c02780698916170c2dd87f900d2226a070c1390019037e2e185bb10dd00ee5738adb15da089401d40db87ae13d4220402f90de2024017885e81b30104199804d040e12ac59b40d7881e15d2009c4910372051400940d5869a0ec2066c15b00221992063cae9159e087456e40c38c72108a05fc01f010901d61a28ac70f020844582807480bb04841ed805c815b11d4106835c810708dc04140a988b20322042c5c70b8616ec45f400586f20014042810d035101ce09980a8805311040568073010a00a2056c465026102a61618314813302640904097827e025a042c0a9010902ae22884530fe1029e2e18802813b11945944097826e0012003c00700c316ec2e187c4800f001c0e5804f8b76170c42140238b6616ec4234007800e008c030804f007a018e03187c90b7e1f1a031c5ad0b6a1f12030c02300fe001c0ed804f007a016602c87fb0b7e1ff202cc5ad0b6a1fe2027c039003d008e01185c70b761ee2011c02303be076c2e7403980b2018a011c00700c209341a581b7027a031c011804f01e9001e0668007014e00e404b81df03aa16cc40d4097800e029c01c80d4800f12cc24a807f003e0e3405b81b90246025c04e814f03a21e143bf87830f160c8c10482a3009202d42af8529000d027603f81d503b6170c3e84097813a046c0e88096813b07540ed85b30fa5025e3c685b50f1502461508046810b02ac002405b83e207cc02d40478396011a030c37900c1016e042805a81130434055815e80b7016c252408580b61742041c3fd012d01b6036808480430204010406581ee1f72010c02100c902062dd85c311ad01ae229817280d302f41c2807d05420142032c7bd0b721efa000c52f0001016e02d876b0b861dcc02dc5bb00b5018e08a801280b716e43b2405988220514085899e80070e340018b2a809f041c011403b87ee297a014c379034d0006000805a802f000400b40258002020a011c0010101007600080688027000403240098002018a002c0010051000e23181b88003004c001800106e20074082851100120244002401d81de004c00081b10e221c542d58718800b001425e84b7095e13043b787690b56058a002c0050b7e030a00ac375017d004e00e806b002a00743b880130ec6075402c86e4802b0074035801d002612bc00a84c1004600941b7837306e2055c2ab86e5015a1cac04d8a84804b007425e84b7095e13040448193069e00ec15b8025009e027201dc191097a12bc00a81e70046147c056872b00762452044c01d0ee20244044405980b2030e2d6877680b306441b98090803b16e408f85b90ed2030c2dc8013097a12dc25784c1071e04241b882b70122007439e8191004a1bec02c80bd0139030e2da8778813b24c44998b3080271afc2dc86c0801f004c0078150807f122c04e4037807e00da060c00b025502760e580c080d30e54034405b8926016c2d1400d8b860032048c1eb03da164c1c7835c811316a43bb400380d6000c2dc875680d7000c3aa405983ea07540e586d4808f0274023404f826a1be2023c035017a0662013c17d030a10fa00ec1930b260e6c59840038b8a16f43b84001808e000c000838b07120e3c1c684b7003a009c260857500b21ccc37e873f009e01ac3ed814c80d707a403583330e32030c3694059898200041c78389096e15d4023800307160e341bd81e9003a009c1a18333029a022402c848f01221c0c3618565024a2b04136826f036502460f481e70aca02443648125157a086c560409183d20a6c10486c7024a2b02044c0890aca0242061c209024a2afa048c1e9161a2b1410486ef024a1b22044c6eb0d8615940928ac480d701ac04480911585022617a80c3160d01ae58980c31589011e0008389071e1d4c2d88750800700041c58389095e13040f380030aae011c39087410e721c1c14d81ef15f9011e000838b071e011c3a580890e65011e2d4800107160e241c680470dda1bc437986ef00d61baa023c00107160e241c780470e961ccc3a980898e7e1c64035c1e903ce0a6c10481ef15e1013e14f8776808f00041c5873d008e009c0008389003a0e340a6838b0046033c1c7837b096e13042ba804f0e421adc366829d017a071454b404f83d2013c05e806b053a1c7c36381c5039901ae5528aad05ea2a42027c58d031a1ad435886a70aca01aa023c04700020e2c00e8023071a033c0018389095e130402787210d6e0a7405e8a97155606fc2ad80890dbd013e2608001071e0e2425b8575031a123c023838b003a008c1c680cf0b1a0dec1ce81e901ae1ad43588565063a0b0413e86a30c8a16c42cf82fb0bea0be4294812d01f2013a06bc4c100020e3c1c484b70aea))) (q (q (ReplayFast.packedGroup 5 0xdc4004832d05c5009645480b3104900262c9837501ba08dc1ca82c3032606ac0ff81fd001200940808073005500e60948038800705d40b980f70246000a01cc07d064205ca011c02307320012019c1db00c100b60e3804e8053071c0e880a68047020c00f8085000a0184000801b007e013c01182bf0002148c14e809f016200a415d8a888053145c25c4023807e013c14e838f0926039c025401f8b76170c462401b8b76170c4454013810a0252008c0010041002e23f802c800f0dc41c781b101820eba000c061010a106c00040058b8616cc2dd88e08003004c1ea8005010a002c1a1837107620e240e4838d069a0004557800706660334006801b00aa0364599400589220214005837107620e340008aaf002611641ea825d0812026400683fd027e04dc002801080270214005837107620e340008aaf000e008a008c5c30b66209c42288c701222272005c085053200041b88007148e007c05b800b00f6019c008807f08b22b7c067819700820e7c1d78ac706f6003401d849d00a2013a008c085003e002c033808f00220e341b8800700020ebc24881b9024601ec05b8a47053203a42f885fd062e01ec03580588017007c0428001148e0a64003801300fe00440058b2f08b2003401480330312075c0878046805302141b88013073e0004523807f0016007c14c80470037116403f801b007200a406d80d7019100e603781790126057a005c01f010a004c03f801b00220004523829906e2001c006839f158e04e40fd800b049e0ccc1d38207008e12ac0c880ca8027001c071808500720f5400f8001148e12441b88007071a12cc00983af066a00341f983ed008a103408b80c30875011602c80ab00fa297a01cc2990072011c00f80850002291c1b88007071a12cc00983af158e0cd40fe80e08073007c0428001148e001c0118149096600e419a401f810a00045238491000e0444239801f07aa0fcc090843b09ea141c25585750282015c071401f800204441fe8473008a007c04680970151007e022808500020444239849106e2051c1ea83f5024210ec00f823d07120c341d7404580ba021405f80010222119c5238371000e0e7c0d3807504aa0382000c405000101061988333074e05f405640278b8616ec3fc40018002021401381b100f100060428371004e000432d80890002009c53c8b35018e02141a183d500990006013808506e202741a18519066a00045da804516a9000604e80a502b20fd42008027010a0d0c19a80d5008207fc5e98001030e110206ac027010a0dc406a825e814b009c04280a5018f009c003807500aa037a000c38f000102ae2d980aa814b) (ReplayFast.packedGroup 4 0x282005c00902fe000a004c00300c2013c0e580190022122c1cc8083006a002c006808706620022005c67b0cea0184225800a8033013c00d803f00c200d405e83850c1a18dc1098014800f009c00b800d03a211fc003400981be013c0048016800f1134003400986320e1400440078252001a00bc5c301a1005614e8b80801f16ec2e188a88007000c013400d8b860112004c2c10412034c09780fe8007000c00f4007863600640514003810a00a401180090066000c0028373071a064c05a80490d2600f427d804300d9000e0a4838d03260084244844d0006126c05a8049171600f413a84fb061a00540078b4f000e005a001c149062e11f4031800d093e01f433c85fd0005002600481d103b6053a004c5c3004600240108489089a11f400d804500ee180433b849e8013008c010844d091211f424f86790bfa19dc3008023005200842268371000a02d402484fb071a064c012806100da00bc1a9823500720344038801d00760024196831101f600dc0574029800a00a4042802d009e008c0408127089a122c1b9838f092e0e642d18083075e157c1c2831700a6031403280688053001401480230102010402740458b762092020c127089a11f4020808a804b18042dd802480830e1401fc3990105006607e8170802b08dc00a80188077)) (q (ReplayFast.packedGroup 2 0x61cc82cb001200f40068061009202d427d85290936064c1c785930106002c00b8165002a006c00083710022052c2bb80070a861f641ae81b101be086402f824f027100561c082c106ca062c19c809b04660a742ff8605047618c431784610b1e164400a8277048e02dc05c80bb03ca082c015805b0246) (ReplayFast.packedGroup 1 0x31010a00141c7800115de000a000c00f000a004c1658009007a000403081d50019)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16358 : (runProg 6 (evenMask 217) (s16358,get4 s16358 0) p16358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h52 h60 h64 h80 h84 h100 h103 h104 h120 h124 h126
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u100 Z2057 100) 103) 104)
  have u112 := (R u104 (R u103 (R u100 Z2061 100) 103) 104)
  have u72 := (R u104 (R u103 (R u100 Z2063 100) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5068 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),(R Z6548 u52 52),(R Z930 u84 84),(R Z930 u84 84)⟩,(R u104 (R u103 Z2009 103) 104),Z3452⟩,⟨⟨(R Z163 u36 36),(R (R Z5479 u102 102) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1179,(R Z6933 u80 80),Z1179,Z1179⟩,(R u45 Z2338 45),Z3810⟩,⟨⟨Z478,(R Z6008 u52 52),Z478,Z478⟩,⟨Z1388,(R Z7516 u52 52),Z1388,Z1388⟩,(R u113 Z2615 113),(R Z4256 u84 84)⟩,⟨⟨Z605,(R Z6298 u80 80),Z605,Z605⟩,(R u29 Z1564 29),(R u64 (R u60 Z3059 60) 64),(R Z4736 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5185 u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,(R Z6630 u52 52),Z994,Z994⟩,Z2185,Z3503⟩,⟨⟨Z267,(R Z5603 u112 112),Z267,Z267⟩,⟨Z1207,(R Z7079 u80 80),Z1207,Z1207⟩,(R u49 Z2490 49),Z3881⟩,⟨⟨Z511,Z6066,Z511,Z511⟩,⟨Z1421,Z7825,Z1421,Z1421⟩,(R (R Z2783 u102 102) u120 120),Z4322⟩,⟨⟨Z696,Z6368,Z696,Z696⟩,(R u64 Z1624 64),(R Z3259 u128 128),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5306 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z6678,Z1108,Z1108⟩,Z2239,Z3566⟩,⟨⟨(R Z322 u39 39),(R (R (R Z5809 u102 102) u112 112) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u29 Z1255 29),Z7330,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2519 113),(R (R Z4042 u72 72) u126 126)⟩,⟨⟨Z548,(R Z6146 u52 52),Z548,Z548⟩,(R u29 Z1483 29),(R u113 Z2921 113),Z4422⟩,⟨⟨Z780,Z6430,Z780,Z780⟩,(R Z1735 u36 36),(R u64 Z3279 64),(R (R (R Z4894 u72 72) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5388 u84 84) u102 102) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1143,(R (R Z6787 u52 52) u80 80),Z1143,Z1143⟩,(R u45 Z2307 45),Z3639⟩,⟨⟨Z367,(R (R Z5871 u120 120) u126 126),Z367,Z367⟩,⟨Z1353,(R (R Z7428 u52 52) u80 80),Z1353,Z1353⟩,(R u113 Z2556 113),Z4148⟩,⟨⟨Z573,Z6214,Z573,Z573⟩,(R u29 Z1502 29),(R u60 Z3000 60),(R Z4677 u120 120)⟩,⟨⟨Z798,Z6484,Z798,Z798⟩,(R u104 (R u100 Z1849 100) 104),Z3357,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5084 u84 84) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,Z6560,Z941,Z941⟩,(R u103 Z2029 103),Z3460⟩,⟨⟨(R Z167 u36 36),(R Z5502 u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1184,Z6977,Z1184,Z1184⟩,(R u45 Z2383 45),Z3817⟩,⟨⟨Z489,Z6020,Z489,Z489⟩,⟨Z1394,(R Z7572 u52 52),Z1394,Z1394⟩,(R u49 Z2682 49),(R Z4270 u84 84)⟩,⟨⟨(R Z617 u80 80),(R Z6310 u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u93 Z1580 93),(R u64 (R u60 Z3071 60) 64),(R (R Z4746 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5193 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,Z6640,Z1001,Z1001⟩,Z2189,Z3510⟩,⟨⟨Z281,(R (R Z5648 u120 120) u126 126),Z281,Z281⟩,⟨Z1214,Z7107,Z1214,Z1214⟩,(R u113 Z2507 113),(R Z3980 u72 72)⟩,⟨⟨Z522,(R Z6080 u52 52),Z522,Z522⟩,(R u60 Z1433 60),Z2787,(R Z4350 u112 112)⟩,⟨⟨Z722,Z6386,Z722,Z722⟩,Z1643,(R u64 (R u60 Z3265 60) 64),(R (R Z4784 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5313 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,Z6692,Z1118,Z1118⟩,Z2246,Z3577⟩,⟨⟨(R u103 Z344 103),(R Z5841 u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1304,(R Z7398 u80 80),Z1304,Z1304⟩,(R u49 Z2528 49),Z4066⟩,⟨⟨Z556,Z6156,Z556,Z556⟩,(R u93 Z1488 93),Z2946,(R Z4462 u126 126)⟩,⟨⟨Z785,Z6444,Z785,Z785⟩,(R u100 Z1754 100),Z3317,(R (R Z4903 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5408 u84 84) u112 112) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1147,Z6803,Z1147,Z1147⟩,(R u109 Z2316 109),Z3645⟩,⟨⟨(R Z378 u40 40),Z5966,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1358,(R (R Z7438 u52 52) u80 80),Z1358,Z1358⟩,(R u49 Z2586 49),(R Z4182 u126 126)⟩,⟨⟨Z580,Z6226,Z580,Z580⟩,(R u29 Z1508 29),Z3037,(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6500,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u100 Z1853 100),Z3382,(R Z5007 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5098 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z983 u84 84),(R Z6578 u52 52),(R Z983 u84 84),(R Z983 u84 84)⟩,(R u109 Z2122 109),Z3471⟩,⟨⟨(R u1 Z195 1),(R Z5527 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1195,Z7056,Z1195,Z1195⟩,(R u109 (R u103 Z2419 103) 109),Z3825⟩,⟨⟨Z498,Z6034,Z498,Z498⟩,⟨Z1407,Z7625,Z1407,Z1407⟩,Z2734,(R (R Z4298 u84 84) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6328 u52 52) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1590 93),(R u45 (R u29 Z3125 29) 45),(R Z4753 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5230 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1015 u52 52),(R Z6656 u52 52),(R Z1015 u52 52),(R Z1015 u52 52)⟩,Z2209,Z3536⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5698 u112 112) u120 120),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1222,(R Z7188 u80 80),Z1222,Z1222⟩,(R u113 Z2511 113),(R Z3990 u72 72)⟩,⟨⟨Z533,(R Z6110 u80 80),Z533,Z533⟩,Z1445,(R u103 Z2833 103),(R Z4364 u126 126)⟩,⟨⟨Z748,Z6406,Z748,Z748⟩,(R (R Z1656 u80 80) u128 128),(R u64 (R u60 Z3269 60) 64),(R (R Z4804 u72 72) u102 102)⟩⟩,⟨⟨⟨Z87,(R (R Z5323 u84 84) u120 120),Z87,Z87⟩,⟨Z1124,(R Z6733 u80 80),Z1124,Z1124⟩,(R u60 Z2254 60),Z3594⟩,⟨⟨Z354,(R (R Z5848 u120 120) u126 126),Z354,Z354⟩,⟨Z1323,(R Z7406 u80 80),Z1323,Z1323⟩,(R u49 Z2532 49),(R Z4114 u126 126)⟩,⟨⟨Z562,Z6186,Z562,Z562⟩,(R u93 Z1492 93),(R u60 Z2959 60),(R Z4498 u120 120)⟩,⟨⟨Z790,Z6460,Z790,Z790⟩,(R (R Z1788 u36 36) u39 39),Z3325,(R Z4917 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5414 u84 84) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,(R Z6823 u52 52),Z1158,Z1158⟩,(R u109 Z2321 109),Z3719⟩,⟨⟨(R u65 Z434 65),Z5982,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z7489,Z1370,Z1370⟩,(R u49 Z2591 49),Z4202⟩,⟨⟨Z588,Z6250,Z588,Z588⟩,(R u93 Z1528 93),Z3044,(R (R Z4714 u120 120) u126 126)⟩,⟨⟨Z900,Z6514,Z900,Z900⟩,(R u100 Z1858 100),Z3394,Z5041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5143 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z988,Z6586,Z988,Z988⟩,Z2156,Z3495⟩,⟨⟨Z247,(R Z5580 u112 112),Z247,Z247⟩,⟨Z1201,(R Z7071 u80 80),Z1201,Z1201⟩,(R u109 (R u103 Z2423 103) 109),Z3866⟩,⟨⟨Z506,Z6050,Z506,Z506⟩,⟨Z1415,Z7683,Z1415,Z1415⟩,Z2754,(R Z4310 u84 84)⟩,⟨⟨Z671,Z6354,Z671,Z671⟩,(R u93 Z1594 93),(R u64 Z3169 64),(R (R Z4764 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z6664 u52 52),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2225,Z3545⟩,⟨⟨Z303,(R (R Z5743 u112 112) u120 120),Z303,Z303⟩,⟨(R (R Z1248 u72 72) u84 84),Z7285,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,(R u113 Z2515 113),(R Z4008 u72 72)⟩,⟨⟨Z543,Z6122,Z543,Z543⟩,(R u29 Z1470 29),(R u64 Z2849 64),Z4374⟩,⟨⟨(R Z773 u80 80),Z6422,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u49 (R u1 Z1675 1) 49),(R u64 (R u60 Z3275 60) 64),(R (R Z4857 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5368 u84 84) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1135,(R Z6781 u80 80),Z1135,Z1135⟩,(R u100 Z2277 100),Z3632⟩,⟨⟨Z359,(R Z5859 u120 120),Z359,Z359⟩,⟨Z1335,(R Z7414 u80 80),Z1335,Z1335⟩,(R u113 Z2552 113),(R Z4126 u84 84)⟩,⟨⟨Z567,Z6206,Z567,Z567⟩,(R u93 Z1496 93),(R (R Z2995 u124 124) u126 126),(R (R Z4604 u102 102) u112 112)⟩,⟨⟨Z794,(R Z6472 u52 52),Z794,Z794⟩,(R u103 Z1808 103),Z3351,(R Z4933 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5459 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1171,Z6876,Z1171,Z1171⟩,(R u109 Z2326 109),Z3760⟩,⟨⟨Z460,Z5996,Z460,Z460⟩,⟨Z1382,Z7505,Z1382,Z1382⟩,(R u113 Z2605 113),(R Z4238 u120 120)⟩,⟨⟨Z594,(R Z6272 u52 52),Z594,Z594⟩,(R u93 Z1534 93),(R u64 (R u60 Z3053 60) 64),(R Z4730 u126 126)⟩,⟨⟨Z907,Z6536,Z907,Z907⟩,(R u100 Z1864 100),Z3422,(R (R Z5052 u120 120) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5069 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z931 u84 84),Z6550,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u104 (R u103 Z2010 103) 104),Z3454⟩,⟨⟨(R Z164 u36 36),Z5488,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1180,(R Z6934 u80 80),Z1180,Z1180⟩,(R u45 Z2339 45),Z3811⟩,⟨⟨Z483,Z6010,Z483,Z483⟩,⟨Z1390,(R Z7554 u52 52),Z1390,Z1390⟩,(R u113 Z2616 113),(R Z4258 u84 84)⟩,⟨⟨Z607,(R Z6302 u80 80),Z607,Z607⟩,(R u29 Z1565 29),(R u60 Z3062 60),(R Z4737 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5186 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,(R Z6632 u52 52),Z995,Z995⟩,Z2186,Z3505⟩,⟨⟨Z268,(R Z5633 u112 112),Z268,Z268⟩,⟨Z1208,Z7093,Z1208,Z1208⟩,(R u49 Z2498 49),Z3882⟩,⟨⟨Z512,Z6068,Z512,Z512⟩,⟨(R u60 Z1422 60),(R Z7835 u52 52),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4333 u102 102)⟩,⟨⟨(R Z718 u80 80),Z6374,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u64 Z1626 64),(R Z3260 u128 128),(R Z4773 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5308 u120 120) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z6680,Z1111,Z1111⟩,Z2240,Z3572⟩,⟨⟨(R Z323 u39 39),(R (R Z5810 u102 102) u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),Z7332,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2521 113),(R Z4058 u84 84)⟩,⟨⟨Z550,(R Z6148 u52 52),Z550,Z550⟩,(R u93 Z1484 93),(R u113 Z2934 113),Z4442⟩,⟨⟨Z781,Z6434,Z781,Z781⟩,(R Z1736 u36 36),(R u64 (R u60 Z3281 60) 64),(R (R (R Z4896 u72 72) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5389 u84 84) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1144,(R Z6788 u80 80),Z1144,Z1144⟩,(R u109 Z2313 109),Z3641⟩,⟨⟨Z370,Z5954,Z370,Z370⟩,⟨Z1354,(R Z7429 u80 80),Z1354,Z1354⟩,(R u113 Z2557 113),(R Z4170 u112 112)⟩,⟨⟨Z574,Z6218,Z574,Z574⟩,(R u29 Z1505 29),(R u60 Z3005 60),(R (R Z4694 u112 112) u120 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6486,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u104 (R u100 Z1850 100) 104),Z3359,(R Z4974 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5088,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,Z6562,Z954,Z954⟩,(R u45 Z2084 45),Z3463⟩,⟨⟨(R u100 Z176 100),(R (R Z5504 u120 120) u126 126),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1190,Z6979,Z1190,Z1190⟩,(R u45 Z2386 45),Z3818⟩,⟨⟨Z491,Z6022,Z491,Z491⟩,⟨Z1395,Z7575,Z1395,Z1395⟩,(R u113 Z2708 113),(R (R Z4280 u84 84) u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6314 u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1581 93),(R u45 (R u29 Z3115 29) 45),(R (R Z4747 u72 72) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z5203 u84 84) u112 112),Z35,Z35⟩,⟨Z1003,Z6644,Z1003,Z1003⟩,Z2197,Z3512⟩,⟨⟨Z290,(R Z5658 u112 112),Z290,Z290⟩,⟨Z1215,Z7115,Z1215,Z1215⟩,(R u113 Z2508 113),(R Z3984 u72 72)⟩,⟨⟨Z525,Z6082,Z525,Z525⟩,Z1434,Z2796,(R Z4354 u120 120)⟩,⟨⟨Z729,Z6390,Z729,Z729⟩,(R Z1653 u80 80),(R u64 Z3266 64),(R (R Z4785 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5316 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z6696,Z1119,Z1119⟩,(R u60 Z2248 60),Z3585⟩,⟨⟨(R u103 Z345 103),Z5842,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,(R Z7399 u80 80),Z1307,Z1307⟩,(R u49 Z2529 49),Z4070⟩,⟨⟨Z557,(R Z6174 u80 80),Z557,Z557⟩,(R u93 Z1489 93),(R u60 Z2947 60),Z4466⟩,⟨⟨Z786,Z6450,Z786,Z786⟩,(R Z1763 u102 102),Z3318,Z4904⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5410 u84 84) u112 112) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z6811,Z1148,Z1148⟩,(R u109 Z2317 109),Z3647⟩,⟨⟨(R Z379 u40 40),(R Z5970 u80 80),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1360,(R (R Z7455 u52 52) u80 80),Z1360,Z1360⟩,(R u49 Z2587 49),(R Z4190 u84 84)⟩,⟨⟨Z582,Z6238,Z582,Z582⟩,(R u29 Z1509 29),Z3038,(R (R Z4703 u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6508,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u104 (R u100 Z1855 100) 104),Z3385,(R Z5008 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5110 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u84 84),(R Z6580 u52 52),(R Z984 u84 84),(R Z984 u84 84)⟩,Z2136,Z3488⟩,⟨⟨(R u65 Z221 65),(R Z5537 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,(R Z7068 u80 80),Z1196,Z1196⟩,(R u109 Z2420 109),Z3830⟩,⟨⟨Z500,Z6038,Z500,Z500⟩,⟨Z1408,Z7641,Z1408,Z1408⟩,Z2748,(R (R Z4300 u84 84) u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6330 u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1591 93),(R u109 (R u93 Z3147 93) 109),(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5242 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R Z6658 u52 52),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2212,Z3538⟩,⟨⟨(R Z298 u102 102),(R (R Z5700 u112 112) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1224,(R Z7190 u80 80),Z1224,Z1224⟩,(R u113 Z2512 113),(R Z3994 u72 72)⟩,⟨⟨Z534,(R Z6112 u80 80),Z534,Z534⟩,Z1451,(R Z2835 u120 120),Z4366⟩,⟨⟨Z750,Z6410,Z750,Z750⟩,(R (R Z1657 u80 80) u128 128),(R u64 (R u60 Z3270 60) 64),(R Z4807 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5325 u84 84) u126 126),Z88,Z88⟩,⟨Z1132,Z6750,Z1132,Z1132⟩,(R u60 Z2261 60),Z3613⟩,⟨⟨Z355,(R (R Z5853 u112 112) u120 120),Z355,Z355⟩,⟨Z1327,(R Z7409 u80 80),Z1327,Z1327⟩,(R u113 Z2549 113),Z4118⟩,⟨⟨Z564,Z6190,Z564,Z564⟩,(R u93 Z1493 93),(R u60 Z2962 60),Z4510⟩,⟨⟨Z791,Z6466,Z791,Z791⟩,(R Z1789 u36 36),Z3328,Z4920⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5426 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z6826,Z1167,Z1167⟩,(R u109 Z2322 109),Z3756⟩,⟨⟨(R u65 Z446 65),Z5986,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1374,Z7494,Z1374,Z1374⟩,(R u113 Z2602 113),Z4206⟩,⟨⟨Z590,Z6254,Z590,Z590⟩,(R u93 Z1529 93),(R Z3046 u124 124),(R (R Z4715 u120 120) u126 126)⟩,⟨⟨Z901,Z6518,Z901,Z901⟩,(R u104 (R u100 Z1861 100) 104),Z3395,(R (R Z5047 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5147,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z6588,Z990,Z990⟩,Z2182,Z3496⟩,⟨⟨Z261,(R (R Z5582 u120 120) u126 126),Z261,Z261⟩,⟨Z1202,(R Z7073 u80 80),Z1202,Z1202⟩,(R u109 Z2424 109),Z3868⟩,⟨⟨Z507,Z6054,Z507,Z507⟩,⟨Z1416,Z7725,Z1416,Z1416⟩,Z2757,Z4314⟩,⟨⟨Z682,Z6358,Z682,Z682⟩,(R u93 Z1595 93),Z3183,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5298 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,(R Z6666 u52 52),Z1091,Z1091⟩,Z2236,Z3546⟩,⟨⟨Z306,(R (R Z5745 u112 112) u126 126),Z306,Z306⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z7304 u80 80),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,(R u113 Z2516 113),(R (R Z4016 u72 72) u102 102)⟩,⟨⟨Z544,Z6126,Z544,Z544⟩,(R u29 Z1473 29),(R u64 Z2855 64),(R Z4406 u120 120)⟩,⟨⟨(R Z774 u80 80),Z6424,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u113 (R u65 Z1695 65) 113),(R u64 (R u60 Z3276 60) 64),(R Z4858 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5371 u84 84) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,(R Z6782 u80 80),Z1137,Z1137⟩,(R u100 Z2283 100),Z3633⟩,⟨⟨Z361,(R (R (R Z5864 u112 112) u120 120) u126 126),Z361,Z361⟩,⟨Z1347,(R Z7416 u80 80),Z1347,Z1347⟩,(R u113 Z2553 113),Z4130⟩,⟨⟨Z569,Z6208,Z569,Z569⟩,(R u93 Z1497 93),(R Z2996 u124 124),(R (R Z4608 u102 102) u120 120)⟩,⟨⟨Z795,Z6474,Z795,Z795⟩,(R u103 Z1809 103),Z3352,(R Z4938 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5474 u102 102),Z141,Z141⟩,⟨Z1172,(R Z6902 u80 80),Z1172,Z1172⟩,(R u109 Z2328 109),Z3763⟩,⟨⟨Z465,Z6002,Z465,Z465⟩,⟨Z1383,(R Z7506 u52 52),Z1383,Z1383⟩,(R u113 Z2612 113),(R Z4246 u126 126)⟩,⟨⟨Z595,Z6274,Z595,Z595⟩,Z1553,(R u60 Z3055 60),(R Z4733 u72 72)⟩,⟨⟨Z908,Z6542,Z908,Z908⟩,(R u100 Z1868 100),Z3427,(R Z5053 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5073 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z932 u84 84),Z6554,(R Z932 u84 84),(R Z932 u84 84)⟩,(R u104 (R u103 Z2013 103) 104),Z3455⟩,⟨⟨(R Z165 u36 36),(R (R Z5499 u112 112) u120 120),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1181,(R Z6943 u80 80),Z1181,Z1181⟩,(R u109 Z2362 109),Z3813⟩,⟨⟨Z485,Z6014,Z485,Z485⟩,⟨Z1392,Z7559,Z1392,Z1392⟩,(R u113 Z2617 113),(R Z4262 u84 84)⟩,⟨⟨Z611,(R Z6304 u80 80),Z611,Z611⟩,(R u29 Z1567 29),(R u64 (R u60 Z3064 60) 64),(R Z4739 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5188 u120 120) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,Z6634,Z997,Z997⟩,Z2187,Z3506⟩,⟨⟨Z269,(R (R Z5643 u112 112) u120 120),Z269,Z269⟩,⟨Z1211,Z7095,Z1211,Z1211⟩,(R u49 Z2505 49),Z3885⟩,⟨⟨Z518,Z6074,Z518,Z518⟩,⟨Z1427,Z7844,Z1427,Z1427⟩,(R (R Z2785 u102 102) u126 126),(R Z4334 u102 102)⟩,⟨⟨(R Z720 u80 80),(R Z6378 u52 52),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1627,(R Z3261 u128 128),(R Z4778 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5309 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6682,Z1114,Z1114⟩,Z2241,Z3574⟩,⟨⟨(R Z325 u39 39),(R (R (R Z5812 u102 102) u120 120) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1286 93),Z7341,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2522,(R Z4060 u84 84)⟩,⟨⟨Z551,Z6150,Z551,Z551⟩,(R u93 Z1486 93),(R u113 Z2939 113),(R Z4450 u112 112)⟩,⟨⟨Z782,Z6438,Z782,Z782⟩,Z1737,(R u64 (R u60 Z3282 60) 64),(R (R (R Z4899 u72 72) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5401 u84 84) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1145,Z6799,Z1145,Z1145⟩,(R u109 Z2314 109),Z3642⟩,⟨⟨Z374,Z5958,Z374,Z374⟩,⟨Z1355,(R Z7430 u80 80),Z1355,Z1355⟩,(R u113 Z2558 113),(R Z4174 u120 120)⟩,⟨⟨Z576,Z6220,Z576,Z576⟩,(R u29 Z1506 29),(R u60 Z3006 60),(R (R Z4695 u112 112) u120 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u104 (R u100 Z1851 100) 104),Z3373,(R Z4986 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5093 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z6564,Z959,Z959⟩,(R u109 Z2110 109),Z3464⟩,⟨⟨(R u100 Z182 100),(R Z5516 u112 112),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1192,Z7028,Z1192,Z1192⟩,(R u45 Z2395 45),Z3823⟩,⟨⟨Z496,Z6024,Z496,Z496⟩,⟨Z1396,Z7576,Z1396,Z1396⟩,(R u113 Z2720 113),(R (R Z4294 u84 84) u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z6322 u80 80),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1582 93),(R u45 (R u29 Z3121 29) 45),(R Z4750 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5208,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z6648,Z1006,Z1006⟩,Z2198,Z3528⟩,⟨⟨(R Z294 u72 72),(R Z5694 u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1217,Z7116,Z1217,Z1217⟩,(R u113 Z2509 113),(R (R Z3986 u72 72) u84 84)⟩,⟨⟨Z529,Z6086,Z529,Z529⟩,Z1440,(R Z2810 u39 39),(R Z4356 u120 120)⟩,⟨⟨Z745,Z6394,Z745,Z745⟩,(R Z1654 u128 128),(R u64 Z3267 64),(R (R Z4793 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5318 u84 84) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z6704,Z1121,Z1121⟩,Z2249,Z3589⟩,⟨⟨(R u103 Z346 103),(R (R Z5845 u112 112) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,(R Z7400 u80 80),Z1321,Z1321⟩,(R u49 Z2530 49),Z4074⟩,⟨⟨Z559,Z6178,Z559,Z559⟩,(R u93 Z1490 93),(R u60 Z2949 60),Z4490⟩,⟨⟨Z787,Z6454,Z787,Z787⟩,Z1765,Z3319,Z4910⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5411 u84 84) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,(R Z6812 u52 52),Z1154,Z1154⟩,(R u109 Z2318 109),Z3649⟩,⟨⟨(R u1 Z408 1),Z5974,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R (R Z7468 u52 52) u80 80),Z1368,Z1368⟩,(R u49 Z2588 49),Z4194⟩,⟨⟨Z583,Z6242,Z583,Z583⟩,(R u29 Z1510 29),Z3042,(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6510 u52 52),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u104 (R u100 Z1856 100) 104),Z3392,(R Z5010 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5122 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z985 u84 84),Z6582,(R Z985 u84 84),(R Z985 u84 84)⟩,Z2150,Z3489⟩,⟨⟨(R u65 Z232 65),(R (R Z5577 u112 112) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,(R Z7069 u80 80),Z1198,Z1198⟩,(R u109 Z2421 109),Z3854⟩,⟨⟨Z502,(R Z6042 u80 80),Z502,Z502⟩,⟨Z1412,Z7679,Z1412,Z1412⟩,Z2749,(R (R Z4306 u84 84) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6334 u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1592 93),(R u109 (R u93 Z3150 93) 109),(R Z4757 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5253 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z6660 u52 52),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2223,Z3539⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z5701 u112 112),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1226,Z7202,Z1226,Z1226⟩,(R u113 Z2513 113),(R Z3998 u72 72)⟩,⟨⟨Z536,Z6114,Z536,Z536⟩,(R (R Z1463 u84 84) u124 124),(R u64 Z2842 64),Z4368⟩,⟨⟨(R Z771 u80 80),Z6414,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1658 u80 80) u128 128),(R u64 Z3272 64),(R (R Z4809 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5335 u84 84) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1133,(R Z6779 u80 80),Z1133,Z1133⟩,(R u100 Z2270 100),Z3614⟩,⟨⟨Z356,(R (R Z5855 u112 112) u126 126),Z356,Z356⟩,⟨Z1328,(R Z7411 u80 80),Z1328,Z1328⟩,(R u113 Z2550 113),Z4122⟩,⟨⟨Z565,Z6198,Z565,Z565⟩,(R u93 Z1494 93),(R (R Z2993 u124 124) u126 126),(R Z4538 u120 120)⟩,⟨⟨Z792,Z6468,Z792,Z792⟩,(R u103 (R u100 Z1796 100) 103),Z3333,(R Z4921 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5437,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1169,(R Z6833 u52 52),Z1169,Z1169⟩,(R u109 Z2323 109),Z3758⟩,⟨⟨Z455,Z5990,Z455,Z455⟩,⟨Z1380,(R Z7495 u52 52),Z1380,Z1380⟩,(R u113 Z2603 113),Z4212⟩,⟨⟨Z591,Z6268,Z591,Z591⟩,(R u93 Z1531 93),(R Z3047 u124 124),(R (R Z4716 u120 120) u126 126)⟩,⟨⟨Z904,Z6524,Z904,Z904⟩,(R u104 (R u100 Z1862 100) 104),Z3401,(R (R Z5049 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5178 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z991,Z6592,Z991,Z991⟩,Z2183,Z3498⟩,⟨⟨Z262,(R Z5583 u120 120),Z262,Z262⟩,⟨Z1204,(R (R Z7076 u52 52) u80 80),Z1204,Z1204⟩,(R u64 Z2441 64),Z3875⟩,⟨⟨Z508,Z6058,Z508,Z508⟩,⟨(R u60 Z1417 60),Z7761,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4316⟩,⟨⟨Z694,Z6362,Z694,Z694⟩,Z1606,(R u64 Z3216 64),(R (R Z4768 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5303 u112 112) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R Z6668 u52 52),Z1095,Z1095⟩,Z2237,Z3547⟩,⟨⟨Z308,(R Z5746 u112 112),Z308,Z308⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z7318,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,(R u113 Z2517 113),(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z545,Z6130,Z545,Z545⟩,(R u29 Z1474 29),Z2893,(R Z4414 u126 126)⟩,⟨⟨Z776,(R Z6426 u52 52),Z776,Z776⟩,(R u113 (R u65 Z1701 65) 113),(R u64 (R u60 Z3277 60) 64),(R (R Z4890 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5372 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R Z6783 u80 80),Z1140,Z1140⟩,(R u45 Z2300 45),Z3635⟩,⟨⟨Z364,(R (R Z5865 u112 112) u120 120),Z364,Z364⟩,⟨Z1348,(R (R Z7417 u52 52) u80 80),Z1348,Z1348⟩,(R u113 Z2554 113),Z4138⟩,⟨⟨Z570,(R Z6210 u52 52),Z570,Z570⟩,(R u93 Z1499 93),(R (R Z2998 u124 124) u126 126),(R Z4666 u126 126)⟩,⟨⟨Z796,Z6478,Z796,Z796⟩,(R u100 Z1846 100),Z3353,(R (R Z4948 u84 84) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z5475 u102 102),Z158,Z158⟩,⟨Z1173,(R Z6911 u52 52),Z1173,Z1173⟩,(R u45 Z2331 45),Z3765⟩,⟨⟨Z471,Z6004,Z471,Z471⟩,⟨Z1384,Z7509,Z1384,Z1384⟩,(R u113 Z2613 113),Z4250⟩,⟨⟨Z599,Z6278,Z599,Z599⟩,(R u29 Z1555 29),(R u60 Z3056 60),(R Z4734 u72 72)⟩,⟨⟨Z926,Z6544,Z926,Z926⟩,(R u109 (R u103 Z1912 103) 109),Z3434,(R Z5056 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5083 u84 84) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z933 u84 84),Z6556,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u103 Z2022 103),Z3458⟩,⟨⟨(R Z166 u36 36),(R (R Z5501 u112 112) u126 126),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1182,Z6956,Z1182,Z1182⟩,Z2382,Z3816⟩,⟨⟨Z486,Z6018,Z486,Z486⟩,⟨Z1393,Z7567,Z1393,Z1393⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4266 u84 84)⟩,⟨⟨(R Z613 u80 80),(R Z6306 u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u29 Z1568 29),(R u60 Z3068 60),(R Z4740 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5189 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1000,Z6636,Z1000,Z1000⟩,Z2188,Z3508⟩,⟨⟨Z270,(R (R Z5645 u112 112) u126 126),Z270,Z270⟩,⟨Z1213,Z7104,Z1213,Z1213⟩,(R u113 Z2506 113),(R Z3974 u72 72)⟩,⟨⟨Z519,(R Z6078 u52 52),Z519,Z519⟩,⟨(R u60 Z1428 60),Z7846,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z4336 u102 102)⟩,⟨⟨(R Z721 u80 80),Z6382,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1637,Z3263,(R (R Z4779 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5312 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,Z6684,Z1116,Z1116⟩,Z2242,Z3575⟩,⟨⟨(R u103 Z341 103),(R (R Z5813 u102 102) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1287 93),Z7390,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2527 49),Z4062⟩,⟨⟨Z555,Z6154,Z555,Z555⟩,(R u93 Z1487 93),Z2942,(R Z4454 u120 120)⟩,⟨⟨Z784,Z6442,Z784,Z784⟩,(R u100 Z1753 100),(R u64 (R u60 Z3283 60) 64),(R (R Z4900 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5402 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1146,(R Z6800 u52 52),Z1146,Z1146⟩,(R u109 Z2315 109),Z3644⟩,⟨⟨(R Z377 u40 40),Z5962,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1356,(R Z7437 u80 80),Z1356,Z1356⟩,Z2575,(R Z4176 u120 120)⟩,⟨⟨Z579,Z6224,Z579,Z579⟩,(R u29 Z1507 29),(R u60 Z3009 60),(R (R Z4696 u112 112) u120 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u100 Z1852 100),Z3375,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5096,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z6576,Z960,Z960⟩,(R u109 Z2121 109),Z3465⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z5526,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1193,Z7029,Z1193,Z1193⟩,(R u45 Z2398 45),Z3824⟩,⟨⟨Z497,Z6030,Z497,Z497⟩,⟨Z1406,(R Z7582 u52 52),Z1406,Z1406⟩,Z2731,(R (R Z4296 u84 84) u112 112)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6326 u52 52) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1583 93),(R u45 (R u29 Z3124 29) 45),(R Z4751 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5213 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1014 u52 52),(R Z6654 u52 52),(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z2199,Z3531⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z5697,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1220,Z7165,Z1220,Z1220⟩,(R u113 Z2510 113),(R (R Z3988 u72 72) u84 84)⟩,⟨⟨Z531,Z6106,Z531,Z531⟩,Z1442,(R u103 Z2827 103),(R Z4362 u126 126)⟩,⟨⟨Z747,Z6402,Z747,Z747⟩,(R (R Z1655 u80 80) u128 128),(R u64 Z3268 64),(R (R (R Z4795 u72 72) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5322 u84 84) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,(R Z6716 u80 80),Z1122,Z1122⟩,(R u60 Z2252 60),Z3591⟩,⟨⟨(R Z347 u72 72),(R Z5846 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1322,(R (R Z7405 u52 52) u80 80),Z1322,Z1322⟩,(R u49 Z2531 49),(R Z4104 u112 112)⟩,⟨⟨Z560,Z6182,Z560,Z560⟩,(R u93 Z1491 93),(R u60 Z2958 60),Z4492⟩,⟨⟨Z788,Z6458,Z788,Z788⟩,(R (R Z1787 u36 36) u39 39),Z3320,(R Z4916 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5413 u84 84) u120 120) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z6815,Z1155,Z1155⟩,(R u109 Z2320 109),Z3651⟩,⟨⟨Z429,Z5978,Z429,Z429⟩,⟨Z1369,(R Z7481 u80 80),Z1369,Z1369⟩,(R u49 Z2589 49),Z4198⟩,⟨⟨Z585,Z6246,Z585,Z585⟩,(R u93 Z1527 93),Z3043,(R Z4706 u112 112)⟩,⟨⟨Z894,(R Z6512 u52 52),Z894,Z894⟩,(R u104 (R u100 Z1857 100) 104),Z3393,Z5036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5133 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z986 u84 84),Z6584,(R Z986 u84 84),(R Z986 u84 84)⟩,Z2151,Z3491⟩,⟨⟨Z244,(R (R Z5579 u112 112) u126 126),Z244,Z244⟩,⟨Z1200,(R Z7070 u80 80),Z1200,Z1200⟩,(R u109 (R u103 Z2422 103) 109),Z3861⟩,⟨⟨Z505,Z6046,Z505,Z505⟩,⟨Z1413,Z7680,Z1413,Z1413⟩,Z2750,(R (R Z4308 u84 84) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u93 Z1593 93),(R u109 (R u93 Z3151 93) 109),(R (R Z4763 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5263 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z6662 u52 52),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2224,Z3540⟩,⟨⟨Z300,(R (R Z5703 u120 120) u126 126),Z300,Z300⟩,⟨Z1229,Z7203,Z1229,Z1229⟩,(R u113 Z2514 113),(R Z4002 u72 72)⟩,⟨⟨Z542,Z6118,Z542,Z542⟩,(R (R Z1464 u84 84) u124 124),Z2844,Z4370⟩,⟨⟨(R Z772 u80 80),Z6416,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u49 (R u1 Z1669 1) 49),(R u64 Z3273 64),(R (R Z4854 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5345 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1134,(R Z6780 u80 80),Z1134,Z1134⟩,Z2272,Z3620⟩,⟨⟨Z358,(R (R Z5858 u120 120) u126 126),Z358,Z358⟩,⟨Z1329,(R Z7412 u80 80),Z1329,Z1329⟩,(R u113 Z2551 113),Z4124⟩,⟨⟨Z566,Z6200,Z566,Z566⟩,(R u93 Z1495 93),(R (R Z2994 u124 124) u126 126),(R Z4546 u126 126)⟩,⟨⟨Z793,(R Z6470 u52 52),Z793,Z793⟩,(R u100 Z1799 100),Z3335,(R Z4932 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5438 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1170,(R Z6869 u52 52),Z1170,Z1170⟩,(R u109 Z2324 109),Z3759⟩,⟨⟨Z459,Z5994,Z459,Z459⟩,⟨Z1381,Z7498,Z1381,Z1381⟩,(R u113 Z2604 113),(R Z4234 u112 112)⟩,⟨⟨Z593,(R Z6270 u52 52),Z593,Z593⟩,(R u93 Z1532 93),(R Z3049 u124 124),(R Z4718 u120 120)⟩,⟨⟨Z906,Z6534,Z906,Z906⟩,(R u104 (R u100 Z1863 100) 104),Z3417,(R Z5050 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5183 u112 112) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z992,Z6596,Z992,Z992⟩,Z2184,Z3501⟩,⟨⟨Z263,(R Z5593 u112 112),Z263,Z263⟩,⟨Z1205,(R Z7077 u80 80),Z1205,Z1205⟩,(R Z2457 u40 40),Z3879⟩,⟨⟨Z509,Z6062,Z509,Z509⟩,⟨Z1418,Z7789,Z1418,Z1418⟩,(R (R Z2782 u120 120) u126 126),Z4318⟩,⟨⟨Z695,Z6366,Z695,Z695⟩,Z1623,Z3237,(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5305 u112 112) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z6676,Z1107,Z1107⟩,Z2238,Z3550⟩,⟨⟨Z321,(R (R Z5748 u120 120) u126 126),Z321,Z321⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z7320,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,(R u113 Z2518 113),(R (R Z4034 u72 72) u120 120)⟩,⟨⟨Z547,Z6136,Z547,Z547⟩,(R u29 Z1477 29),(R u49 Z2895 49),Z4418⟩,⟨⟨Z779,(R Z6428 u52 52),Z779,Z779⟩,Z1712,(R u64 Z3278 64),(R (R Z4892 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5386 u84 84) u102 102) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,(R Z6786 u80 80),Z1142,Z1142⟩,(R u45 Z2304 45),Z3637⟩,⟨⟨Z365,(R (R Z5868 u112 112) u126 126),Z365,Z365⟩,⟨Z1349,(R Z7425 u80 80),Z1349,Z1349⟩,(R u113 Z2555 113),Z4142⟩,⟨⟨Z572,(R Z6212 u52 52),Z572,Z572⟩,Z1500,Z2999,(R Z4668 u126 126)⟩,⟨⟨Z797,Z6482,Z797,Z797⟩,(R u100 Z1847 100),Z3355,(R Z4957 u102 102)⟩⟩,⟨⟨⟨Z162,(R (R Z5477 u102 102) u120 120),Z162,Z162⟩,⟨Z1175,(R Z6932 u80 80),Z1175,Z1175⟩,(R u45 Z2333 45),Z3773⟩,⟨⟨Z472,(R Z6006 u52 52),Z472,Z472⟩,⟨Z1385,Z7510,Z1385,Z1385⟩,(R u113 Z2614 113),(R Z4254 u84 84)⟩,⟨⟨Z601,(R Z6294 u80 80),Z601,Z601⟩,(R u29 Z1556 29),(R u64 (R u60 Z3058 60) 64),(R (R Z4735 u72 72) u84 84)⟩,⟨⟨Z927,(R Z6546 u52 52),Z927,Z927⟩,Z1943,Z3451,Z5062⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16358 ok16358)
