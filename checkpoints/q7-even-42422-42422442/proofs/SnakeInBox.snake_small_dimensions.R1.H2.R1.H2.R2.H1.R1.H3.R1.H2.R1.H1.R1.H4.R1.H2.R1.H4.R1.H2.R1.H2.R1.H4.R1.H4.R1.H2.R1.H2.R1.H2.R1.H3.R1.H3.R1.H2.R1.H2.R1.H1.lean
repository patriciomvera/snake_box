import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8707908115977032499214) (lf 57349)) (node (lf 1269899) (lf 14362632278) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 7896071241543333707806) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749))) (node (node (lf 13356032135) (lf 3440961) (lf 135250937036836) (lf 13356032135)) (node (lf 59926672416805) (lf 918844288233209928) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 13691125836) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1044925283906158628) (lf 7047258181) (lf 7047258181))) (node (node (lf 96217938927759) (lf 3408241) (lf 8781623047872106397734) (lf 96217938927759)) (node (lf 97318524526737) (lf 7379472327789397770256) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040681671) (lf 963870383332311094) (lf 16040681671) (lf 16040681671)) (node (lf 130307900154029) (lf 1071965573368102982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 954852741401444376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653868811560468630) (lf 963853890657894424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748119) (lf 1071941932593037320) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 6494001586253917896712) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597575) (lf 3391773) (lf 135249863294996) (lf 1597575)) (node (lf 10551960982613777399830) (lf 1008900880973979692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1144001175227334686) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 882790749182656534) (lf 1826911) (lf 1826911))) (node (node (lf 684626317392527492) (lf 3424585) (lf 127555697705016) (lf 684626317392527492)) (node (lf 130303739076749) (lf 963886874261880899) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 819749697698054188) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 1130534359494672422) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225005488064806924) (lf 3375485) (lf 9002893910262034235440) (lf 1225005488064806924)) (node (lf 8929043885775664726162) (lf 9371864802941729341456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123158994157712) (lf 9371909865326282195008) (lf 123158994157712) (lf 123158994157712)) (node (lf 140203773452463) (lf 1130534363923857512) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171548823) (lf 864776894858919964) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526453) (lf 7527046286976412385308) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603545) (lf 828747552983023628) (lf 48934106603545) (lf 48934106603545)) (node (lf 135256306680024) (lf 8560172030501967134728) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 9076897043945958047764) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 918833290969448500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630403) (lf 139649654702126) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 16845684774) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3490135) (lf 129756868477016) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 1144037461594194016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107668906121) (lf 7896026214343152943150) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 1130537658700693552) (lf 15638257831) (lf 15638257831))) (node (node (lf 12013707411) (lf 810737552788455440) (lf 9003074054247129382960) (lf 12013707411)) (node (lf 134702859460757) (lf 94568200896536) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 1144026463994773580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 81372987424776) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759301653) (lf 819741998096760862) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 918820093407363100) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 698140415144149006) (lf 14564384969) (lf 14564384969)) (node (lf 1148555360443547838) (lf 7969669056758351577100) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8707691947592964833302) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 100063074869302) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412634141899923931268) (lf 139650191573046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 15838961772) (lf 1990885) (lf 1990885))) (node (node (lf 112711552966797) (lf 3228003) (lf 8707755005684329529380) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 9371648630159615164432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13758980237) (lf 7896071253637961613364) (lf 13758980237) (lf 13758980237)) (node (lf 128108541542600) (lf 972885282054144068) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117108257235091) (lf 734173610880778264) (lf 8707836088069808390212) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 7895990173451506008088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9002984002601856041108) (lf 16845438984) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 8559964864919107715080) (lf 16443416757) (lf 16443416757))) (node (node (lf 119307280507017) (lf 13087637548) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 139648580960286) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130531059349127182) (lf 1827037) (lf 1827037)) (node (lf 3285391) (lf 82472901722126) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3375377) (lf 6789077440436839301140) (lf 548871)) (node (lf 10478164998020038606860) (lf 15033983072) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 7896107270340352737310) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1130522263658627092) (lf 6241820749) (lf 6241820749))) (node (node (lf 40133315338247) (lf 3227973) (lf 135251071254566) (lf 40133315338247)) (node (lf 90673421184014633310388236) (lf 109964249923656) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57730333745223) (lf 14227996756) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 1130500274633703462) (lf 7315693605) (lf 7315693605))) (node (node (lf 10671480971) (lf 3195253) (lf 9003074048749571244070) (lf 10671480971)) (node (lf 97318457409680) (lf 7379508356586416799760) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040648847) (lf 7822320312737077985344) (lf 16040648847) (lf 16040648847)) (node (lf 1067481769849749676) (lf 1107994370387132486) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 1008889885857701912) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 6715326497336932417564) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 1107970729612066824) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 7969786148149640167432) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1335443) (lf 3522845) (lf 6789149498030877360148) (lf 1335443)) (node (lf 855771350710796430) (lf 900815587817930787) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557171377) (lf 109962706092076) (lf 106115557171377) (lf 106115557171377)) (node (lf 6376054815) (lf 1130522263792844822) (lf 6376054815) (lf 6376054815))) (node (node (lf 900803498022609030) (lf 3440973) (lf 108864805060676) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 116555749425219) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668906183) (lf 7896125292435443646508) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986815079) (lf 1130504673351368752) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956877) (lf 3506557) (lf 8707755012281399296048) (lf 9731956877)) (node (lf 31339638464533) (lf 5829873772398985314328) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 918844282663174216) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 1130534364192292972) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 918841536836894748) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 7895990175650529263644) (lf 499763) (lf 499763)) (node (lf 53332287332425) (lf 1130512367516958732) (lf 53332287332425) (lf 53332287332425)) (node (lf 135255501242552) (lf 8707754990291166740488) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 118757322850326) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 98966986162228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 112162266251316) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305049) (lf 16845832248) (lf 15101305049) (lf 15101305049))) (node (node (lf 86321394720907) (lf 3293529) (lf 130857453863016) (lf 86321394720907)) (node (lf 131403519221931) (lf 5756068777307456864272) (lf 131403519221931) (lf 131403519221931)) (node (lf 1925323) (lf 7896071250339426730030) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 891813891691561016) (lf 16577781927) (lf 16577781927))) (node (node (lf 7748434236364146507923) (lf 900827137522073616) (lf 7969885253729721565240) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 105563317338136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 9371954913417183887446) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 7305577260705321746440) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846103) (lf 918823944785068062) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466523) (lf 9371909845535072895004) (lf 1466523) (lf 1466523)) (node (lf 123709622493337) (lf 738675560569667598) (lf 123709622493337) (lf 123709622493337)) (node (lf 1040481) (lf 101164465455116) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2617434119) (lf 3522871) (lf 7969885235038023893014) (lf 2617434119)) (node (lf 1035927981531652258) (lf 954868685058244672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47833655336967) (lf 123158187999296) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990887) (lf 16375513115) (lf 1990887) (lf 1990887))) (node (node (lf 7527046286980976582794) (lf 3211625) (lf 8707908128071660404772) (lf 7527046286980976582794)) (node (lf 35737416622125) (lf 94567664025616) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738445) (lf 9371846808334429126708) (lf 14832738445) (lf 14832738445)) (node (lf 15906726091) (lf 1130533261996294212) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339658901) (lf 783715955561054232) (lf 9003074065242245660740) (lf 99516339658901)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775720983) (lf 792718755695558664) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119309428007049) (lf 12214255651) (lf 119309428007049) (lf 119309428007049)) (node (lf 499741) (lf 7895990176750040891422) (lf 499741) (lf 499741)) (node (lf 1810587) (lf 1130537656418992142) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 107761669537806) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 96766955749396) (lf 1106053)) (node (lf 846763051944411276) (lf 17046683715) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 918821192918990878) (lf 12953575583) (lf 12953575583)) (node (lf 6241755165) (lf 1130537656821645332) (lf 6241755165) (lf 6241755165))) (node (node (lf 9740205138888510980100) (lf 3162439) (lf 118759067680816) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 954875282128011340) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933166948361) (lf 15033303136) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 891803996086911014) (lf 15906709733) (lf 15906709733))) (node (node (lf 11745353871) (lf 3211639) (lf 8560118009296671146032) (lf 11745353871)) (node (lf 1466419) (lf 8265006115321614434320) (lf 1466419) (lf 1466419)) (node (lf 1679505) (lf 9371846814931498893376) (lf 1679505) (lf 1679505)) (node (lf 1957999) (lf 1130533263338471512) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 1143997876692082712) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405158271937314840) (lf 98966515908636) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8191327264458147414166) (lf 698140415009931276) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577896633) (lf 9002803816279254106120) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 872488965) (lf 3473695) (lf 7231952420594004721684) (lf 872488965)) (node (lf 8191210140077751713934) (lf 918829986596020270) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304816) (lf 123156845821996) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743))) (node (node (lf 9597722763) (lf 3391829) (lf 134153572876356) (lf 9597722763)) (node (lf 26941189349415) (lf 1008923970718318659) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012101) (lf 954857686519414828) (lf 15638012101) (lf 15638012101)) (node (lf 7449927751) (lf 1130512369932877872) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316510998665) (lf 3506559) (lf 8781623053369664536624) (lf 97316510998665)) (node (lf 93091568025198314593337364) (lf 7379400274593406222360) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 963880278936961096) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 1130538762373087342) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6715326495144419672198) (lf 1008892084880957468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 417835) (lf 7896026204447548293148) (lf 417835) (lf 417835)) (node (lf 12691792317210438565912) (lf 1130531059214909452) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056427) (lf 9076770936559321677832) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 135249997512726) (lf 13221601413)) (node (lf 810742502000967812) (lf 864791194952532022) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 12080513076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 13288128539) (lf 942181) (lf 942181))) (node (node (lf 86321394720901) (lf 3473755) (lf 135255903092846) (lf 86321394720901)) (node (lf 105015240155279) (lf 6641512492847125954576) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551661581) (lf 9371846805035894243374) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 1130533261190987832) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46731190542357) (lf 1008895936393117712) (lf 8781623057767711047736) (lf 46731190542357)) (node (lf 1499191) (lf 117657945423896) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1130480481410842632) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846089) (lf 963859941058854942) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056347) (lf 95668115193886) (lf 2056347) (lf 2056347)) (node (lf 14564270233) (lf 1130500273023090702) (lf 14564270233) (lf 14564270233)) (node (lf 925761) (lf 8560081960708442816524) (lf 925761) (lf 925761)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 8781713111068560949270) (lf 10134560903)) (node (lf 3154485291) (lf 1008911880586788928) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 116561655005256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 16846340214) (lf 1925315) (lf 1925315))) (node (node (lf 25840603766799) (lf 3342697) (lf 8560081975002093977638) (lf 25840603766799)) (node (lf 62126769446959) (lf 105562780467216) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663175) (lf 1008905280094470196) (lf 1663175) (lf 1663175)) (node (lf 1941613) (lf 1130537660042870852) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 819738699561877528) (lf 9003074066341757288518) (lf 117110136316053)) (node (lf 135801968418967) (lf 9371810764144247308312) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 882790748243132424) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783987) (lf 108860778528776) (lf 17114783987) (lf 17114783987))) (node (node (lf 972878684850667656) (lf 13422362659) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 810734801861902366) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 129751902421006) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3162391) (lf 118757188632596) (lf 1597573)) (node (lf 8117414155484147122316) (lf 864785690951942188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 963857189192777758) (lf 17114325175) (lf 17114325175)) (node (lf 15101304989) (lf 738675561106538518) (lf 15101304989) (lf 15101304989))) (node (node (lf 84122371432583) (lf 3293511) (lf 135251742343216) (lf 84122371432583)) (node (lf 97318390243469) (lf 112161125695564) (lf 97318390243469) (lf 97318390243469)) (node (lf 12101460469257547055112) (lf 783720900679024684) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443613413) (lf 1044926383417786406) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3309943) (lf 7969876242132420296752) (lf 26939175854093)) (node (lf 12148170899) (lf 7896107262643771342864) (lf 12148170899) (lf 12148170899)) (node (lf 15101173961) (lf 7896161332227578953792) (lf 15101173961) (lf 15101173961)) (node (lf 13503584176538450182190) (lf 1130537661385048152) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 100615582834835) (lf 810737553593761820) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719513) (lf 117658213859356) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 747682759690207244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580633) (lf 8707691939896383438856) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 9002839851673342902292) (lf 1409392645)) (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 1107970730551590934) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 129755660517446) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 7527082325669036064814) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 1130531061630828592) (lf 6912794663) (lf 6912794663))) (node (node (lf 792713258540826760) (lf 734173610343907344) (lf 8781695110963702595632) (lf 792713258540826760)) (node (lf 103916265447573) (lf 7379409281792660979736) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 954875278705459276) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194609) (lf 78074452492296) (lf 7584194609) (lf 7584194609))) (node (node (lf 7896026205551489900678) (lf 774706001822973982) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548459) (lf 7822320292945868685340) (lf 1548459) (lf 1548459)) (node (lf 14564384981) (lf 1098963530625744908) (lf 14564384981) (lf 14564384981)) (node (lf 8523800687) (lf 5534689831825006821388) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1105927) (lf 3211569) (lf 8707655918795945803798) (lf 1105927)) (node (lf 8412526040113556504708) (lf 954863182198366262) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 112162400469046) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 14496784472) (lf 942187) (lf 942187))) (node (node (lf 112711552868493) (lf 3408225) (lf 7969786163542802956324) (lf 112711552868493)) (node (lf 131403384938639) (lf 684626315713904656) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249124504285601153036) (lf 963865985285799982) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1621357445551800392) (lf 1130538758749208632) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 83417800140907063963435012) (lf 1144003925214478352) (lf 7969885260326791331908) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 7379472332187444281368) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1130484879457419272) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 6493929528659879837704) (lf 16443662549) (lf 16443662549))) (node (node (lf 84122774184073) (lf 86868935335966) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 116558836432926) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 1130512367651176462) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 8707836057283482812428) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 108862657576996) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 105560633008192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118210990497927) (lf 139651399532616) (lf 118210990497927) (lf 118210990497927)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 87420906365067) (lf 3162479) (lf 7969876236634862157862) (lf 87420906365067)) (node (lf 62125695672337) (lf 117657408552976) (lf 62125695672337) (lf 62125695672337)) (node (lf 1958087) (lf 7896107283534492270646) (lf 1958087) (lf 1958087)) (node (lf 62129722466349) (lf 1130522267014070342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 900803493190197272) (lf 9003074076237361938520) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 900803495874592792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 972862740790706184) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 130851011411976) (lf 17114783959) (lf 17114783959))) (node (node (lf 253979) (lf 13691543628) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 8264961087021922041886) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1130500273425743892) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 7969786151448175050766) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3162383) (lf 8781713106670514438158) (lf 90117)) (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 864777997390446622) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 891797948303196180) (lf 6510321741) (lf 6510321741))) (node (node (lf 7305658333200028598407) (lf 3547567) (lf 107763280150566) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 954873083104755784) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964805) (lf 139651667968076) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258149) (lf 1071946881670430756) (lf 7047258149) (lf 7047258149))) (node (node (lf 10671497359) (lf 3482023) (lf 9002983976757023670310) (lf 10671497359)) (node (lf 106114751783057) (lf 7527046280379342618640) (lf 106114751783057) (lf 106114751783057)) (node (lf 13624729743) (lf 9371909859828724056118) (lf 13624729743) (lf 13624729743)) (node (lf 130307497500845) (lf 1130534361642156102) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957683957892) (lf 954846689523949592) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 9371909843336049639448) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 1130534357481406472) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421719) (lf 8707610875103090622472) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1204363) (lf 3440925) (lf 7231862348601457147924) (lf 1204363)) (node (lf 10551960982613777399822) (lf 94568939651116) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362543153) (lf 95669054717996) (lf 4362543153) (lf 4362543153)) (node (lf 6510338135) (lf 1130511268676403222) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379382255801213173892) (lf 3457353) (lf 129754720993336) (lf 7379382255801213173892)) (node (lf 6936768500368374268044) (lf 963886881576763476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564270279) (lf 864785693971841068) (lf 14564270279) (lf 14564270279)) (node (lf 15369543845) (lf 1098969578946330662) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225005488064790536) (lf 3391869) (lf 9076680886557006659632) (lf 1225005488064790536)) (node (lf 1482805) (lf 9371900831738748370960) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1008911877164236864) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1130537662458789992) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 900805692213452828) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416622745) (lf 7895981168451274506268) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 882790748511567884) (lf 53332287348809) (lf 53332287348809)) (node (lf 135256306679992) (lf 8707745983091911983112) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 101165136543766) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 954862087988478004) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1663171) (lf 100067638165556) (lf 1663171) (lf 1663171)) (node (lf 6510338137) (lf 11812429872) (lf 6510338137) (lf 6510338137))) (node (node (lf 42334217805837) (lf 3539287) (lf 134154915053656) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 1144037459110920259) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 819750797209681966) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 1130538758212337712) (lf 16040911047) (lf 16040911047))) (node (node (lf 14161191059) (lf 819744752043212816) (lf 7969876246530466807864) (lf 14161191059)) (node (lf 134702322458773) (lf 95667712540696) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 1008922872280514644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 6051198663690790535176) (lf 7852679219) (lf 7852679219))) (node (node (lf 48929945346069) (lf 864780749256523806) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564827) (lf 9371864809538799108124) (lf 1564827) (lf 1564827)) (node (lf 14564384921) (lf 1130485979371716622) (lf 14564384921) (lf 14564384921)) (node (lf 1148555359906676926) (lf 8707538819708075819020) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 7969876227838769135638) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 109964048269376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 16846258284) (lf 1876163) (lf 1876163))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 8707836070477622345764) (lf 6346382602072256233604)) (node (lf 8781505959783715618958) (lf 86871082516496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738501) (lf 864790092018352180) (lf 14832738501) (lf 14832738501)) (node (lf 7449976939) (lf 1130522266879852612) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 711652308504789016) (lf 8781623064364780814404) (lf 99516339626131)) (node (lf 101717107957927) (lf 783709905562746904) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 738675560167014408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 8707538817509052563464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101715094446217) (lf 11678277678) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 7527046288075924013086) (lf 499765) (lf 499765)) (node (lf 1810643) (lf 1130533258372415502) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 90169483231246) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548875) (lf 3408145) (lf 7969669061156398088212) (lf 548875)) (node (lf 85837127663780156267462668) (lf 1335408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8523341855) (lf 900806794409476126) (lf 8523341855) (lf 8523341855)) (node (lf 761941) (lf 1130531059751780372) (lf 761941) (lf 761941))) (node (node (lf 40133852274697) (lf 3260741) (lf 101166881374256) (lf 40133852274697)) (node (lf 90673421238059478307651596) (lf 1144024264971190339) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166964745) (lf 139652204838996) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 1130504672680280102) (lf 7852564549) (lf 7852564549))) (node (node (lf 11745222795) (lf 3228021) (lf 7231952435987167510576) (lf 11745222795)) (node (lf 864788446912544912) (lf 7379517363785671557136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1071978770662473870) (lf 7896107289032050409536) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307833036972) (lf 1130538759688732742) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 47830836387863) (lf 89620399128600) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 7895918118056491204636) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372058511608756486326) (lf 8560081958509419560968) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597587) (lf 3359007) (lf 9002758786880050085908) (lf 1597587)) (node (lf 999886538786652302) (lf 900815593925050414) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 869299194305118384) (lf 112161729380396) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8523603999) (lf 1044920335768289302) (lf 8523603999) (lf 8523603999))) (node (node (lf 900803498022609028) (lf 3457357) (lf 118760409858116) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 1144030864524427348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 8265060173910305767468) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 882802294390292528) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316511015049) (lf 3539325) (lf 9002902917461288992816) (lf 97316511015049)) (node (lf 64325255864357) (lf 85772107743256) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309199059) (lf 9371864833728054919240) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 1130537662727225452) (lf 7584211053) (lf 7584211053))) (node (node (lf 100615985488007) (lf 954852741669879836) (lf 100615985488007) (lf 100615985488007)) (node (lf 499755) (lf 783712104586002460) (lf 499755) (lf 499755)) (node (lf 53332287332377) (lf 972862741059141644) (lf 53332287332377) (lf 53332287332377)) (node (lf 134155989614776) (lf 8560262102494514708488) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 127553416003606) (lf 13221568645)) (node (lf 99517413499013) (lf 98963563241524) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336097181701) (lf 116560312827956) (lf 42336097181701) (lf 42336097181701)) (node (lf 123709958095064) (lf 13153894427) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 95117487743115) (lf 3359067) (lf 135255500439656) (lf 95117487743115)) (node (lf 105015240155303) (lf 5829855753602429288464) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663115) (lf 864786793483468846) (lf 1663115) (lf 1663115)) (node (lf 15503777959) (lf 1130512370469748792) (lf 15503777959) (lf 15503777959))) (node (node (lf 1220629) (lf 954852740864573456) (lf 8707755016679445807160) (lf 1220629)) (node (lf 9002839869819446395028) (lf 109961363914776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1144031961552912470) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880275) (lf 7969660047360073564168) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759285257) (lf 918821190502998046) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 1008892085954936860) (lf 2056371) (lf 2056371)) (node (lf 14564368537) (lf 747682759824424974) (lf 14564368537) (lf 14564368537)) (node (lf 1040449) (lf 108861046964236) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4764917767) (lf 3178809) (lf 8560181045397803286550) (lf 4764917767)) (node (lf 1035923583015338118) (lf 954868679756505152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504451858498) (lf 12885819456) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892547) (lf 16846323828) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 8781713118765142343716) (lf 7527046286980775231620)) (node (lf 26941189365777) (lf 95667175669776) (lf 26941189365777) (lf 26941189365777)) (node (lf 15906480269) (lf 7822338320538517733428) (lf 15906480269) (lf 15906480269)) (node (lf 15906726059) (lf 1071964473856475204) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525703317) (lf 810737553325326360) (lf 8560262136579375169606) (lf 117108525703317)) (node (lf 135802102669479) (lf 819738702581776408) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254343) (lf 1130500272620437512) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086116386390102) (lf 96766150443016) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 828746454143238280) (lf 12215148598) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 783713204097630238) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 698140415546802196) (lf 1827027) (lf 1827027)) (node (lf 3514795) (lf 108861181181966) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3227925) (lf 101165002326036) (lf 1138821)) (node (lf 990878240020267148) (lf 17047249022) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 7896161313535881281566) (lf 17114341567) (lf 17114341567)) (node (lf 761885) (lf 1130538756333289492) (lf 761885) (lf 761885))) (node (node (lf 9740205143286557491204) (lf 3211591) (lf 127555160834096) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 954875276826345539) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 139653010145376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1130512369261789222) (lf 16443580645) (lf 16443580645))) (node (node (lf 6420178585566483398790) (lf 3228023) (lf 8707691961886615994416) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 864770300809052176) (lf 3691421747) (lf 3691421747)) (node (lf 1843401) (lf 7822338327135587500096) (lf 1843401) (lf 1843401)) (node (lf 69826572574767) (lf 1071975468972752984) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447049751) (lf 711654507528044572) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 109961632350236) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 10403020812) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798361) (lf 9076590792574226530312) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 7305739396888977145876) (lf 1409359877)) (node (lf 303139) (lf 1008901980485607470) (lf 303139) (lf 303139)) (node (lf 106115624272048) (lf 11543642156) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321375) (lf 1130534358420930582) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624254603) (lf 3424597) (lf 135253084520516) (lf 13624254603)) (node (lf 26941189316623) (lf 117658683834454) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490495625) (lf 963864885774172204) (lf 13490495625) (lf 13490495625)) (node (lf 7449927719) (lf 972874286937866288) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940489) (lf 13087146019) (lf 9002983982254581809200) (lf 9731940489)) (node (lf 101716973740197) (lf 702645112269930520) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 1008916275210747976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584210993) (lf 5460866824533992112136) (lf 7584210993) (lf 7584210993))) (node (node (lf 7895918115861830975622) (lf 89620667564060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11584834534455200006170) (lf 7896071240443822080028) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12691760790363645214744) (lf 1130533258238197772) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 958573) (lf 8781713103371979554824) (lf 958573) (lf 958573)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 8707601875600417259542) (lf 11074183301)) (node (lf 1026919682631049378) (lf 864791188510081078) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 139650057355316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 13288824902) (lf 827427) (lf 827427))) (node (node (lf 95117487743109) (lf 3539291) (lf 135256305746036) (lf 95117487743109)) (node (lf 131404458762415) (lf 6715299469142098378768) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285601153092) (lf 7896161322331974303790) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1621357445551800420) (lf 1071957876786708536) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46732801155093) (lf 1008885487811190800) (lf 9002983986652628320312) (lf 46732801155093)) (node (lf 31339772796967) (lf 123155503644696) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307415701) (lf 698136016694919176) (lf 119311307415701) (lf 119311307415701)) (node (lf 64329148440629) (lf 9002677715489687502856) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10330573011789929414664) (lf 963857187447791646) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227824150015983770) (lf 100066161770526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8265118743802991411352) (lf 882790748645785614) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 794689) (lf 8707691942095406694412) (lf 794689) (lf 794689)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 9003074039953478221846) (lf 11208302727)) (node (lf 11745468587) (lf 1008911876090257472) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 117661166649416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925283) (lf 747687708499165220) (lf 1925283) (lf 1925283))) (node (node (lf 81604190059559036492267526) (lf 3195245) (lf 8707655927592038826022) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 109960827043856) (lf 62125695688721) (lf 62125695688721)) (node (lf 1958091) (lf 1144013269855240244) (lf 1958091) (lf 1958091)) (node (lf 59930564993069) (lf 1130538759554515012) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516339626117) (lf 864780748853870616) (lf 8707908156658962727000) (lf 99516339626117)) (node (lf 105015642742935) (lf 7822320290746845429784) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1130511267736879112) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880279) (lf 118756383326216) (lf 16577880279) (lf 16577880279))) (node (node (lf 972878684850651272) (lf 13423108168) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 7084369466302363254814) (lf 12685058205) (lf 12685058205)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 130851414065166) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3211543) (lf 127553281785876) (lf 1138823)) (node (lf 1302559) (lf 918828892922937388) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 9371909846634584522782) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 747682760361295894) (lf 14832804045) (lf 14832804045))) (node (node (lf 110510650499207) (lf 3342663) (lf 107764488110136) (lf 110510650499207)) (node (lf 130304007577765) (lf 112157702848579) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512069) (lf 7527082324569524437036) (lf 13490512069) (lf 13490512069)) (node (lf 15906676933) (lf 1130531060959739942) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175854089) (lf 3449251) (lf 8560172052492199690288) (lf 26939175854089)) (node (lf 16308936883) (lf 900799097828081680) (lf 16308936883) (lf 16308936883)) (node (lf 13758963857) (lf 954868681635692608) (lf 13758963857) (lf 13758963857)) (node (lf 17114718443) (lf 1130538760896692312) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 810733699330375708) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 123155772080156) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 1130494775330652172) (lf 1777753) (lf 1777753)) (node (lf 16443580601) (lf 9002839845076273135624) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 9076626827968315326484) (lf 2483134469)) (node (lf 1400995) (lf 864790088998453300) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 117659421818926) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 11007123492) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 3408215) (lf 134153707094086) (lf 1155085)) (node (lf 34637770711055) (lf 123156241973344) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638143177) (lf 810743597954924590) (lf 15638143177) (lf 15638143177)) (node (lf 16040927463) (lf 1130533260654116912) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 10939924496) (lf 9003056039848619868208) (lf 1204243)) (node (lf 101716973625493) (lf 8264852997332330070040) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 963882477960216652) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161841) (lf 6493893499862860808200) (lf 7584161841) (lf 7584161841))) (node (node (lf 7896026205551422750854) (lf 810737553727979550) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548443) (lf 900805694897848348) (lf 1548443) (lf 1548443)) (node (lf 119311441764505) (lf 1130537656284774412) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093884494345342271550) (lf 81373255860236) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 9002803823975835500566) (lf 1006706695)) (node (lf 1368103) (lf 963870381587324982) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 117659958689846) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 16846094424) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3514795) (lf 8707655926492527198244) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 9371630615761105649680) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939107644646129676) (lf 9371909855430677545006) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621357445551784008) (lf 891820483057057819) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 83418980840614172431630340) (lf 1143993478645571600) (lf 8560181070686570725444) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 774702706307989528) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 698140414741495816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662517) (lf 6789077433839769534472) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715094462613) (lf 1144003926154002462) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 778315) (lf 972862741193359374) (lf 778315) (lf 778315)) (node (lf 3219847) (lf 9002983962463372509196) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 118758262374436) (lf 13355835527)) (node (lf 1417261) (lf 1144019869408149568) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 116561923440716) (lf 14430036103) (lf 14430036103)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069))) (node (node (lf 96216999387275) (lf 3244399) (lf 8707745999584586399782) (lf 96216999387275)) (node (lf 62126769446929) (lf 123154966773776) (lf 62126769446929) (lf 62126769446929)) (node (lf 1630351) (lf 900819988549009462) (lf 1630351) (lf 1630351)) (node (lf 59930162339885) (lf 1044943975603830854) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 6641530511650192507012) (lf 900827138058944536) (lf 9003083083436616695896) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 9371846792941266337816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 1130522262853320712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 134149546344456) (lf 17114783927) (lf 17114783927))) (node (node (lf 1286299) (lf 13691805772) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 819742001116659742) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 828747553519894548) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 8560081961807954444302) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 82473304375316) (lf 90119)) (node (lf 10478164980977407000588) (lf 15033720928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 9371810767442782191646) (lf 8523341879) (lf 8523341879)) (node (lf 794717) (lf 1130512368053829652) (lf 794717) (lf 794717))) (node (node (lf 1122313) (lf 3178821) (lf 108862791794726) (lf 1122313)) (node (lf 59926403915789) (lf 954873077803057219) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 117661971955796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 1098968479434702884) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745239183) (lf 3539315) (lf 8707908129171172032550) (lf 11745239183)) (node (lf 106114751766673) (lf 774698308261478416) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040681615) (lf 1008906379606097974) (lf 16040681615) (lf 16040681615)) (node (lf 130307833233612) (lf 1098987171132375110) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7822230220957885309060) (lf 963859940656201752) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953558581) (lf 1008889886931681304) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 1098963530357309448) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310421687) (lf 7231916385199915925512) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1335435) (lf 3473693) (lf 7969732111551181389844) (lf 1335435)) (node (lf 105014031999119) (lf 810743601377476654) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 98967589650476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510338079) (lf 891797948437413910) (lf 6510338079) (lf 6510338079))) (node (node (lf 900799099506311300) (lf 3375437) (lf 130854232637496) (lf 900799099506311300)) (node (lf 8707709976289488486564) (lf 1008922871206674499) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 7527172396562072010796) (lf 15638012103) (lf 15638012103)) (node (lf 1892455) (lf 1130537658029604902) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 3416479) (lf 7969885249331675054128) (lf 79724190736521)) (node (lf 31339638579237) (lf 1008885488885170192) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167571) (lf 9371954901322555981888) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1108013062084804712) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 900827138327379996) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 774704905331245084) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 1130511268005314572) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306548920) (lf 7969885227341442498568) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 107762206408726) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 963869282075697204) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 16845766704) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 80999653353768227677749252) (lf 3211609) (lf 135254426697816) (lf 80999653353768227677749252)) (node (lf 97318524510375) (lf 139646433361987) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 882806692436803640) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013723795) (lf 864780748316999696) (lf 8707746009480191049784) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 98966247473176) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530437) (lf 1144030862041284692) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651122103080490516530) (lf 6789068426640514777096) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 31337759301641) (lf 864777994370547742) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 954848890426392604) (lf 2056383) (lf 2056383)) (node (lf 123709622493385) (lf 10403037198) (lf 123709622493385) (lf 123709622493385)) (node (lf 9408965512754617893054) (lf 90169349013516) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 8560172038198548529174) (lf 2617368583)) (node (lf 100617059360903) (lf 900825483422752832) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 15973179502) (lf 1876131) (lf 1876131))) (node (node (lf 7526974222789667537028) (lf 3342691) (lf 8781623046772594769956) (lf 7526974222789667537028)) (node (lf 8781505959233624260750) (lf 6715326490739862650896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15906480325) (lf 7527172400960118521908) (lf 15906480325) (lf 15906480325)) (node (lf 7315742795) (lf 1044942876092203076) (lf 7315742795) (lf 7315742795))) (node (node (lf 117108525670547) (lf 10939990040) (lf 9002983993249698086980) (lf 117108525670547)) (node (lf 101717107957911) (lf 9371729699350954491928) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834291348) (lf 747682759421771784) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2023543) (lf 9076473698983914684424) (lf 2023543) (lf 2023543))) (node (node (lf 119307280490633) (lf 13087653934) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 7895981169550786134046) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 1071941932995690510) (lf 1810635) (lf 1810635)) (node (lf 3326211) (lf 91268994875406) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3457297) (lf 9002686729286012026900) (lf 548883)) (node (lf 103914386137229) (lf 1597552) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 9371846796239801221150) (lf 12953575607) (lf 12953575607)) (node (lf 6241820701) (lf 1130533258775068692) (lf 6241820701) (lf 6241820701))) (node (node (lf 9739988966106397196292) (lf 3293509) (lf 107763951239216) (lf 9739988966106397196292)) (node (lf 90673421238059478307602444) (lf 1144024269602144328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 123159664394326) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 882796796832153638) (lf 7852564517) (lf 7852564517))) (node (node (lf 96217938911367) (lf 3277173) (lf 7305739412282139934768) (lf 96217938911367)) (node (lf 105564995960976) (lf 819734304535265296) (lf 105564995960976) (lf 105564995960976)) (node (lf 1679561) (lf 8265042170506912530496) (lf 1679561) (lf 1679561)) (node (lf 1067481769849749676) (lf 1044953871208480856) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447000599) (lf 83570400452632) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405154423445291032) (lf 711654510547943452) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116066455) (lf 698136016963354636) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896681) (lf 8707655911099364409352) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 999903581552459926) (lf 900815587818102830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 869299194305118384) (lf 116559775957036) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321431) (lf 1130531059885998102) (lf 15101321431) (lf 15101321431))) (node (node (lf 1138699) (lf 3490125) (lf 127556503011396) (lf 1138699)) (node (lf 8707709976289488437388) (lf 1144030862041055299) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147913) (lf 918828889500385324) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 1130511270421233712) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956873) (lf 3383707) (lf 8560262124484747264048) (lf 9731956873)) (node (lf 64325255864341) (lf 6346382606463792283672) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916691) (lf 954873079682203720) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 1099009161364930670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118208171532423) (lf 954848888547205148) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 7379508363183486566428) (lf 516139) (lf 516139)) (node (lf 48933972287513) (lf 1130522263121756172) (lf 48933972287513) (lf 48933972287513)) (node (lf 2089211) (lf 8707836055084459556872) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 129752439291926) (lf 10000375941)) (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734143692805) (lf 117659824472116) (lf 46734143692805) (lf 46734143692805)) (node (lf 843877) (lf 13154607172) (lf 843877) (lf 843877))) (node (node (lf 95118293049483) (lf 3391835) (lf 134156257230956) (lf 95118293049483)) (node (lf 97318524477583) (lf 83572547584016) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9371810776238875213870) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1130522266074546232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29139004465171) (lf 963859940119330832) (lf 9002902921859335503928) (lf 29139004465171)) (node (lf 9002857884217955877012) (lf 112160387203096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237829) (lf 1144037459111051360) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243))) (node (node (lf 48929945329673) (lf 954852741804097566) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 1144000075715706908) (lf 1400987) (lf 1400987)) (node (lf 15101272265) (lf 1130494775464869902) (lf 15101272265) (lf 15101272265)) (node (lf 8523751489) (lf 129751768203276) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4765048839) (lf 3211577) (lf 8707836062781040951318) (lf 4765048839)) (node (lf 1035927981061849222) (lf 963875884313002048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027664485213765386246) (lf 139650862661696) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892515) (lf 16509747227) (lf 1892515) (lf 1892515))) (node (node (lf 7527046286980976582788) (lf 3260777) (lf 7231916401692590342182) (lf 7527046286980976582788)) (node (lf 62125695688749) (lf 98965710602256) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886822541) (lf 918833287546896436) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 1130534361507938372) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190661) (lf 810731500307120152) (lf 8707836089169320017990) (lf 99516071190661)) (node (lf 135802102669463) (lf 9371765728147973521432) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 828747552714588168) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086116386390070) (lf 101164197019656) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 972861642219094152) (lf 12886237248) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 7379508364282998194206) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130485979774369812) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 118756785979406) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 107762072190996) (lf 1204357)) (node (lf 990895282651873428) (lf 783720896249823267) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 954849989938020382) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 10403102742) (lf 15101305045) (lf 15101305045))) (node (node (lf 9740205143287027277830) (lf 3227975) (lf 129754184122416) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 963882476215304259) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745161) (lf 17046683760) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 972868789379727398) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3252619) (lf 8781478938181588418608) (lf 1187857)) (node (lf 7717953587) (lf 9371810759746200797200) (lf 7717953587) (lf 7717953587)) (node (lf 1646737) (lf 7896125303430559924288) (lf 1646737) (lf 1646737)) (node (lf 13503584177088541573222) (lf 1130534362850115672) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 84023517546404981246148614) (lf 10940022812) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 112160655638556) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076770979996205891734) (lf 16845471756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577798329) (lf 7305739390291907379208) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 7969822183543728963604) (lf 2483101701)) (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 106115490054320) (lf 100067235512366) (lf 106115490054320) (lf 106115490054320)) (node (lf 1827031) (lf 1098963531296833558) (lf 1827031) (lf 1827031))) (node (node (lf 11476787339) (lf 3473749) (lf 118760544075846) (lf 11476787339)) (node (lf 61026184060967) (lf 117655261069379) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906181) (lf 1008900882047959084) (lf 128107668906181) (lf 128107668906181)) (node (lf 7986798663) (lf 1130522265537675312) (lf 7986798663) (lf 7986798663))) (node (node (lf 11879456909) (lf 734170311808974864) (lf 9076770958549554233392) (lf 11879456909)) (node (lf 101716973740181) (lf 9371648634557661675544) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 9371954905720602493000) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 76974940848136) (lf 7584194665) (lf 7584194665))) (node (node (lf 7896026205551489900690) (lf 85769423708188) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564861) (lf 864776897878818844) (lf 1564861) (lf 1564861)) (node (lf 12691792317210304249880) (lf 1071941932861472780) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 892989) (lf 9003074032256896827400) (lf 892989) (lf 892989)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 6789149499130388987926) (lf 13221666949)) (node (lf 1026915284114751620) (lf 900819985864613942) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 105565330604086) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 16845946950) (lf 942183) (lf 942183))) (node (node (lf 95118293082253) (lf 3318163) (lf 7969741127546529169444) (lf 95118293082253)) (node (lf 131403519221903) (lf 7379382255796850196496) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052438445024641036) (lf 954858786031042606) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960349040712) (lf 1130534360702631992) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29139004465157) (lf 89619862257680) (lf 8781713129760258621496) (lf 29139004465157)) (node (lf 31339772796951) (lf 10201464856) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 1130481580922486792) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 9076464691784659927048) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330573028832560988180) (lf 1008893184392585246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548349) (lf 109961766567966) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 1130511268139532302) (lf 778333) (lf 778333)) (node (lf 3162371) (lf 9002839847275296391180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 96768029491236) (lf 13355786375)) (node (lf 15772000427) (lf 1008913531800387648) (lf 15772000427) (lf 15772000427)) (node (lf 14430052551) (lf 123158724870216) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 792723704772952100) (lf 1990851) (lf 1990851))) (node (node (lf 9961376916589078724614) (lf 3244397) (lf 8781442903887011250214) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 112159850332176) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663119) (lf 864791191529979958) (lf 1663119) (lf 1663119)) (node (lf 7584194637) (lf 972886377069330459) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108525670533) (lf 864774695835664408) (lf 8781695132953935151192) (lf 117108525670533)) (node (lf 135801968320663) (lf 7896107267041817853976) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 891797947497889800) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 127552476479496) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 7379517371482252951582) (lf 12684992669) (lf 12684992669)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 3260681) (lf 135249460641806) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 129752305074196) (lf 1204359)) (node (lf 10551816850382935736334) (lf 954857689941966892) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 1008893185466564638) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 792718756635082774) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370119) (lf 3375433) (lf 108863999754296) (lf 110511187370119)) (node (lf 103915728511117) (lf 1144026463994478659) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125765) (lf 7822230229749414133804) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 1130533259983028262) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175837705) (lf 3187075) (lf 8707746005082144538672) (lf 26939175837705)) (node (lf 12282388627) (lf 9371846788543219826704) (lf 12282388627) (lf 12282388627)) (node (lf 15101173905) (lf 8265105220901695832128) (lf 15101173905) (lf 15101173905)) (node (lf 140203773485231) (lf 1130533264412213352) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 819740898585133084) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 10469900316) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348821) (lf 792718755963994124) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443449529) (lf 7305793433487435923464) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8707836061681529323540) (lf 4630618117)) (node (lf 1466531) (lf 900818892459933748) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 1826975) (lf 16845668388) (lf 1826975) (lf 1826975))) (node (node (lf 24740957921293) (lf 3424599) (lf 135253218738246) (lf 24740957921293)) (node (lf 61027123585063) (lf 123152819290179) (lf 61027123585063) (lf 61027123585063)) (node (lf 14564270217) (lf 7084369475098456277038) (lf 14564270217) (lf 14564270217)) (node (lf 16577798375) (lf 1071953478740197424) (lf 16577798375) (lf 16577798375))) (node (node (lf 1543675923) (lf 13087408144) (lf 9076843016143592292400) (lf 1543675923)) (node (lf 134702591025317) (lf 711652311524687896) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 9371909871923351961676) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 8707502788712033533960) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1253401) (lf 810734798842003486) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 7822338307344378200092) (lf 2056381) (lf 2056381)) (node (lf 15101272279) (lf 1107970729880502284) (lf 15101272279) (lf 15101272279)) (node (lf 1148555360443678942) (lf 8707529812508821061644) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1543577607) (lf 3424565) (lf 7305739397988488773654) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 1008906378532118582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167502018) (lf 123157516910646) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 15570526312) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3162467) (lf 7969876235535350530084) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 7379400270195359711248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601103884) (lf 1008901981559586862) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257865) (lf 891820488761327684) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321931657363) (lf 734172511369134104) (lf 8707755023276515573828) (lf 86321931657363)) (node (lf 65424633159703) (lf 9371720692151699734552) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 1130485978969063432) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 7305586267904576503816) (lf 16443547861) (lf 16443547861))) (node (node (lf 119307280507029) (lf 1144001175226966046) (lf 119307280507029) (lf 119307280507029)) (node (lf 532541) (lf 123155906297886) (lf 532541) (lf 532541)) (node (lf 679963) (lf 1130522263255973902) (lf 679963) (lf 679963)) (node (lf 3227907) (lf 8781713105571002810380) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 127554355527716) (lf 11208417415)) (node (lf 59926403964965) (lf 1144019866924638272) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503777927) (lf 117661435084876) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956875) (lf 3285391) (lf 8707755006783841157158) (lf 9731956875)) (node (lf 11216124826914795126800) (lf 9664593936) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826959) (lf 7896125297933001785398) (lf 1826959) (lf 1826959)) (node (lf 7315497005) (lf 1130531063107223622) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822122132367603810436) (lf 918823944382414872) (lf 8781713156148537688168) (lf 7822122132367603810436)) (node (lf 9076626847213796245654) (lf 918817894384107544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748167) (lf 1130531058946473992) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 135249057988616) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302683) (lf 14228414548) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 1130504671472320532) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 8707836058382994440206) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286727) (lf 3244303) (lf 6124994653782087483412) (lf 286727)) (node (lf 10478164998020038606868) (lf 15033172035) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 7822320294045380313118) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 972862741596012564) (lf 6510321693) (lf 6510321693))) (node (node (lf 13745036271623) (lf 3195205) (lf 118758396592166) (lf 13745036271623)) (node (lf 90673421238059478307651620) (lf 954873085252239432) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 123159530176596) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 792724804284579878) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3178869) (lf 8781713119864653971494) (lf 96217938911371)) (node (lf 105564995961004) (lf 9371720687753653223440) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966907023) (lf 7527172407557188288576) (lf 14966907023) (lf 14966907023)) (node (lf 130307833233580) (lf 1130537660177088582) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1237015) (lf 963853888912908312) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 1143997876692451352) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 1130537656016338952) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323383) (lf 7305703361494888349704) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597579) (lf 3490077) (lf 8560027921910960783380) (lf 1597579)) (node (lf 122606218043535) (lf 864786796906020910) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691389105) (lf 105564659515436) (lf 106115691389105) (lf 106115691389105)) (node (lf 8523604055) (lf 1130512368188047382) (lf 8523604055) (lf 8523604055))) (node (node (lf 900803497552822404) (lf 3391821) (lf 135252279214136) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 116559172206676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512009) (lf 900814490990870572) (lf 13490512009) (lf 13490512009)) (node (lf 7449944167) (lf 1130538757541249062) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015053) (lf 3441021) (lf 8560181059691454447664) (lf 97316511015053)) (node (lf 33538930286629) (lf 9371954874934276915216) (lf 33538930286629) (lf 33538930286629)) (node (lf 7718215763) (lf 1144019866925006912) (lf 7718215763) (lf 7718215763)) (node (lf 1144045712696983726) (lf 1130538761970434152) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 918820090991370268) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 9371720694350722990108) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 891797947766325260) (lf 48934106505241) (lf 48934106505241)) (node (lf 1108019664322756792) (lf 8560181037701221892104) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 108861718052886) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1008905279020490804) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613893) (lf 109963242962996) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 12349300792) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000834017446539126980612) (lf 3277145) (lf 129757942218856) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 139651063988336) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679563) (lf 7379562416274619760686) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 1130511270958104632) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161207443) (lf 864770297789153296) (lf 9002893914660080746552) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 100065759117336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 1008923971792142422) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 7231790284410349322248) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346057) (lf 900806791725080606) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 963856089681149980) (lf 1466539) (lf 1466539)) (node (lf 15101272277) (lf 16845488142) (lf 15101272277) (lf 15101272277)) (node (lf 1040497) (lf 96766418878476) (lf 1040497) (lf 1040497)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 8707745990788493377558) (lf 4764852231)) (node (lf 819750800901554310) (lf 918839882200670272) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 16846274670) (lf 1925351) (lf 1925351))) (node (node (lf 7527046280383705464964) (lf 3178857) (lf 9002983975657512042532) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9371657637358869921808) (lf 1450033) (lf 1450033)) (node (lf 13758931085) (lf 7822320306140008218676) (lf 13758931085) (lf 13758931085)) (node (lf 16040960235) (lf 1130531062973005892) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657349) (lf 774708756306296856) (lf 9076770969544670511172) (lf 86321931657349)) (node (lf 105015777091751) (lf 7379508360984463310872) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1130494775062216712) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 90169080578056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 119309428007061) (lf 12080930868) (lf 119309428007061) (lf 119309428007061)) (node (lf 499757) (lf 774706004842872862) (lf 499757) (lf 499757)) (node (lf 2056413) (lf 1130534357884059662) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 96766553096206) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 90169885884436) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 17046986878) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 7896125284738862252062) (lf 12953575599) (lf 12953575599)) (node (lf 761933) (lf 1071941933398343700) (lf 761933) (lf 761933))) (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 108863462883376) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 954875276826345507) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745221) (lf 14362214486) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 1130511269750145062) (lf 6778560549) (lf 6778560549))) (node (node (lf 10671480967) (lf 3342709) (lf 7969822198936891752496) (lf 10671480967)) (node (lf 105564995944592) (lf 7379562399781945344016) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843405) (lf 900825486107148352) (lf 1843405) (lf 1843405)) (node (lf 130307430383788) (lf 1130531064315183192) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 30238650327059) (lf 1144003925751349272) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271937331224) (lf 94568469331996) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9076798002144061571270) (lf 698139315498287116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896665) (lf 8781442887394336833544) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1089541) (lf 3440927) (lf 8560081965106489327636) (lf 1089541)) (node (lf 999903581552459918) (lf 918829986595848227) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 117659287601196) (lf 106115624304824) (lf 106115624304824)) (node (lf 1843423) (lf 1130533258909286422) (lf 1843423) (lf 1843423))) (node (node (lf 1006739467) (lf 3375445) (lf 129755526299716) (lf 1006739467)) (node (lf 1433647) (lf 1144030866671910996) (lf 1433647) (lf 1433647)) (node (lf 14564270277) (lf 9371864818334892130348) (lf 14564270277) (lf 14564270277)) (node (lf 7986864231) (lf 891809493645049904) (lf 7986864231) (lf 7986864231))) (node (node (lf 11879456911) (lf 3441023) (lf 8707836077074692112432) (lf 11879456911)) (node (lf 64324987297813) (lf 6420169582758764707864) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 9371900862525073948744) (lf 16309215443) (lf 16309215443)) (node (lf 7584211049) (lf 1130537662861443182) (lf 7584211049) (lf 7584211049))) (node (node (lf 118209782210711) (lf 963856087936163868) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 7896017197248293535772) (lf 516123) (lf 516123)) (node (lf 53332287234073) (lf 1044920335097200652) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056435) (lf 9002983960264349253640) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 130851950936086) (lf 11074117765)) (node (lf 125906229436549) (lf 1144013269854871604) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 123157382692916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 16845930564) (lf 876645) (lf 876645))) (node (node (lf 112710479093899) (lf 3440987) (lf 135255768875116) (lf 112710479093899)) (node (lf 131403519221927) (lf 6346364587667236257808) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 900815590502498350) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 1130531062167699512) (lf 1908841) (lf 1908841))) (node (node (lf 29139004497941) (lf 963849490866397200) (lf 8707836081472738623544) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 116558433779736) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510599237781) (lf 698134917183275016) (lf 121510599237781) (lf 121510599237781)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 954849988058832926) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 15101272217) (lf 792718756098211854) (lf 15101272217) (lf 15101272217)) (node (lf 925793) (lf 135249326424076) (lf 925793) (lf 925793)))) (node (node (node (lf 9597689991) (lf 3277113) (lf 8781623039076013375510) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 963875879145463872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 112163608428616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990891) (lf 16510050422) (lf 1990891) (lf 1990891))) (node (node (lf 1171471) (lf 3309929) (lf 7969786164642314584102) (lf 1171471)) (node (lf 35737416622097) (lf 100065222246416) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 963869283820683316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 1098986071620747332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235077) (lf 819744752580083736) (lf 9002983994349209714758) (lf 117108257235077)) (node (lf 100617327796375) (lf 864774698855563288) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254295) (lf 1130504670667014152) (lf 65426915254295) (lf 65426915254295)) (node (lf 13798700558169410289718) (lf 107761266884616) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 972878684850667668) (lf 13087801408) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559197) (lf 7896017198347805163550) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 10403086356) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 127552879132686) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 108861583835156) (lf 1335429)) (node (lf 990895282651873420) (lf 783720897659125804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 8265105202209998159902) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 16845553686) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143287027277828) (lf 3260743) (lf 130853695766576) (lf 9740205143287027277828)) (node (lf 103915728511141) (lf 1008918473160097859) (lf 103915728511141) (lf 103915728511141)) (node (lf 12101532535098123534404) (lf 6641611587432091074604) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638241445) (lf 1130522264866586662) (lf 15638241445) (lf 15638241445))) (node (node (lf 9346855575561) (lf 3277175) (lf 7305793455477668479024) (lf 9346855575561)) (node (lf 12282405043) (lf 7527172381168909221904) (lf 12282405043) (lf 12282405043)) (node (lf 1843345) (lf 918839884616663104) (lf 1843345) (lf 1843345)) (node (lf 13503521126143666995246) (lf 1098997064119549979) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 87421443301523) (lf 13087506460) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 116558702215196) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061472918) (lf 738675560435449868) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577667257) (lf 7969822176946659196936) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8560117993903508357140) (lf 4630585349)) (node (lf 1351843) (lf 819754092724666420) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 17114587351) (lf 1130537656955863062) (lf 17114587351) (lf 17114587351))) (node (node (lf 13624270987) (lf 3539285) (lf 127556637229126) (lf 13624270987)) (node (lf 61026184060943) (lf 117660831318102) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 1144008871808729132) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798631) (lf 1044931880975925296) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879456905) (lf 734172510832263184) (lf 8707908134668730171440) (lf 11879456905)) (node (lf 103916265447589) (lf 86871619387416) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610181) (lf 1144024264971518024) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695729) (lf 5460875831733246869512) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026202252887867526) (lf 1144000075715338268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548467) (lf 7527172387765978988572) (lf 1548467) (lf 1548467)) (node (lf 123709622509781) (lf 1130534357749841932) (lf 123709622509781) (lf 123709622509781)) (node (lf 1711431637323710524) (lf 78074720927756) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 13221798021) (lf 3178801) (lf 7231916392896497319958) (lf 13221798021)) (node (lf 1026919682161262724) (lf 954863187500105782) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 109963377180726) (lf 125907840344261) (lf 125907840344261)) (node (lf 843811) (lf 14496235547) (lf 843811) (lf 843811))) (node (node (lf 112710479126669) (lf 3375457) (lf 8707610890496253411364) (lf 112710479126669)) (node (lf 131403384971407) (lf 7822104113566684741648) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124496039062568972) (lf 8265105211006091182126) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1621353597059760200) (lf 1130537659237564472) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46732801187861) (lf 79172353941520) (lf 9003074058645175894072) (lf 46732801187861)) (node (lf 34638441930775) (lf 139648178307096) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 698139315229851656) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 82472499068936) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10330573028832560988168) (lf 89620801781790) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362575925) (lf 112160789856286) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 891797947900542990) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134610055) (lf 3506491) (lf 107763145932836) (lf 10134610055)) (node (lf 11745452171) (lf 105564055928896) (lf 11745452171) (lf 11745452171)) (node (lf 13490512007) (lf 13422690376) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 828752501791981604) (lf 1990819) (lf 1990819))) (node (node (lf 9961448974183116652550) (lf 3309933) (lf 7969822193439333613606) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 116557896908816) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827015) (lf 9371810780636921724982) (lf 1827015) (lf 1827015)) (node (lf 7584194605) (lf 972886381565771846) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136348821) (lf 900809545872900120) (lf 8781713147352444665944) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 8265042148516679974936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 1130512367248523272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 129751499767816) (lf 17114783975) (lf 17114783975))) (node (node (lf 237595) (lf 13423370312) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 7527091324072197799966) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 792718756500865044) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 7969741115451901263886) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 134150351650836) (lf 1335431)) (node (lf 10551960965571011592206) (lf 1008900885470511148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 14832738461) (lf 1130500273559961622) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370117) (lf 3408201) (lf 118759604551736) (lf 110511187370117)) (node (lf 130304007577741) (lf 1144026468625399884) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 810742498443296812) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 1071947981182058534) (lf 16443547845) (lf 16443547845))) (node (node (lf 1224988445433233416) (lf 3219847) (lf 8781532981377116962864) (lf 1224988445433233416)) (node (lf 16308953267) (lf 918813496337596432) (lf 16308953267) (lf 16308953267)) (node (lf 15101141137) (lf 963875880890449984) (lf 15101141137) (lf 15101141137)) (node (lf 17114718439) (lf 1071984265065775208) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615985504407) (lf 864780749122306076) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703129) (lf 7379472334386467536924) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106603593) (lf 1130500272888872972) (lf 48934106603593) (lf 48934106603593)) (node (lf 15638143161) (lf 7969876220142187741192) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 1351717) (lf 900818886352986164) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 11677859886) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 11141341222) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143965709) (lf 3473751) (lf 127557845188696) (lf 42333143965709)) (node (lf 61026049777679) (lf 123158389456992) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 7379517380278345973806) (lf 15638012041) (lf 15638012041)) (node (lf 15638257863) (lf 1130534360165761072) (lf 15638257863) (lf 15638257863))) (node (node (lf 10134659219) (lf 774708755769425936) (lf 8781713125362212110384) (lf 10134659219)) (node (lf 134702591025301) (lf 9371657641756916432920) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 1008918474234003532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1990771) (lf 5534689829625983565832) (lf 1990771) (lf 1990771))) (node (node (lf 13745439023113) (lf 819744752982736926) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 7896125283639350624284) (lf 1564851) (lf 1564851)) (node (lf 123709622509721) (lf 698139315632504846) (lf 123709622509721) (lf 123709622509721)) (node (lf 1148555360443678910) (lf 6789077436038792790028) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 7969822184643240591382) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 100066497790006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 12214730806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 16846225512) (lf 1925349) (lf 1925349))) (node (node (lf 112711552835717) (lf 3195235) (lf 8707745998485074772004) (lf 112711552835717)) (node (lf 8781442908838841073806) (lf 702640714223419408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980293) (lf 1144009971320356910) (lf 13758980293) (lf 13758980293)) (node (lf 15638241481) (lf 1130512371275055172) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 702645109250031640) (lf 8560262135479863541828) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 6715398552731947221016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 10402988040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 7969669054559328321544) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094462601) (lf 11544059948) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 10604118046) (lf 4094074925) (lf 4094074925)) (node (lf 12765570287955020955674) (lf 1044920335231418382) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260675) (lf 81373390077966) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 129753378816036) (lf 13355901063)) (node (lf 26941055082509) (lf 918844280247222339) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 123158993305676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 972867689868099620) (lf 7852597349) (lf 7852597349))) (node (node (lf 87420906365063) (lf 3342703) (lf 8707836071577133973542) (lf 87420906365063)) (node (lf 106114751783085) (lf 139647641436176) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958031) (lf 8265105215404137693238) (lf 1958031) (lf 1958031)) (node (lf 110016382146554406048989228) (lf 1130533262130511942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309074) (lf 918817891968114712) (lf 9003074085033454960744) (lf 7822230220957885309074)) (node (lf 9076653869361651826838) (lf 8265105198911463276568) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415315) (lf 1130533257969762312) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 8707601867903835865096) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 14228676692) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 7379562407478526738462) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 882790749048438804) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 8781623034677966864398) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p30996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a060e781c320851c3e09f817a8e17008c06791a28cbf1c3c32f870a909f240c427527f8d561b5a93ec6a304b149ee2a585fca4f302c40715277821200b293ac13f036549ce43d88f0a4e31ab403686d70faf1f5c4734245846600ec1428244a4df04fc0c0526d8c6a17f2935c0b101cd46ce0fe91b30bf949a621f86150c2e119243cc3b3110621e2432c91b10c9499e21f869f08ca18742ac91808223106c088421783f6085a932c0b101c9498e10081fb01c94986295874e9213247c484523d80c248f292fc2b301ed49761ad82608857103c21548918fde1f5e3eb889108dd496e00f8678a4b31ae4237c43908dd495e21c806d08e1495641d890d91fa2432929c3bb079a0a8a928c05502f9493e11c86c50cf14936130924ba3321fba2c0c1470b0214ca924c6c500e609aa923c091106f20dc922c91f0fe1216e48a885aa4871b54920c25f247f46644734857923a215a91ec43908de48ee0489239912224743f74927924e22ce48d88b2a46f10fc25b92358096118a919c6790f5e1d2c2fe5231801e20d448e87d4a45f08cc8e48248889f10dc227446b887211aa916c83524572474448522986b6315a913c2330489488e03880a28e931ebc3a4521b8ffe20e23a4c7490bf9484e1948683007e091a8fbc681091e1b5a8f7c23500d20d6412f91c1871a210448e886aa37704fc0be40ed8c7e107c3e140e981d2004c076519f882e467a3c4c7ad0c6e1e243e0508583f2100c0c482208baf104c3d687710f8108b60fe822c89bb18c47f944d789ae175c26e4ff38f5a104c3e1421f8c5207e40c5821f1fe315dc692c7e9105d1bbe21a8d250f8e348a21ac7d10f9635320c2c4c90f6218ec38d87c307821bba0bfc17f002a0612219c23700921a8419e8256815710d41da8432815302ac00880a89fdf01c405447db80aa117a3ecc00f0fb61f62270c0b309c2039a7f5c7ad0ee21f042f5874e9fd30bfc8dd481d923620721b9c41d0f890dbe34a845c84cf1a5c37040898e621a9c36c408780ba017c030805b022a021c08e921301123fac823908f210a016416691f1216e08e4133836906e60dbc84e8e551ca6001c000830d0612108413d83ed071e0f4c436828f0fb641e441b8fe58d0609127f1c23904d5022602e805b011213ec7f04fdf84723fa241fc44123ed0226044805b09f613e47f9422f84721b2c1354089810e022402f805b00b208bc41f8fe51fbe47c427d8fee9fbf08e436582cd1fde12947ef9222907f08bc044805f00b63f8c7f286cf0882016436591dd06d20dd427d883f08fe161c3d44fe3845e021c044805f00b63f8c7f24fe986d209b27f1c2cd0d9608e42208059107e11fc7efd21b04d920fe11c84a309363fb47f4883f238247bc7f184d11fbe3fc4029829b0d3a09522aac5490aaa17f28f8c2390d8209aa004c009000247c2912c7610f4d488e22084a50d7e11fa910c31706f1487e02a8180918f47ec43647e18fc2231c2d9521d827e06da90dc1a516951f163d687c4a43323f44375213a4260d4408e805f00c2016c02c8feb211e421416692178472099a909c05f00b6484c7f2c4fb1fc9485627185fca42701641a8823923a108be08e806100b608ba906c43f2419484621f823700ae00b2907c5290bf94836232850d08c5482e29a85b2a413186c2fe5207a3fe1b5a408c91f1021481647388f9923a23e2901c4f109ee16242fe52019bce37942fe51ffa3f623a28fec6a300ae1182446c8d5111947ee48f8836a3f30e145a251f78b0e128c23f51f582820f4a8f9c0530686060241fc6a70d02001c00091c10dae030447882450fcf1f9c41f48178fce205a05cc201017147be29c91ee858b0b2c16283d2a3df002400086810d4e47ba8f8c68123df1b5c8df8450a3db23f446351e589f613e4170482ba3ca20aa8f5c6c904d909be11c826ea3d304fc0d851858c3246128f3c3f50429479649688d6a3c705d40b2802c82df05840b7802ca3c313ec75742158c3a0852117cfe709f6423a088c63d03fa044411751cd83f647328efc7ad0c761c943e151dd84721b2c13751db87de10c28ecc3ed085d475e44487ff922a1ffa8e0c6a7238147561d28b56a39707ec8e548f582b6222c40ac8fd1029217e48a88f48fdb1fb442f51d3923e221a8e8c6cb04d922e649688b8a39f208446c484d924a2132460c8db11811fa63f488bca39b187c8e5c3ef042d472644688d51079471e1f691b4a38b16cc443891f1189461e30f9186a387217448d88228f7f1eb43df51c180120004340844f0dae46fe443891f11d146f63738706a3770fb4215518d873e46328dcc0dd042d46de11d823d07a546d613982a8a34f469c58d82f5194d46861fc91a09043249441051b3828e08b2221c443088a17f28d8c5250aed092e06f824b055546be37b828aa35b0c5c8d5c27307e20f4a8d4c1f70c26081a8d3c2f705f62c028d2c3f302d246028d1c21704260fcc0c04cbf87f60fe465f51a186260d828cfc1fd033e08b28cec69f08c5466e41a9199923a210246ec7d711ba196a42ac90310a9214e4968852a32f04fc016519583fa08ba8c9c5290abd248e4928922a32321f48c7c92d105546361f5842aa3170fc415251898cb6239c48e88dca30f07ec070918587ea085a3f5c7eb104d460e0908821124a202a10ac1fb02d608528c0c1fb0429) (ReplayFast.packedGroup 6 0x23342ef43b390ea0eca3efc8730765003e3ef800e8fbb1f7400747d58faa003a3f1c7e3001d1f963f2800ea5f307ec97c52e380ce4b8a33ac07f0ce94a1e0f49286a5a301b4968437f88820dfa960c48b258149f611b927ca49308e492452618f5e4982122c689048916062228580a4b301b492c47db887e1f6a7f4c40f1fd10dbe21f836e9fbf01f47ef483f80fe20fa9b9c6c104cd46160fd9184829307fc0a4474f8f5e1d3a13cc23b04f11ef63d687bc8f831eb43e047c38f5a1f0a134c23904d108460fd8210842707ec109421983f6086212cc23704b1095e11b825684a708dc1294255846e095222fc43f08bd119621f846488ff110423f4321847a0c82299c4450a65094611b8250845707f4115423183fa08c2114c1fd0451118621f846088bb10fc22e51eb80fa47aa1b9c63b06e54c7e363931ea59f01f496742c784760b1a975c07925d51e2620c878881db1eb407651dd810247728fec43f23f94dc62738460a6df0f1c1e08378a6db14a42c7536b832e00b29a8c48f26a14da603881df014d3fbe0ef8feea6cf1d1c3c542618d5a08d49a6826084d701cc11c82cd04d50ab626585fc854f0a9c1dc82aca6cb1ca436852a3891e4a8a327c64f0da54d8e09592bca6c302bc07b535f80824a8a9aec02301c54b9625584410b0a0dfa8d6c69b25c921de20a91ac904f209c1d988db10ed4d6e1918180909321ec424535983ca011c9a7436386c60f4a920c23501120ad49205243846a0ad43989242a6af48fc36a5355809612dc94a53538d561f5a9a8c04123ee46fc951534f80e6029a9a6d23f0dad47ae11c837523d54d2e3ec8892a6930abc07b426d847209b4135836305891c2e30f870aa5b708e496d48b1924a22c29a3c32302b54a8e21b868125454d1602f86d7264e4cda99ac43926694d0e3a485fd028e14ca93dc55724f54d0611a82bf04bd114621b8450a67f08d413052f5846a1ab497a42c78dd60b1a964c23525c60afc964533d8d56224299dc11701214ce6355846e922308e448853378066073404953358ada11c2954c235255122f62ef88bd1236233a488c36912214cce35692caa66302cc2fe532f8d021a9c39886d4a65b0474048532b8cfe49fa96dc6c925b54ca63738704a4e71fe493986d4a64f49cc3fc43738e4a0dca992c7370da94c8e9228092a603078c9805321a4960232254c07f0951151e2a385fc8a0f141c2fe531f888201fc2c6847ea63b186c2af531b86a2232298cc423071d23ce48f88f2a62f131c2fe531580961a5491b85cb014d4c4e345853d0ead24561ad91c1012d200e48e880291f7245447d531185061a1c26892ee9083210417e530f83ca4c0247fc717109221ec47f52cd8d2a154c9664871925a21c41d9486f90de23f43fa530d882610c2965c23525954c2e97d92e2a56315b495853098ff221ec44d846d887211b2958c43925614c1e29e8c4aa5631ae4958930586b24b42443c437039e221a981c1e5258b011c051491980da4b1496848c9847224422b2c1d9014d15862b085e30ac9221e29c80410b662314464891f11aa221c48c84510ca21dba962d2c510914c0602380a6a5ff1e042ca4463887e118a958d2b108e14bf623792fb81ee201c44a52f98c3a084a42bc5f30bda163a420c85710814bde0208539027a11440ca88851033247440c46538ca6193497ac35904c14b9621f805125c94bce1578716866b0ce419a83d2a5e30184963d2c70125025e11a80968b6b221c29c891f118a16d2977c6e30dfd4bb619f817e8e2b1ee438a528f827a0652254c6bf088212a494752eb859a47c2974c66b0cda00b2973c43906ba4a7496892b1a5622262972c4ed08c14b8e358846e858f0b1c14980b504f14b86030846ea583018496052df893e1b8246fc91f11be196a96ec23904d9497611a805f012f1adc92e40958dce1c22000c0950002025a96dc36b04d948760ed921ca59b10fc96652d98d7248f296bc821105949169228886a5ab08340c152d3806e48d2966c05525994b4611a86b904c14b3e3608fdea59b12d4231524d846a07141ac924d01294b2e159825ea5932264958825ea58f1fe4962c87b11364962961c04d23754b0621c86b50ad611c295fc2cf23e14af60f480a8a577107c31f822ca57323bc36b48f191e22122944c359065a470494452b78022008434f855108c54ad62a9817c853b0a7414883d2a567474c44952b191aa211a956c899255a1b42957c67d0dad4aae95586d6a55b235447752aba456239a954c2b504bd48d621b868b0a6e11422cbc441094248d22cac5950bd6165a953c5bb254b14a42c952a38a721142950c69f0aa248da8cec43f23394a7e1ae928891e321ec47886d2a53b1ad42b88470a53749fc030929991de4a5e04987f791aa1fda94ac1e100e2029a1bfc6c700ea11fa1bec37d077e0dfa949c045024a49aa909c23324254a2611a9288a5232114403c915100d19d633a8669251f161c23f528d802a00440d8528b802206ca944c6ad00d20982943c4c101510d3e3bc877b03690d2e1a783b70695474631a84750b1d244604091d08ed7196c3b588df123e24428efc41d23bd10d63e98434837306e480981cd213d06e60e581d1203106d60dc801d03694a167a08f7b065e3d9a941c237009e0942940d2812032427c0e09048a5034a0480981c92009)) (q (ReplayFast.packedGroup 6 0x52063519480a94f1a34197808d294b20dc123546b80a651aa9adc68f26b5528e2118390a5ab013496a54a18d46015ca06549f80a61a841a18256a93b22ec2b9549b80a2117a9d1c49d2745526608d923ca92f00cc0e59242a92b1a0ca1f54938d46015c23254918d56123401a948f8d0649ca376c031247909e63768278a91b00dc049548b8bfa050c29954898d061a9c3989425287d516e35386d6859b0b34a2d533b8062016c99d5487827e0cec0c054858b0e12749645483867a095aa40c05708c549ce9398090a8ff13dc2fe547d89be138c2c1c5830afa17f29f8d3f1048d4ae63fb92b8a8f70afc9c2547989362472a3bc5530fb551d62a6854509ea13f42fe54738d2a12c448e547180ae503a9c8c05527212476028891ca8df00dc91e546d9156232a283c6952899140e2818506a5531acc954546b8d2e51a619d8256a8cb0caca3254678d1e113aa2ac6b30062045ca2a54658d1a091aa31c329188d518625886e0a8bf1afc370545d862e0deaa2dc12f0611231e463838ca7e34fc40ad54598a7250425abcb550f8e2d5aa2bc6b304bd1b6e1be86daa8ab0afca29c0912496097aa28c135061d513e05782bf01ed0b1603e940e84db0a5c136865d04ae0954199828f058a0f4c1b39216852f0a5c19b8250a89b127c230544b851e0f4aa24c2d1084e0c32a23c031022e511602d92e32472023aa21c1e124454ace266846f2566113aa20d3cb089d50de0329436a87f00ec13f9226a87b01041948246a87713040249294a87301a41ac933ea86f02bc08c935ea86b121403593b4a86722cc46654318d42095a9fbd3f711d150be18b841506f550b62f085928337066c0a4542b856630e2a14c04900e6503aa13c69704a950968fd93d0a4db14a4936542380861a3ca0f83292843223c3f38246a827504c123541f8a721142a0ed3b710694ee69dc86d4a8371d842b05419891e5042a0bc1d90141505603880a4a827231c1c854118d1e489c8e48450a81f1b0434b940da5ba3f8c12b887704a9502e3518256a81312fc3705407809612cc05254058d460952a01c29904a950060e187e1a66a15b43f08896a69704f4057803926954ffe03881df01414d2e21c934b26694ff60248250a40f484c3419206a7f71f9444d8472a7f318d42c753f7a3f6091a9fac075095a02929f9c63d04594fc640a883aa7df012c25c80a498b70e0c1be835918b54fb625380a4a7d705a41f9861f23014fa634186d6a7cf1ab49d8535b80861144123853526b54f964318360a7c7017c99b53e18d7201b415a9324a7bf0b64362826e8a9f0b6498845478a9e151a99ac06b26691dbe3a092350ede234c44553dd899a1c129edc87311b14f6603392e3056e4bea9ebc13f243d4f563648fe2a7a71dbc46988eca7a323a436852ada55a11ba9e7c55908c94f363338704a79746fc36853c9882210c29e3c7610ab5475e34380af007a0a0c06391d7089d4f1620892e6a7870a7c18453c18772085a1b2c365036d4bd603492f4a77f0a7c32f53bd881e10ba2dac5b511054eee30a855ca773239c9dbd22b24b14ed6355846f0d024aaa9d9c63f23294ec634086d6a75f19fc36b53ad8d1611429d5c63b27531dec9d3c4190f812fd65fa8c09031233e25fac18d03162fd29d2c18d08e14e8e2a98462a7432d2c639818b17a91f763ee80f6a73f012c9cec69508c14d7e159935ea73701d4053539987de460258cc411045124661ac891896172c2c0c98b18a72f0114052539580e602929c9c5cb08c51f7640387dc90670b3c92446db86b2315a2efc8330bbd1b6636d864d0db14e462ac919ca71f01d4958538d8c7e08c273ece7b1cfa17f29c5c63d04554e263f18846a70f4e0c340804111d2474c228533380ca4cca9c2c6ad04bd4e0e34086d4a7031b0c23f47478f561d1c3d4532b80ce4caa992d32524b14dfe33f86daa6fb1a6c230537b827e4bda9bcc0c900594dde3199194a6eb0d443c553718c32084a9afc0f72522097a9a1c5eb0abd4cae92c86b905664c9644d884904bd4c5616793118d8a3f8a982c63d083e4652007c815001d4bde0d981b7082e4b9e31e9194a5931b2c23f52b18d7e11fa94ec1c325ed4a6e2219342a487123494d51a383f6468a8dcc6ad248546be33e9324a3431ab49204fe58d624b22496c4b52629245602f8914924b01b4958491f87ce46ba48ec43f26e1246e244932a922f016c99949058d761b82481c72d262123f602f92ca8ca701a432948e580da4b9a471c43925392386036930491b708cc7f2420783ee081a10ec1f90439088e0fc822291ab187c8dc42438466090a124c233049109061198240848f08cc123420983ee0822105c1f7041508160fb820488a710dc22948ad870a4682110c1f90441098e11a826284bb08d412e4471887211c212fc23504bd11ce21c84729107123c9af4869910621a2419c883106520a64418828901f220c407487b91b622b23f2c87b0fc91fe643d87f88fc723543f1489991aa2262400c8d5100122ae48188aa9147240c451480d92062032450c91b1141217648d885c90e7249443947df924a1f7a453c925114d21d6496887490c324b443048d391fa245a3fec91f0ff91f5648e87d48e8b24143a2465b91ca196a468c8e30cb5233e470865a8bbf234c2ef48cd919e177a465c8d10bbd21d646585de90e7) (ReplayFast.packedGroup 6 0x369a6f9c69b1be6047410081ff24221a6c71a87f711de02247418e7789ca025271ac03103fe07f40438091037a07440e3805f1cee3864ac58e729be70474018827f292a5304a448839107a001403087ff0fee031c26687091c6a1b9c780433f867e390a1b5c06108e10cfe19f87f711de1cec36c433fa5b652fc340833f23a623a499791f72b6a49fc3568df31c6a369c7808f091d224cec1b593df1bad38d627c84fb1b6a4cec6f24df39da613e4764433f806e1a044418451246a14d4723833f023a021c04881bd1c6a017c0fd8ea325da37ca71ace35067f07ec6c78db9067e05fc0de81db012601746c84e3583f607f408e8087012206f40e380612b8a551c0bf833f1c69571670189111bd556fe0ff81fb00a605f296dd4bf1a9e35b4adf86a90d5a362496d8d64ab7f00f434081ff03f61b5c9a888e91aae474c8fd8451246a536429a8d851ac60cfc0298182a97f1a040ff81fb297e1b5c9a888e911de474c8fd87f72b7e353c6ab803d29b2114491a8d630a6a361402995c18686060aa5fc6a70d5657043f894bf2b7e570e27c8d74ab831ab435581ff0402474c8fd88830e761b6447787f72b7e353c6ba8d651aae536411c8d6300a6110401655bf806e07440439578a97f36046da8037297d56f6373924eab771a6cad855b983fe07f42c381b2ab6f1a043418eab00ae39d2adac6a90dad56ce34d84af2b63139423055af80c256b60e88092ab571a4425d86e0a5d307fc10092e8ab53143437055a78d821b82ad2c7290da5566eacd8244ab2f565c7214b9f96022e7c05f8ca4ab2f565c73055a380ba06fc04655a1815e0464063559f9ca6121472e5597ab2e364a939c0610e6e19f424686ab24e556761b48ec8ab3720f43fb8086ab331f2c65b4c9f8dea327aacbc28307760f3415487391865475e26891d6ab2b23dc446844eab27012471d5591a3f62162ac7c369251956360ff81fd037a072c0df8e771c32562e1b481b0a51f159c1a8805d037e4a3aac0c20103fa5602ac4c2b702320bf2ac3c58506f523fe47f825eab0b561415b82b31d3d56162fd85f10bd217dc6e582b52401560e10081fd0a22044aac0c12d022555fe355923ca84b509446d557da3f655ee47486d2aaf3024ca6680611b1a13ec6d354a18d960204a50557781860822440c865110155d611d823905b5506e30e80b7016217f41de8216835b181ca87417982f2506a0d4c1a9035a00b212cc34304b11bee37d86f32311067e20b819f0451068631c81a1045955ce20b81ab045155c6303956e851b17cc2f6859285130a341d58288aadf0f9405e8208aadb182c3aa87b7124e55a28c4d1890da955ae2bf85fcaad314942d0854287b305a41a5428b87b20ba414555678d321c1c337876284b31a8412c42e38ef218dc3e042df85c60f0416f52f982d64be2aa7c3f32a9d55963bc8372851709c414555638c6210743e155618c324692aafc0d7042555762099550aab71d5419855598a620522aabc40f0611555602380a4aaa70e94a9d55318c320fbc8c084130c6254c4217555187d60e7c21744cb899602e2aa7c1690421553634e8254a9f30f94a7c8755105224aca9b554b828655263a58532aa8f0da403e91e8aa8b1d340a0484b87d610ba143c87110960a1aaa1c3a1085d550631d8ff2aa7f0fbca88553d87d6537aa77c61529dd54ee1f7842ea39b035c8e6553984e20bb414555378dfa183c3db48d18c62192a07ec4cb01f91f8e3f188d08197034c065553584e60c040828725083a0b82065c0cb005903f607e80b8aa671a6c231553183ce192aa97c865105d54b634f8460aa5718648c0552787ea549a296c52d029154a641488b6aa4f1864a745525874a10baa91c169069154061f682ff2a0154862948590aa3f0e94055551d8c5a16fc32554e58cc25392a8dc6190b9e5466317864aaa2f0e84055551580fe47a2a89c633233d5446206839b085d543e0a78206aa1b0f1c152550b8a52156aa84c5db09b1541e0bb9180aa0b22cc29f44d78186135aa81c62d0b7a192aa80c40f086153fe30c9398a9df18b4a7744d7889253e4a7684d6a9fb51b426954fba9da1352a7cc3df0c12030ca7bc157041553d62e394f38c2a192aa78d4ed041553be2db864aa9db22ac41254eb8092029a498c8c1126153a606a821684eb1a6c15182750e09539e02a937ca9cb19bc38242538d2e094a8e5c6192395538e0088fe2a9c3186410b54df881a0e6421754dd901a20c2a6dc05f09161ae4049923908e15366347943ea9af076493a54d5839e14e402091c508a1534e34b94d1809209529c7c4ad271d533ea32832b118d533602d811b0119532e0e5943d106e0002a64c04d030607ec10785fca32f01dc8cb54c7828600b2a62c6b904bd530ea1f811d248d05060a08320a7bf01e49ef54c1806a04749239494a97f0744043c093010e00021d9c2c310aa0ecaa5ec4230156318aa5dc6310f8152e635d8266a6474c8c91a54b780664cdc92292a2a7271a5c02b9392a75b14f49d65393896a4e4aa5ac6a3095e24722a7c0790a9d52ce35686d6a9630c8c12352d5809a4b540c191b726f1063e057825d01e6063c3ec54af8d0600d4356805b0fe21fbc8fd919911b6091c48b9385267e0c4c1ef82b9057621c4425828aa95b00cc248941ea957127423154a98652090296fc69525bd))) (q (q (ReplayFast.packedGroup 6 0x20e441e885b111a4a8c72c84bd1852567c27c84fb1cca371439895888a3707fc100802d0cc611046b895970a36095c4cb893d13c227dc65cd59f1c99278633886631b01265e1378e43078604540508a0d05f632e228dc1fb132e11046ba8e43079a0eec15189e11a9e355c24289f71b26030c05e89fb0a3624f26c0c51b0e0935e62418f0c9aeb39746b8c26f2b2e17ec1e685f107861a4425f86e10d761b0435f82dd2b02142a6b6cdaf04fe3a026a7cd4f1b4535960a9956c9ac705446f74d5b808e07ba6abc5fb0be217a42fb8da704fe39f26a9ce730566372258bce7326663a0256ecb1715ba030c5804d4f84fe39e2669c3cd078608040fe81130a120b7265cd18d13dd27860ff820113be27840164c979d063b4ca358e0e942b381c0e88dfa922f024492592a8910f017c99092a88edf04e4575426f84de397448b8e432b2e0f341dd8691192e0a8c6b18d4f142a3cb46ba8d810d6208040ff92111ae200f41e683bb07861b8424084bb1d4635e46a98cb905ba4b741a8876f1b1247ac3ca87811ab610b46b6856d0e66108c68f476f8dc212042b5876f1b0a1e6ca4f8d6d110e355a50acd81040207fc90883cd07861b0435f86bd25d2359416e8053056a334c3cf8a1499a7355c6c48d751ae217c42f485f71af2163c2ae85390ad6334a6b1cddb122e17ec2f88d630d7e142a6b1cddb122e565c3488f2d1ac5486e6cc8e9f1d223a8c6e54f2d894a1b826edc3bb079a325c1519597122e0f0c6ed848126e60b74ac18f138d224f343704e35806200dc6d14ddb89f608040ff83bb079a325c1519211122e390c7268e531b2600dc030811d2476399427d8e530d624b826c7ce4d090e394a6b1c5fb0be2142a174c2e905e22c1265cc20103fa14540894c97ab2e1a4432f87070cce56a2518d21b018d28be1708fe2942b35b41dd83c3085a1ccc2118cca922f565c3738917142a1a443834a17806a00c46cb4a1584de397212cc05304b1245e13789171cb927fe2b3836a922f1aecacb86e707760f34151869d2b521c1219fc53713fd09beacb83cd03fe0eec100826f067e216490882a31ced216627c88590926123471a48599aea12146b8433f84de12047219597079a0eec48b82a31ac61254249848d067e36ac6cb8da31b4e00d434d84e529ce117427d8d8f0aa24b6c6c68db900b6529c0de81bf29210cfe1dd83c925da0cfc7418f131dd609fc34d84e529ce117470785511e5a0d341978c24867f13ec3988a15067e39fc42c8dda942b1cc473c88591ba50cfe39884fb07760f2434d95b309ca015422e8551069a0cfc6f88dbf10b309fca4a95912b110cfe39883cd078613ec170811d006207ec42c827f1b9202bc02d82b71756030c65c8a15029e0cfa50ac0c3029a28bc51887d890b31cc408e803110b21ff48fd94951b9202bc02d82b7018a285450b8c97029a1f6242cc11d00621fc442c95a32b120bf46e094852b094bb62fd85f10bd217dc73e92ed1e01358e48b8e431a9e36046b192ed8e621a9c341957d2929245e1378e43079a07fc1e1820124224bb46c08d710e6212146ba84fb1aa60b8448b52ed840207fc9088e43092612347758edd0e6213ec77583cd07860b846e98917856e30fa19fc7f1011909be721833f1abe4bb49938031023a4c44137957f270509be9888d5f1c860cfc9769327040207fc9088237088200b4029811d079a0f0c27d91e527be1fbc3fb9199103223bcace84a32b6a379402d89171d3e1b2c964883f0ace09baadac731265e333c15b8dd284df37947078e31122e04f40df8e9f032a0d44137559d9e264cbc77054bf80b601746ed883f1b814f7e0188087267602440de8ddb00ba56e46e05383823a00c410081ff242207f47808edd265e1a0447488ef23a61fdc2288087012214d40de805f00ba56fc7488e251c0606c40e5959ca623357c721833f25da4c9c08e938309fe13e46eb80af00b64cec3f791991006245c07b8e91055e4c429c1cd5f1c860cfc9769327023a4f7a993c20103fe48447218dab1b464c9c9c18db4a64f08040ff92111b4600dc3408e430e621a9c997932711ce369c91592e0a70700dca5f52ed9c86357c97687312706365c6da8035297f13e46d394bf2afd55e66d18e778d3639daa5fc4ff25b54e0e72192ed0e62357c018811d2b8613e473252ed9c86357c19f9597297e00c408e93832b6a4bb4abc8e7ea5db0eec1e682a303f6128c9768bbb194e030c2888d28a7071aac03092fd012239fc3fb88ef0daa4e0c33d867f1cf23a14ae3c4af09ca154422e54bf9b56365c3418035264e369c355806125594c9e72184f91b6a4bb435381150daa4c9ca5f55c5ab723882ae1d57f2b6b17ec2f885e90bee39f4a60948900be016c7808e910a9e375aac5cedd25fa39e2abcd4c12912016c78985091bb552feabc8091037a0174a48d5b91b214f7e018957ea5fb0184a4852ed89f6128c7218af325b7046c08e8d8c9e1301b48dc4ea3815e04649ec4df380ce4bf219fce4303fe080419f8df31a9e35c49088d63292a52248fd8d8111d208040ff92111ac61a0c93f95c29be737cc7264e3589f23b726f9ce432b2e0f340ff83bb03f6080490882a31be6365c34180351c6a23a447791fb0fee091cabc8323037a071c0e68d911b1e01543874e35840207fc9088d970d06022493f8db509f2) (ReplayFast.packedGroup 6 0x564408a86ab03f6013c73a846f00a23aacadb86ab256503ce0418e6101e604543768eaf00c2564401786ab1cc207ec0278e7509d611be074827b08dd1bb608a8e6103f61bb403086ab0fae13acac880e9005e013c13d8e8308df236c916846e8faf1aac73081fb0e621f5c275926301d200bc028804f04f639e434194248faf1aac03087d7265d1bb673081fb1e0213acac892db01d200bc0278edd04f639ec99791ff11b503ce04181ff03f607f407982390dda2244abf8f010d4e1cc448b932f0d0223a447791d30fee114404880010a6a016402e81bd1c4a06c41b48ec903964b0c70149179cc207fc1008edd087e0144016876f00b2523a3c1c4eb03f608043c1812901c9224611c8e6103fe07ec100802f000600dc01a88910e621dbc9ec878300f200b421f958b11cb0a8427580ea8edf17ec0fd85f10bd217dc1008e7d0ede3b72448c1fb04023bac3b78e828f0707ec1008dd30ede3722376c0831cc207ec1008ae901ef00bc3c140f3810639840fd820101e61ab407b8eaf0dda48f43c1c037006a3aac73a876f89da0a8407540f781ee03ca376c02f247903de73286ad00be4902079c0831cc23a1c7488e9f0e624bf4ac98e7281073984137851b002201646a7808300f201dc07b86ed0ede03cc7438d991d22386c01886ab01221fbc3fb922b11de4cd4ae595b31d2903ce137808300f203dc7308d4f0dda1dbc03b80590a361ab43c180311b3a369c6c880f31b6a3c24926867f1b421e446dc47838d5a09bc02c851b01221fbc8cc93850f060ad491e8eae8f071ab428d923d1e011dbe13780590a363adc6d78e991e3e00c448b46ed84de004470386ed1dca3bea376c48d0dd903de27f808281e736bc6c88d991b7a123447240839a9e09bc02c851b1cc203cc0418efb1d5e375c6d380af00621bb499d87f10fde1ff440180f7056e3c04730869d04de1b9c008851b04aa09ec9ee80c68ddb120424995bf1db9020e13780590a36020c24686ab0dda1aac2468d8d112257020c8c4cd01eb1a04227408384de0164008851b1cc23adc6d78ddf00623b9404887ef2332020c715807d1d321ae447e40839cc23adc6ef8daf04de00447728ea31e3e1b9c28d8059006202443f78803245602bc079869d1a9e0084042818711c6020c79286c5249e064415786e70e4e1c1428687850f06144458580f4832339840088ee500b200c404887ef10064d82079cd4f04de016428d8e61079a0f0c0fe9253142e381c04887f10fde47ec9158d5708721dbc15782db04ca0b8403e80f31d6e3a046d78ddf1c5608cca61827f015e1f643268bcf032211c2079c4390a3609bc02c8a1701221fbc401922b24a61aac2388dcf1b92365c70c80af01e606440c989e90fa9373e28d826f00b202443f7922b0d5611c421c88030fe208cc7868dcf1b3a387405787d9032203ca786c6ab1cc25304a3795789aaf3bec7578d5711b639ea703d25304de00447038ee51df6369c2498edd1cee4bb2772c48d0916121c78695b31dc935b66e492e31d052ba67038eaf1d6e3af4353923c8edf353c50b851b0ede381c757957f1d6d1dbe042851b0ede494c28d808502722ba41768afc9a9f09bc04095b5078601ec1e682db00b2004473084f92b86353c74c8e731d0e36646b68e8cab87126cadd4d4f84de01646a78ebd1e3e3a0c6da8eeb1adb124ca604d4f942e494c13780590a36573c42387f70122570c15f8c232ba2353c2498d6caba33adc2498eaaab9f1acc954825f2b9b0afc6e755cb9d323a7c9978e8cab93126cadf55c39bbe124c6e955c1a676364aadad5b51d6e3674137807b1b9e020474380591cc25704a2a84f91d79570624084931d5656fe27291fcab6b09bc03d80812b6a13e4ac255b5878609bc03d83cd01020b6c28d80850edd56c62868704a437486c74355a9872e0e8c0da5593809e564aacfc0532921482e02b949084a70a6c12948978d3610fc73f8495047217ec0ff85f10bd217dc1008055247600b473e807d0d5638640e3856d266a225c8f6920b09ca11929a4d349045d368e02a8da2ab3b06940f755978d8235e2ac9c69d05420952ac8c4eb24c5560e092812b04dd56060249490aadb05f41a654e783fe080433886730059524614d954ca907491499b53f18d42520a9efc5592b814e0e0e69242a6bf1a3419793f0a64f1e7c1a4532186b2533a988c9050a154ba641b9212a5c3466c91352db80a2139c93152b5879a0eec0fd820101ca03a402782a4a547121c237524782664e5a91dc1ff040208e4040802ca4231a3c021918da48e489a796c33b0abd3b8631582229da719f436a4e39818202fc5c74e0f83261da471c4e079d6e12347574ddb89261254770422f810208ba6d1c1ff03f64ad26c4d49505fb564417e4841856a21049544d858d2224126c0c37706b230d2007c00f02b535e634886e09aeb071c2b694da8a3709bc7218d93023204746e2806f1abd09beacb826f132e146a6b8cd751ae212142478ef69aeb3b7477284891dc135c66bc8efa93c301949af49978d36012c25995b08a3709bc72183cd07760f0c28d823704720a8c4ef899704fe2784ac084ff05b9278611c8d99078655d46c682b313c5265e0fd8995046e365c06180bd13f2144449d451b87760f34137851b00920a8c023802f1aea35c472195931b2639346f7827f292a)) (q (ReplayFast.packedGroup 6 0x3aa079c89101e5166634780430b31037e3b780df00ea224413780f38fae398206fc0831abe224407980df1cc20f341e189970fae09bc039806f05b6239444b8e4291cb01bc6e2489780e632e4a158e3e91230044022826e90b301b442c45fb80da3f922ccd3ad065e5082079c083097a357a06fc08301be13046af40df9cc21a44ad38e610d2224147308083079a17c41e183c90bee0b7407985fb0ede01bc03895851af21af43cf87c506f2166406f47d7826656423b7c0831abd1bb6021868f244d17ee73087d71cc209bc34894e7112103ce2fd85f11ad21bb4075c5fb0be201bc28540df83fa2f446208c3b1c1e30d2041ce6101be03ac079808308de363a326c1152b22146a0c7c6bf1af103ae72180df1cc2020c1e681ff03f60f0c100846f112e1934220923b094a13ec16d84f92b0a28ac667802d00b201fc0c784eb2b2203ac08a827b05421dba0c7c3c3079a0b6cac28a29145a146c04887f10fde466440187330bf617c42f485f71b6a3a7c900818f1c61193672980830c9a398406f8897806a00dc0fd820108de38d44728e788c9b018406f80831cc207ec100864d112e11bc2759591025203ac08a827b054202443f7922b1ada48446e992e31dd5225e3268e6101061a44373889189d61c123b7ce4d242238ea32bc02124b519367308083112e193434886e72b611936030851b01221fd490c87ef245646643f8826f0872390c06f8e6101061a442fd83cd0be20f0c2f485f70ede0b8444886c100fa48f432686570d6236d49008e31298602bc6b687d904ae04f41348323192e0d440e2838c912f39840418d8500c2146c04887ef2332390c348876f2b4e2246233921b2b0a53123b7c0610a3602443f7919904de01e473292a91c7d11be25895ba81bf390c0088083079a0f0c06f86c108de1dbc517483f83ea072c94b883c8edf07ec008826f00a20134730808301be1dbc41f812909d603a413d804f005e39646f78e3b28b2393241fce610106037c36095aa8edf1b042408d7888df398441f808281bf1dbc079801104de398404180df002209bc0288e8d1d22121c0178e9f08de1ac4a4c8dca907f004406f826e8edf03cc008826f1cc2020c3b780df107d216635c9324907f096c017801108de20fc6eb93e11bc920fe02f811b01221fbc8cc922b2552496478047d7802209bc27584bb1e251dbe008826f090213ac78946ed8a1611be1e683c305ba09bc10081fd0252044a06fc6910dce1c1406f870681e7020c35f80f31cc10b6634794ca83eb1a3ca1e40f78d7e03ce2528d7881a720d440c81948107021473083cd03f60f0c04180d3090246b4ae88e5d091a124c6ed84eb1dba03cc008802f009a013c42c8dff1cf23bac27d82e10d061cc46e9805b02360adc5d580f7011a221c3f887ef1d1a47ec40c86cb25924774123883f0ace0d440a681951c4103de0de81bf2b8903ce2208e6103f6080491d959101d63a34094827b05421ab46e98e7911fa00d48cd88da81a739740418e6101a603dc01b80350ede03ca07bc0d309f2020c06980f7088207d491d8051009a013c7558eeb0e620b6408d84fb1ba507d604180d301ee07d4730876f1d1a11bc02f8eab1ba6046c37680908edf1a6ca3c46ed9d5656143b741f59cc213ac05d81f503f608040088059010201ec075926305420454ae18e7901223a34a578dd281ef034c0418e6103f6080422380f70dda004402c807b09d613e4ac880eb022a09ec1508091242239d46a9876e8ddb034c27c80f70d02111c069844101060f341e182dd0dda3a1c75e805f0fae01346fb94b71d66128c27d95cd18711f5e73084eb03fe07ec1009591005a03ac08a823704f6484473a46ed88de5614376805b0ede1e0e08d80908edf1fbc3fb919911de4e14ae546ed9b961bb402f91b888df04a466940f781a61104041923b009a11bc721811b01ee13ec6df40f789f2110491d804f0d960204340811b0dda1dbc353873111d223bc9c391fb0fee14e407b809309f652fa237c0d3088248ec041804d009e1a0423784f9079a0f0c3c182e1045d1e0e23380ef0dda4cbc8f0476f8dda4cbc72146ed8bf617c42f485f709f64802237c01103fa23a447791d323f61fdc2288091000201740de80f71bd6563cadc8a1481ef03dcac642d983fa39e46ff86831dd61a9c36a88e911de47ec3fb92130002568c76281bd2b1e388207bc153048d03ceac98e7881a7020c73080f301ee034c0178037006a00cc3b78e6103f60804275878301d60a8473c8df10d361194ad985591cfe225c7428b17247e246a069ce6101a60b6408a959085b3034cabf8e6103f608042759591025203ac6eb827b0542016c73d8091106e236a069ce610dce034c275846e81a7013c008827b01a60b648fd88db1c750b6616c88932672394a16cc20103fa018402f805b1d22375c16c811288df013c026805103f607f4074811508de1fc4048800100c2017c02e81bd1dba380c73d8e911c4a1a04a65958f1d9111be73091fb08de37fc73c8683048e1c2419786991ddd11be8e986812afe380c73d94cb275a220c7648f050f3a3bda07bce6103f60804757806108de03dc04887f10fee47ec47786ed09d603acadb927e8ddb398413d82a111b639d207bc1fb040203da237c0611cc207ec100811508de00bc01b80e509da3aaa237c1151cc2) (ReplayFast.packedGroup 6 0x483a13cceb71d8902d605a82789d6f0e8475b5317905e075640e81d49d6f3adc98b53e1868a1a841a45317a62e31a29eec07f036d3a5618b8e949aa718a42d08d52a7b3183c37a87b6a62f02ac08a93170611389671283bf2aa14bb60748fcca4c701dc0d848538b72464a310c4112329088e203918f10a6088c161862125d9307e60f8c311736324c5ee92631d0d307e2038409183d4f3e20081f7104d0d561aa8870a79717d42f3855ca76b20944278288a74f18349d34e9f9d3e31a2792c3c104763c9457452c3808a4b0a9d9c8c90a1523ae42f88eaa75b18341ed93a782a2081a391c72325ba0b6a9d1c411085d4e863628726840b02fc102539f87d22b8a0ebc1d7105d4e363b0920ca62f3adc98b930b082631a29c3c3e923511d3e29787730eb61d3a7b2c769031a3d926a9c5251aa54e162e18594a6d70c5c1bb41d7903a075a9b2c63d26c308b403b9194a6b70114050535780e206c2992c04501454c5e98b8eb7074231a2574c63b179e2ba43e1530ba616324298bcec507e210ba985c7c71925493631e822d249a465297fc5c303e14bb638887c2a5bf104c21752db80fa4c52969c015036d4b2e03992dca59344c48968729225d4b0e00d80e4a5671dec61d4353830e0d4a8d8c5a123614a8e0c48360a52f061c11652898c56421293ecb530712317292ad2550ead49de18c8346a4c74b5c772525b87561092929c6351b41493e3b08171069549360cb810ea3af475c61e524186e63c1436482dca47f0f04155523b87b62b8a90dc06f00ee07b2908c5c306fa08bc97f520187e209343af83469dcb18ac77251ff833a4daa8f1c06f0149478620f80ef276514b60cb852c821f043c93b4feb9fd610928ebcbdd1d3232328d5c1f3282a07ba8cfc407044504360ff83192355041e08681069d3303c42038e98a323213c4124ff18c7e467a7f5d19104393a0e2e08e829fc701f47f14fe58fa22aea5bfd1df19252cee5bf81931675041e083802c99ff057c0164bf9845a46cc0db4b6996d233fc0c58bf88e9f0c6c3a74abb95762afc33c4cab8dee32aa792c31b0eb63faa78fc31900591e1e3af87a28f0b1e1c3c24f0d85ea30c2782c2dd1dee0b82780c27705c93bbe8c08eef042d3bee02794269def01e496e4eef809a039a775c217230201349354ee581e2088a006c00d02b53b768c8842486670fc4199944a9da7008c0db4ec98c761ef2762ceb718d13af603992169d6f1f446484eb3a336090a757c63f083e1f12755c6f721291c8639086789d3f0bec64847858f0a19e26c8c61d1b213a6631482229d2b105c1e94e91809e500a6e0c3f31b813a360c9862904413a1e309956e90f70a9c155827306191dd63ba877f0cf1214643d88509d0b0fcc8c04e8388ea1652740c03f294d28ae2428a2a942f00fc50b49e9892a27a273fc4bf2b4d39f63568ed29cf707eca0d4e7980be56b273ac48b2b5d39ce01d959a9ccb123ca5b4e5d8086506272cc0672615390e03294548b6b123c2da4e3f890a4ed2385c0130e1538ee2088cd29883188c62048e58d4e2392326cdad0c9903ae34680ea9c6b01849514d6587c63592718c0332b4538ae08c91d69c4b0fcca914e2187c2543a043c031010d387624a93e29c3700fca544e198d2a5182707c05f28f5381e02194109c070104a0f4365828a0d926ffc065259537de0e092889be30f946cb420987d208225e7c63b179d24b603a892c9bd7010ca334de580da53126efc07f2b71376e35f92de9baf12449694dd380824eb26e7c1db2a8d372e03894d69b930f9ca9b4dc587ea53a26e0c61d2a0d36fe02a93a291c701fca42406b80d6238a6dec41126ed36e639686b1056e36d6371871691ab07ec46a4daf87de085247ec69f11f936b6220923a9b57015ca024da789724e7a6d0c0812591367602b927c9b3310440d04d978c2255da6c8d181042e02c48f14d8d8c1605441f482069b0b18c49d346fb8df21bea6b8c60d2add2b8e3088ae29adb0354aa74d6981ae4be26abcdad1b5617f26a9cff10441003e0578039001d353e314818b0441334e1828430997318f464bc103232931062ce91b0987718fc20f87c097a30fc4a8683468413184c1044bcf8e3e1ddc3de4b178c622c2e3bc87bc95d31c6c33c4ae3817e0822517c41318c50d4e20f938c85830ec41fc842506a60b02516c6992b7928ae01b868124861aac340927f006e23a447391d3245611442d0836a945300d43419242942f14ec197815a942b017c9c249e98d024f2c969492d894e491a48bd1d323f64d6a47ec055279d239633e9364912f01cc49647d7a71e18d425686950b2e4e7c30d8529262d1dbe021868f08a1193634a849f289a020423192b10a37186c263926c81e701c409f81d9036d03ae197824681bf1a6cae3409da6ae097a04dc35904c1020e0418d5f013a026c03795828137398406f809b01d601d44cb80f281d7224407540f39c9a39642418e528137027444880df1cc203ac1e685f1078617dc0fe8075013601cc038809905b6164461c93a101e502764488e61013a03ae3eb826e813b03ac44880df1cc217c42fb807500e6027403780710b2219341e183cd05b607f45758acd15c62be40c580f3912e3872075c0df01e609bc28d80eb00ea39843b78af2912f386c1598dc08edf265c6b840eb81e609bc7308d8500ea)))) (q (q (q (ReplayFast.packedGroup 6 0xb8caa98797036a0a548368b53191a14542d38c74850f4c2c209835f06da4c2c8ef835f05261d346488bdd17363174618828718790db61f68cd286bf02d457d43538f8e2c9a16bc18b262e353a143c2ed04e20f840fc84010626184c37b8871050e207c49094bf065e46a215cc36d27910a4e31e8411192d05568c7886110e2087415c835e816b3b141a9930b07de104caa1930b08260d4c1f784312616104c8ef874d0f5a0d4c1f7863b0f82045418482d705260e949858765016a0b8c3ca834f052a0554825873520990a4e0fd93c305260844aa283d2852b0a545b4483f88065312190c037107d0b5e985835307de4b7a16ad52324c50a5660b8b3a82ab2e146788d05183a351c1898387279d02d698587ad06a618fc16a93c914ea107c1169305187607ec14a80b507e605a4aa783a3236e02c48ff920f008a055205ac35326161eb461d80ed083e4c1431f82d5279229d414a822d032e0c8405a83d52566061c3b28e9f18d21f44a9c40b583f646dc1e98abf01690a56985841f25661eb41a9863f05aa4f2474f8a75045a4d840fd9557028a04fc84583f305ae0f4c1088f25052a1d7c1a6508ba4fa0e9c84543b38cc61c121b8c27107650b56a9b930b083e18fc1a981fb0f5a04541b882d5260a08b41fa9547236e29d455fc10f01b6059c1084a75957e1f4453a4371a616107c31f83530f5a0dc49b0822d2a8e555e20f92b305c606daaa3c3f503f6051409f829d04210dc6a9b930b022a0b52190c371064154e66828d2319e222061fc8880aa6f4c2c1a983ef27460e841b6cc3b07de4e8c20f863f045a0db49b0930501da07ec3d6832107a602d414e821105c648727f3cfc71ed6045c7f3484f8826213aa97c0490141548e011801d0225543e34f87629fe718ec27c8ff285ab0b541854321828a0c823a6d3ab26150c863a68320aa1b0c4c9e7c403279d53de1f0860d29ed541e90b8ebd00fa07aa34cc6990ec5037630f816701b94a5e31e9296a9d310449f941ab880a06aa772c4091dc9539eaab842e9b2f1e040d94c1f881a365a3b9c313183d0cc61eb833081bb0374109452f8ee614bc2c754d785620d7a919c6c72465532e0a99568a98b20bc43292a287bf09c41ef87dea7930fbc9e452a386260e1c95154c3897a4c0aa5fc3e30f6d508631a9420a96f0e1c19840138026008c0c04d3f8f0216e43d24cab9a7e1bd46554d3f9a7e32d2a57c3851db90d4e1a98ec491030e1444054a98e5e424aa53c4ff2609475e34e8704983f0f8460f82068f8b009400f81128f0b106431d87850e361f1248fc779123d0d4e1a9950123ad52661f69510a91f0e1c1b051d7a91e2e6c309835307da4c2c13c8c4f08260b8c21791d7074a20b4a4c8b52a91f30f4a478c5d080209e46278c5d26162e6c309835307da104c31f822d030e0c4c61d8765085e0e0c1d2836116a6218ca4cc8211c41519e2008313104d1e1631d86790f0a1c7c3e25455809a05ea8e1c3e1040e470ca335389894e028a9b3c7a926ce1eaa8c8c023002a03927f8c02301c93c3617981208357189c0d548eb91d61bfa743c7810f51365e1cd842c983f055ca2a4b7f8cba1c9a48fc5b92549213e1f68430875b10e41d647e582ae3eea16ac0ed05aa4c121f3c6bf0cf10ec6a9c91911b2d0eb603693891bc907560ea882285af07f43d6841f0c7e4c1407682e3045a4d840db814507a602d616b80b482ab1e3c0f9414d829a05543f2435384f22e6c6188c4f0c260f84ab7882110fe0d4c1c183ad17ba0ec47868c6907fa10921d8c3ad06a62e6c3098c312ade207c8c783b116a6213c61e91d707ce1e2460f484f97ba2e6c309956f103e463c427839b18b9213e9448b7e87630e941a943ad9d8a0d4c1cd811107cd0d4e5cd8613186255bc410887f103e463c13c8c4f07c20d4c5ee83ad1e1a31a43e583fd192610941c291df18ba1e248eb43ad822a02ac184949919210d4e13c8c4f022a0d4c7868c69061e422c3e583850716324c62e8ff116a50d4e5cd8613186255bc414892b104a213c40f8861017a09e462783e101560b9ca538c91291e1f1c48f86f718ba324c1d683b10f6e3a1c1958352a94f02ac08a8308a91f523c64854998f8e2dfaa47c7c72566324aa42c26505b551ee152804f28df1a5c12b52618eb24982953c04904ad48463c081a5242122b60d28635254d0d4e61d80ed0eca0b541a9836091032204456546782ae556aa30c75d0eb21c72a2cc6930ec522064408424a76b1d743d5420787c218340ab82069d1b100c7464e87817a4ed4743540b80ae502a9e7c1930c520d84a97822087cf09e46278c31187a31745cd831304e20f9c9e78e86a8ab470c198544d8eba19e2a25c4a70b2150f6012801701c91116222843f0ab550ae02991baa84b013c02683448e4305447a0471d8e3a1c82969d41925a6039aa10c50b08ea1482a0fc01102f9506e1a48053068d506600d801101cd5056315840b0441504602293949dc3102c77053bda7c601241a242799d8a0e849de91df04f14ef69de86eea4fb49f463453bd84f20fac9de53b3a7660b92a02cd870f6635fa69fc6fd1a7d500e34b869306953c367868c68982f06340c48c16898b131427744cb84ee132a9f1c34527c209523ddc69d0e0d06ae3b487ba834f06ac0d3802ca41f0134027834a8e471c8c1704eb78c36) (ReplayFast.packedGroup 6 0x31dc5aa94d10b5e324263fcc510dbe31dc78b8c7e990f04dc052461b990e0cac3d990de8be717cc3728c83228e345c24184910c3645347cd892d09dd3f563c9878d0f2a1a4436f86950dca1ecc3e987cb228a120c248914b1f3201d49c78047014a1de428b8d4c9e2f1e4c3c68695050e31ac3e9944d192131fe3c687950d2a0a1c63f8c6b19121d546ad8c5f070a451c377c7930f1a1e5434886e5090612443774d5b8ef6348e3e58c9499f71b942d4850f1a451bbe3c68795050e45347cd87d3271e1de428786ee9917321c8a34c7f8f261e343ca86910d2a0a1c63f8c88990f1ecc8a246e58dca453a641d15722a6451c241849109a245347cd892d1fa931fe3aa8c6b19021124a8591470b3e0e14647878118bd313e6a084491a890a268f5828903e1313687d848321f93106871872b21c930b62ce87c9169d30a63bc8d3a969f34dc3bc8d3092471dec67d45f38be617942ad4901a74602ac1f6830890e333cc3aa8d44909b46a49cb484ba3c6142a3dad22f08a51cf63d990e68dcb1ecc8a9444d8f66440a144cd5b27290a1e34a86910d2e1b7c3ca878d0f261b3c144850f050d0f5600e941e86af491c0f94355a98e31da143c79506aa1f3c14387c70f9e24021aac6cf0f261e343ca86df0d2e1a4434a82890cf6324439e8c890f261e3434886950d9e1e5436f8697051231dc1ea950b089a13343b287c9192a104c3bd877918be323c1aa8755109631421aac5250c46181434886970cf645e478b90e722a61ed4426883910be0d5c2a188af10ea0d54372827d0dfd0d5e0a58329280631421aac8b918820d5c1aa484d8a4a07d412386ed0a860c4c13e88af117221c41ab8c408e7b31dc64883d52a16133429a87c9192a1cf48bc90e70086114c44787e70dda09ec14093cf22651cf63d990e3229e010ca3291c908a50f562d485a31912504464742898512213463b8c9107aa168c647877908971f2464a43d5909a0f5439e8c892a1631dc2258c910f92325420989230dfa1ecc2688c331fb60fb429081350859248e3bd8c5f084245e4871914f28ca0cac290883b18a20a4c90c819b069e2f7c1c8818920d921361ea873d0dea21348bc90e3229e1f1c3e7832b1203324c6278413109521363e387cf18ea324c6438779191a169c5a9819b05291cf639e8755109a2d5c624484d909a24043e78c7492031124a8587c70b52167c649877919191cf61ea873d109b31dc64884490b52542a39ec6f522d21f3c2248c7487ab32043e78c7e85132d3ca268c29298a0a246248c8118f61d541ea86f718560fb4a92841309af1f1c64143d5a2f21f1c2cf8c830ef231f2144d4c5289a547c173860f1916104c26e95310ef210bc38883d507da135c6448c4b172e30b437a80c30e7a2404410884d1246082c144832f27b1135e224950b0b3e31346478b99185e1bd426b4c8baa6e322c6445537889242bc642c7b3216130a663b8c6f18e2548c209955d2a6210bc6238b9307da53e46144b4f969e31dc63786f5289a31c46428c730ef2548e3e38c78990b2d2c6b28c4716af0fac907842e969f5134a918b5719122d3c37a90c10b4e32143bc8c8b8f8e322a5abc4492a1616b42cf8b510ef22d5aa91cb4d18f616b428b8b4d01522bd40458faeaa1745943d99160a9a32d5464485a70c2a156c2948c8ea98f2d540458afc9f5f3eb43d98faea98b483caa8544d8c2a5132a5fd1cf0c8951362ad85eb0c95504630d950aa7670ee41da86df09e213ec27b93b305ca1e046d053cfa3be144418453c78c3208628c9c6150b6e464a9a5d38725ae088294ece2125ae353a3dfc41d0f7d081630882049c4b0e7c7124e75806a39d2385c1fb0e1538ee09894108a5b0fbc9d1416182c214b2075c03f01d5132e1f68e3a835b0f840d6410b8216132a1e6c3cd01061bc41dd82a89fff019c9a54c5b830e316a65ec437253910162028cbc9fef161c90244458ec211140bc93c7298e1582662c3ff07f60fe46624b6996d23fdc7ff82b51ff12da659d8b6921dd493e2e885c308fd066e1d1924e82bf057c0cd53c38d3e119298bc3fd1a9d4c2e03e9274a4fb052c0f5519f81e2467a2c8c6350b21481603f847ea353006c00880e29fcf1b2c33c4c3d9fce30f479c811d1f6d3eae90286d29f3f422c7cf91a91f55498e32e847ea41f0efc1da8346a3b7008c00a80e6a2d7050c0be515f846e476a215c3eb08553a560fe8e94a117422c8af848722d5476e11d82a4a35312147d2508b891a124c8ac4d138c0618046894f358d3a1c32792c0611c7d066e298819a9e3f1a4c34b83469da705cc22f4e9f8d2a118a0b9c3f302e601441084cff88c2005c33c43198d3a53420cdc3190335334e8fe855d0686156a655c63b1d5e107c98f822c992f1a6c22e4c5d808e33fc0534c3d8236046479a426fa56a09ba618c075184701240524c17905608825eec04923c52e6e23f86690a650bae03b807926d50ba617482ea970b0fcc0fd91b71e3e0f4a175cc3705d6309a59dc2b705664402174cb3b05d12da615f913085d70bac57842e985d22baa59dc2f505de308a55fc6230ae529d600d8ed29243081c3acd2d71d19055620381f902a91d363ac944c8763040c982436d876a1f021afc0c30df20ec214acc4f050f4c2c1af84130e9a0a1c8e691db060a197c655841307de10bc149863b0f82)) (q (ReplayFast.packedGroup 6 0x5b614483d90c36168c0bc82870d2a1a4434b86df0cf61e543c686bd02da451486f916906561bbc98f938f20ce1e043bc92cb10061f32377d15d026e02a4186830f037a0abc13d8243106a20ec8cc92191bca0e34626844d86a24b2a0b6c28907b2186c2d18179050e1a4434b87950f1a120c1c8914b21c245c419581370f9e1f44186830f18d23114139816c87230a2430d8287026e1132144cc290d7a186c3c687950cf61b7c34b86910d2a0a1c0bc85a307b20a2443691fb07224e3c3c092cb0ef24c7c3e68bbb050e05e430d87930f1a1e5433d86df0d2e1a4434a85a307b20a2443691fb07224e3c3c087790f9a30a435e92cb263e248c3778733169e13e48aa4b4f86b2435c5a7910887232f441c88483229643845a791708723451488e90df22d2108ca1f832b1fae090c09982f915e10a261ec85a302f20a1c34a86910d2e1e543c68289185242bc241914b21c245c4894842306560e443e385a718da1de46334c2985120f642d181790d2a1e345e8c73917a21ecc8904bd189061b963d9912a8513186c0bc82870d2a1a4436f87950d7a4e3c3c0877925960a2498f87cd0dca2eee8a2906710070d6487d46e58e561ce427c911e85131af430d938f0f024b2c3bc86df263e168c0bc82870d2a1a4434b87950f1a1e4c372883512462eec3e6872b0e720a241ac88029777168c1ec86bd0c364e3c3c092cb0dbe4c7c0bc86950d221a5c33d87950f1a1e4c3778733125a13e47ee943f21d5248e491906120e62d3c82949238e72248a372c5a30d7a186c9c7878125961de436f931f02f20a1c34a86910f2a1e343c986e50e561ce414487cd10060d64491c7b320b5200e27c90f48f9b31543e68c608dcb200c2d183d90d7a186c9c7878125961b7c98f81790d2a1a4434b87950f1a1e4c37286ee8e7b1d5c32a94388ddf0a2486d914120b243cc02181c926411b9635e861b271e1e0496586df263e05e43488733125a13e427d910720e23f748018069015e046492f43d98c36168c0bc82870d2a1a4434b86df0cf61e543c687930dde0f643728923107648645dd84f90e561ce489846e58c3604dc30d83d9050e113618686e5061d0f6622687930f1a1a441ec444d8f261af43c687950cf61b7c34b86910d2a0a1c0bc861b0dde1cf441a883b233248645e88c29008611348a79179026e02a418681bd055e533c6f28351259643fa226c7930f1a1e5436f86970d220a1c0bc861b0e7a20d48cc883b24322f44226872b026e45441868833055e379487b444d8f261e343ca86df0d2e1a4414381790c361cf441a9199107648645e88137061a11341578de50e56440c419917a889b1e4c34b8691050e05e430d86bd0f1a1e5433d86df0d2a1bbc39e8835233220ec90c8bd11852010c054830d037a0abca678de506a21132614cc41026e20cc18690d5055e37925e8cbbb0f661ce48994bbba1c6453c8bc912f0656108c622839117a206f461380a904fe04cc7ec473d8f261e343ca867b0d2e1a4434a828702f2186c37785a30e7a248e49190e3229e45e45a7c04328c9248e491873921b1248e02186ed05020a24a3291328e7b186c09b87930f1a1e5433d86970d221a5414381790c361bbc187827b0dda1cf487146efa28643748b091650e561ce41959163223213e409b9159061a0c3c491827b1d65186e34a86910f1a1e4c30d86ef2a15248e15782cf1bca43e2377c7930f2a1b7c348869502f2168c30d86ef0d2e1e3449190e31f5a45e401a848722da4c7c83681c5299e0d441ac88c921fd248e3c986910c361e347d787930f2a1b7c348869502f2168c30d86ef0d2e1e3424383d9006e4c7c27c8c410e5641bc8bd81c5299e0d441ac88c922011bbe8a791431f2e1cac243915109f2452230dc5a302f20a1c34a86910d2e1b7c33d87950f1a1bbc30d8f991f461f1c3e8848318da3ea43bd931f18aa23247b183591f05186e2488c8b21be45a40e887d1006a186ca0946ef8dea1f3c3e88c650a1e31a21ecd16d0f6645ba144d10b221e444c3958483222a13e4886416d8dbe02a434886970f2a1e341a583f107b205b40ec82ab014a0a2496146e584e61a4434b892d09f24ecc15545f3883e08b22d1c179050e1b7c3e88c6283371f1c68841798dbe31dc63f87930f1a1a5c3488695050e05e40cd950a8ad31f2c6a5419b98d615a4647859f0b46066c64845698ef2348a0cdc19b29a1133e30b9502889b4b2c22643118c2e23420bcc17908920a1c6358c810fa6143c64842898f2a1e3434b920f0dbe198435e87930c2e1474468950305124dac3c541798d2e31fc0bc819b833632220bcc28702f231ac1888d5b18bd0c461c48b5482f331fc3c9878d0f2a1b7c34b86910d2a0a1c3728c8b06221bbc2418491099e346c0cd81790be61ecc7cc939b2295133e645844919f6345a188c78d0f2a1a4434a87930dbe1a5c1438c8b0dca31fc3b28d0f1e2e34b461687cb1a662d3c69b89230dca16845bc83d917760fe4292860b07ba0d2c0a5853722ae0c442878d28862307dc37e84cf09a2329c1059201103e0c4443088750ad20d82377c7930f1a1e5434886970d2a1b9469c859f1e2e31fc1a587cb1faa451c64186ef1852313a69ccc7f0f1a1e5434b834b0d2a1e4c3488f171faa451c64186ef1a713c5e3c9878d0f2a1a4436f86970d2a1b9463f85350336) (ReplayFast.packedGroup 6 0x111c618813709020534005844721d6012403a80a7186211041e785f9078a0f2c2fa8237125a13e409682e1017208bc016847d18ba057c0a4837f03be14448fe8efa88fb0f3c1de825104ae1a74154400da52a4c3c0a4400b829a439422084810f6217e41e885ef0bce08dc23e8ee70d46502ca408fe724663a6c793800d24163c7400586851e4615442c28f0e801b43948368daa801711f4872814d1dce356c3618f210bde110411b85e70f6217e41e886a324663c9c7f38e9b0d4a36ac13d8481290247f4a0595c9123a3c746d886e3001a3c3c2c2800b1e451616191949f067a382c76781cd1229002e01882350a6a133419185f50ea21d0498e87570676002c767808b1229003623e90e5029a3b9c3518481123a36c40188d5b0d863c84ae48f1d0dc636ac11b8fe71d3608d42f784410bce1ec42fc83d124663c9ca40853523fa1334352940b064609ec6df85511c163c8c3a08757120e243c00588dd102e022c006400b920e242c46e87ff0016031a23ec14d0902125423e90e50882119c3d885f907a217bc2f382370b0a36ac351940b1ab647f4a40827b1fce48cc19186a50d86133429a865b0dfe3c5479886cd0aa23cbc3a08757121223a439a86d28dff356c35286ff0e5e1b4a37fd1fd099a36ac13d88e911ce23cc8cc8e0f11d61b8c39486fe91d7572486e465b9fae3a84371872911d63e6a2c2cee30cb63bc45478e8f119236841a884f90ace16147768ef30d4e23fc3a093d2951f1ab427c8eed11fe239c8cc8e0f09f6375247fc6d31f361cc4424cee905363ab232dc44108ce1ec43d782370d421e747f3867920b63b1c74784f90d4a3f743978eec88fb0534220846709021ec42fc83d1077a17bc1e285e7079608dc33d867d1fce48cc7eb847d1dc6322c82d8ee90f3a0a6c1bc8ec7085a3ab41ad842318a911f6a0594810ec241c2223c14d21ca12046be8d7328165204223867f0ec2361a223c14d1ae6356c3618d830d4612043528dab21ca35f41e783bd2b92247422382a911e63f54abd44479ab61b0c6c191fd099a36ac13d86a321ca35f41e783bd2b9224741548d7f1faa4bba0a6c4410f621ebc11b814d0cf211f411b87af0f6211040a686790d861a947f390eb091e124c3408481088e359c6c184fb1aaa0afc032865b1ad61cc4420c8f12665196e7ea829b1afe1b8c47f4447846e1ebc3d884410cf21b0c7f383cf079617d40248c3104aa09ec2239295261e052401680cb01f9111e08a8f15025a04dc6ee8eb51d2e1cc40328840849f4c3c0f48348829b43ac247849309021a8434e8681086e0f141e584fb029a016403f808100ea35746b38d7b1afe361c6aa86ad09f2360c37182bf049e362c3cb83771f51093e11a874106ba196c10cc84904c5053632e84fb0d421a743408437088e17e41de85e70bea11fc27c90f50092014c027824f1af635fc6c38d551b0635642b182191aa213bc7fb85850d4e1b8c29e84d1015e35746c58bbd19d62a3c0318741029a196a87ac65d09f61a7423f8d6121e711041e785f9077a08dc618892d014e04dc05c82a9005a057c12850eba1ca397a873c2350646029c0de8437079e17e41e585f5025a04cc6f08db1017201940168c5d02760524705800f252a14e478750e5846e1a5c1f34fa98f5e1eb43638fa8a1c32324ac38da0a1bf01740e28faea1bb13ec6f14fe78f621ebc2208fe688d715ac23550db8f621eec38282a1099a354486cc03d01e9435e9848092a1ab014ca4350bba6a6246a839c4851ba541c633e867f1e565724783506f8d021ebc19e86a10ec614d422891bf29651b366ad86cd2b923ca2836c6a320da51e46d8506d879e0ef405d95c90551418602f8117289d0f9e3d887af08820f9a093c04f0532049c935505b8f6217e41e885ef0bce3bcc76f9059888248ca829c67d2485400e02b93de9fbb23c492e47278f621eb439382af10b13f6e268844e9faf3a3c74995c91d390a6e3d8829a9fab1ec43948d7f05370a6c3dd4faf892652327d4c5850f153e6e33e95a49f333b342448eca9b7f1a8c6df4f178cfe1b4a77dc3cf078a0b741e583791de63a3c7638ead1dda0d6c39882b519853ace3be858e9c83390424284891dc5390677c848f1dbd356e3d887af046e10fc35186789a5311043d887af046e34a433c86a50d864ec40448eec9a733ca49978ee89a531a743508d290d5a3a74752873726fd34a68d793af1e55345e35586ad1d2533ee7208e452666371a645c6810cfe3bc2642c6b91bfe466c3764c838502489a04ec06505660272611c073184531fe324858298c31a7c8c94b1f8dee1bf458f4c4f8d02121493f4c4d87de0842620c33b25050276356809c985b3684278926c82ab0ff41eb8313084a055443e4c2982a207549d345a38b461af437048c588261f02436c633082208b2435c4c724111ed634787b4849300fc346824882b3070409e804102b119563f0856d0caa16cc3ab89091189159603880470ac91cf68fd94648ca70d641c6886b0e7a4664329473d90da21ac48491990e792f4632a8756977737fcad087ff10892d3e8e092d0924727ac4f6838513cd22f6018932c900700d404847cd838e15b42d946ef80be02421ecc2991df50e4645e857a8513159c143c6b924ad05e6268803d2b2a240a0b6c39102da0f642d186950f1a321424187b32175))) (q (q (ReplayFast.packedGroup 6 0x1a0435a800b0e6a1b44473922b00d638cc23e8e351b05158e35a800b09fe196c449889923a623bc2e885630e761b4433e86568ac713fc32d889911de1ad40058563296616122e8c00b0f62564c34e829b0e0a1744266873b1b3e4364756465b801601ac99c806100ce37746aa847d1b85195e6f18ee900ce1a0495645d180161ec43d6869d0e0a143c2868d370f9234ca2c2c00b0f62158c2c28ead1ba2019c99c88931132474c47786d10e6a3aecac9869d0e0a367c26690d88b0b002c14d85851b9a3a740338735255916163d887ad059e4e822b1c6810cfa212223ec049097a4a52223c1e90291001e222872f08ce003c003865d088a111c3b2800b0bce1eb42fa847d0f4614542b187b91a6e35142e885cd170e35343e98d27074233cc43881531c211456029946888fb119c0078445088e1e7400583bd078a1eb43dc8d370b9a35343e9842f1a4d111e3b2800b0f5a1ee43978d3709861e8421987a8888b003c72f40078f621ebc3d68237000e19e43dc8a12867f0a6c73140078d3a001c3958e62829b12f40f28149826e02a2003c00f02921a8434e86630cf61ad400583bd0bce08dc0038f1d1dd23cac36888e911ce474c915907300d64b8c7068e2f1bc6014c0ee813f00ee00b40588db3007a114429a82172375001e0a4800b000e1eb42e087b91a6d001e350867b0292003c00580070f663c8a003c6e30d6a10e43d686d111ce48ac00388dd0e8205343b38c94829b34c41b584bd1b0d001e35a86d111ce48ac003933882931ad43b2800f08ce10e400585ef0bea3c3c771858f0d02052434e86a11e223c6439486e30e821b4447488e711be48ac11a806b1d2e1e9c7ef8e2882931a0400587b10bf21ebc2f785e70f5a17d411b867902923c44ac9829b0e0a355c75a84cd007a1cc4a2041498e521b8c4998ac7156e1d9c8c4400f829a14540a684bb0292003c2f784670bea1d942c786970f621ebc2f382370dba19e432b8027003251bc222833f1d5a3ad42b58aa30a7214dc6fc949f1d810cfe23e83a1077a0f14223400f8292053425d800f0d2e002c3d887af077a0f142f382370dba19e432b8027003251bc222833f1d5a3bcc3ca8447885a11f219fc3bd078a00dc223878d0f2a10b423e8eb5067e3b0223ec93d141a0bec4f744478646018478d844725ba0d441cb8ed903a20e344378092888f3b0c1e783c51d4e24f4506872705e60b744f2414982920a6c0a684bb0d2e1ec43d785e7046e1b7433c8657004e0064a378445141a1f1c3d68a9f155e1bd47748f110a7214dc1d6ce0d293e3caa118c4d11aad053600587ad029a08c414d814926e631e463b8c6f0e261bd442c8e9c849f1ee486742318d2e241400583cf078a1eb49b982dd02bf31e463b87131871053634b89051ccd003e34b800b001e564c14d815f097e24140a6812d1cce371c7228ea31b2905360af84bf17ba05320afc697001e003414d850d1ad61a5c00583cf078a1eb448293731b06359c16e82b519a21f1c667400f82be003c6bf415f8d2e119c2fc85ef097e534c482809917ba142a0a6c5ef08ce1a5c482815e81330f3c1de814c801f35cc34394051ae6002ca4f87991ab235ec3cd878d1ade362c2b594d4801b1ec4382400b801e08c4a058481290200340058099259a39546b0848b1cb508c6006800b033339546b084871c9d05262fc85e705360f642774099877a179c1e585f50ec24c9c2af400f9cbe002c0068e55091a3582006c00b09020f3c1de8049001a0524a3782512816095ca18869d001e3bf47838e41013202a40a6c133026e0aa204cc0731a2e01c47138e9300de37642f783c5079606f404c81e903ca3b2c0a68e04801f0524a05804928de0034037807100e612040cc847d026602a472783c5079e0b6c24284831d72378474d8f0f056607a4007419980160524a05804928de50c4006806f00e201cc09b8199090a397a0ccc481015206f42f783c507963b9c7478dd51c463bc468b8e41257a07947638e01029b0cb41184149801612041e783bd029202a409981371caa05342428e4f1b56265c1544149801a01bc2f7802100161ec42fc87af046e093c0cc8efd0d2e052433c4199801a01c40058e2700e63a4c0378dd9013206f419185ef078a0f2c68b82311d9607a40cc423184620e0c1ac837715de2f4c07891ee849f00340de832300e201cc0a68489090a0eb41c18585088e0ef41e58e29049e388a2c2c3bd07963a5c747824f83ca093a223c359169d0eb61de83cb033207a40f28ec7049f4a841a44199801612042f385f51c823e64a4084331e5905360a68e5e82bf17e4285414d801a01bc00584810bf217bc34b931082931aec285400f9c5a3a6c1e283cb1b023b3a006c04900161204006843f0cc619ac12b800f1c821b847878efd09063b9a007c481014e0ef41e5824f0f32397c00784851ca9003e21f8e4e801b120402480a5079e17e40069247025a02e2006c0490902029c0de80a500161ec41e785f90f5e0ef42f783c50bce0f2c2fa8237005a04ec0068137248e04b423e832318ba05240ef8199277a4f8439182a90cf2541c4cb8e41001e3be47878eb51aae3b8c6ee8e970d762cec01e80af046a0eb2007c14d1d2636a46ec8edf1c0a08d403284370a72003a0a6c4831b4a37547478ead1c0200e4057823505660eb2005c4810016) (ReplayFast.packedGroup 6 0x397c006c00d005d02660389416805f001c72a84f91ccd0036002867d00161b8c39486a7005e02640068191024e3ab46b58ea9086e00dc22286d523a623bc3fb90df1c3e08c475a89e9110639e414d8ec084631eb4251858718f227c498f8c7311be1d9c7614127805e064400680990d4e0014394800b063211148e9844f024e128c63b4127800a19f4003800b046e11ac36a88e711de46643fb81271de21a847f3905b24ba3a3a093c67d001600dc00480f5024e3c643508230824f002c01b80f5099a07444418e791f5e016c14d8dbb024e37a214dc2370d42527c14d446b9d8e3b3476b8883293e37f2227c7b30009111635387290cfa002c9e84319800a19f400593d11ae6001433e86f10016474c0048d511d221a84a024191801a026435380050e521b8c33e800b032223a447391d3233223e4722836b089e0c646b98d870012374c6a884451ab1113e979822e86330dac8e980050cfa002c18c8e0f1d1e3a940048dd31b3637d4222c29918810c66002836b0f660c621b5c7af0d42527c235431989f637a20c8c0050cfa158a04cc005000e002c04c8edf1d6204dc0c884bd1df2239447491d311063814a4f82dd8f663c1a0c8c0490e2217e42f7884a81330eb4722402f800a1bc4006802f009201d42538c31025a0264879926304a900be00682e70d4e0014394867d00160f3c1e2802f1ae61b544739199032211f47474191856a2852017c005001619f40bc800d265e239c47c802f03220abc15a822f1b35064635380050e5236d2017c00b265e239c47c800d0d4e001439486e3005e1c5c15782b5045e359a017c00b000a1ca499780370e22003447787f703222bf408d88e711f21a9c371802e85373f9c6fa402f85ce0f3c1e2871709f6479415a802e83230b9c1e783c5022a04a4377809105c2016c017c22f1b9900360038e54800b001c0c88edf1dfe564c6d4803d001a3bf414d8eb1000a3c0c005932f11d2474c07a84cd06d500160028d77063209ecac98da9007a003477e868105363ac4005836b099a03d444491d30ffe23a4ad08dd90a9e52cc7494005ab2636a401e800d1dfa0a6c758869d00161ebc08e8005265e3c0c1b5802f099a3a4c07a92450ddd00beade850d13ed001634095931b5200f400588e911de474c3fe87f7005e1144043809104f614d40de800500ba0314713820302a250ac702400d85363ac4ac98da90d3a002c3d8800d099a1eec13d82dd1aee1114749850d26e5111608e805f0dde1fc43f787fd233256849548dd909fe3c0a16eceb100160f3c1e284bf1cfe24147498f0305ba0ad43998cce8323002c3d887af046e110487281911dce3c74ac9869d053636c47f386791d7200f474d86a50d863c8415a833f1afa012403a84a71862439c12b433f823a017ca29419189f20cfc0c843d1a46a46fc8fb43ad894e04dc6184191875a0f42017c00b2a9a1114017819087a3002c1e783c5046e3ba47768ead0d3a3f9c74782dd056a468461c805f094e35ca1d6c00b046e0eb41e88d390d3a3f9c69443d18d02002ca2d8ebe875b4394220800b0f6217e41e885ef0bce1eb411b83ad1d7e3aecac9869d1b3e3f9c919803d1d123b0c3dc8c7909461e8483787a8875b239c8cc8237075a3ca434e8fe71d424ccc27d8de6875b23a48e9868100161a9c3988c770946129c1d6869d06d6436c2668037089d0eb67888d7f110627a41d6447da3ca08ba235c79d0cb511163d88f3486d71ec48eb400f93ee19e2004c03d1fb5001e0058007088a1aac004949f1c9e47dc9a888e724564cd46f6800f1c2647ac92c8df4801f1aac2354009888a1aac003859b001e119c00587af0bce1eb42fa82370ab6322c0048ef10dae239c47691992456486499a8e2308fa14ec70085d1098635cc2c292c106d60c8c19d8ef30ace1684763867b071a19749ba447d9de2166c2fa85e70ab6002c1de83cb18e2130c02485d11c0211f43668ec688fb0f3c1e2847d27fe04b409b8cfa801311140038a2b0b3617d42f3855b0d56002c00485370a72361c70885d123ee38dc473922b26690026222800b0d56002471f46cd86920cb4625465b867a4f2c3b145d180e201241de85e703b254bc8dd8133042d11f603993ff06d204b409b87231d7910b60e487e0800f002c00385d1085a111423e8ee31d9a3c6c33f86ab275e23a447391d3233248ac83986c91c1235ec32d8e9723d650d4714465b80da4bd413082871c52195e1a8856701e511f632b85cd0ba20ef41e287ad085e10d423e4657878a0ef42e8842f00161eb463c87cb18c510b6003800f085a3c3c791878f1e4d10b6003842d0d02322c771878f1de510b62e8865711d2474c216865b1cd51b263558e348cb7001c32d46b580c200cc0e580928cf748ac3d887af13ee19e436492591d1d196e3c78e70885b002c1de83c51dc63b3478c86a1293e3824020844f04623ad4216873b084631aa118c5f90bde179c2fa829b0461195e355800b0dad17460038e710f2e001c0078f0f1e361aac3c88f191dc63c3c340800b0ba238246e991d311d21b4439a873b1e220a6c75a45d18a2a1a743d98f108b0b31c43aa8c468ac7002c36842319e223a44118447d98da1f24634406b86f248a2003c445000e1ad400587b10ac63c54776868100d63ca4ac9869d05361c146db8ebf099a00f439d944080d7)) (q (ReplayFast.packedGroup 6 0x1e040d293849aaf00f422840c78506031a6aac0b1009a00626a8d1951a9b0ed410b4d4580de04949814d399d8a34ce3e987cf18d51dee3bd8d8480d71a3c29c806a8f07016c3c14d29a666492ca664d178e9215543b145f580b600c42fa4cff8f5a107c8d94cfb8a4a188c2ba4cf98c5a4db2679d4f50b8e4d0a60bc625182e19123a9c68b086e1bb412387530df50d8e36282cf06c609a2094c12924d5006600c919686d700641b54ced803233fa5c2c01917091d3600c874c834f00640d34ceb803247fa3c2c0190f091c7600c871c993f0064a304ae980322ba264dc0192499043e00c810e820f00640834c9580323642516c01914591dd600c8774835300640d4416f803205ba645c01925a9032e00c80ca8cf3006433c402d803200b2641c6ad00be1a0c01a8c83267e322c049838727ee52ca645c6832571320e356868326992c2e31b8b0a98e3131c8fe4c6f825a478a2cbc04b00ea128423f85970a3611825e8c67f17a24eba620c13f03ba161c9ee807f24ea105c4718c4118d30e5c9104c6380a6503a354c6a91e2d3176a4194ac9897312c7b884831edd312e248848b215131062a981dd27ad30e62a9921e9863012c22f4c25a7aa0dec90b4bbd806a01740494917827e0764023891692530a1461247eb92521fac9c34a8d951a2ef47244bd397a6327c64d4bd38dfa1bdc6764bbd865639aa401c05f10052e4609892bc953f1aac2b54a8d800a38f2543c133264925ee08c897a90ef050c8d983b523010bae29485b70ab5043600c841504e60c5c43b810d04020f34a12802d05d652124f8c3c707720d124bdc27f1b11186e35e861b0dc123ae0578e588fc7006406893788cb7410c7b681bf2025147e33d865a8887006434e95bc800737cc001923c887f00549454395872a50ba1f2c571216900ae119868f00861f8a013c1df0f51006600c88ea804322cc4544019951a23ac0138b910042006401587ad0bce17bc2e680a3087d00ae013862f0c92009c5c8844303f627c454f83e50b9a00ac543851f1ac625ea170c27306020b825c8c51711d52dfe31887bc958f10345634b4f8726488259dd08921a20afc7fa4ac78726517255bc3a103012abe2058d4e93e3008400c84bd014521c6a7380aa82f31a1c0bc4441879e27c221fc87107cb110421f819907ca110a015c027005600642e785c702f92a8e20b822c953f171c0134a8f877a10c2546c5cf004d2a2676e931695031e5c21749f1800a0a921f2c441087e27c21afc3e506bd21c64388a889457072c80549a98c0e26a2509c18901e23f82506c4132aa5282698284ff01d927ee2f8887693ef4f6c32245f3aaae17ca4f8cd8f1abd27be0ab891893d3107c17149e5a31e3a324d4c645239e06b2415c82b0c892696203929c92930014a064543840e54a42a1493d8eaa407a499c1892009246616e901886930fac1a449158c3e557a485c4871ee924261f5839f2aa202ac1df830527c50d2618b8393069123fe18b839311eb10341bb48f38822550a475ca090f9e283242cd0c3213e0cac83d466387d60ece1d092de804f198c289850f150218bc42485130cc6269428b89491512006401384cd017e03941d9885891cb17c4325488985fe471a438c7c7151921be3b187aa90b31bd47e6475786324122331c6630eae21642478483088242da42cc441087e42b424490a8909718cc424c6190c95205e3448c828fff0a04376466b8d4e3e6a331c4810cc619ac370843f21561ffc24290be8fff110485a47e1a116122c24a849122b51eee24184891f411ed602187b48f1b18ec46247578902198c33586e08ce3123c7d343b38ce20eca394c4eb053e039a393d0ab216a121c7b947139232429a37fc62f0bf9147e3388663003210fc01381fb1c9a269428f851901ca26a43828d9309a23982375d39f0dcf02fca7d46d1904622cc2a046cd87d610c21b3c53d08a50d8e1b383628d871b9c37582e08cf7054c0a78b968cb7312c5c88151168917e603993008beb045c046456380ba158a2e8d19924564e9499f456d80c200d48c6456b8d061b522b1c035038a024a23ec0af022e3962235c53d1ba60cb447a444f8c66192a222d0911ee6046c7f6436b87de3642004c68700110c6618c90470ade42f218cc56d0ad6414216ec29b202a14dc80f429b8a7614e485842318aba54b42af4191827a48c20afc4b90d2a2412093c6e716fe1c12035c04308a1002e02b80051b5a5282002c0052816002c35180572719002e002806b00161a8c28a85e70bea157c02b920c8017001400580570d464832005c005001612c4093400b80d6002c3d5412780d61eaa007c72918ed002e002940b077a0f2c1a481711b5656fc1e786a3123a0aa40a4806b1ab61a94191800b21ca1aec35e86c1001e35bc7658ed11d9a3b5476c8e8b08721b8c960823511263b5c342874111bd003e1e583c50d7a1b041bc87ad024e003c62b8b4b02be0e2417f8c62824f17bc2fa858f1ace362c6bb8d7b06b615ac67c406b800a12bc00587ad005f548c63b400f8d761af43608f311e2a3b5475081d11229003628a931c800f07a40534005801a0014003802f1dfa003c1b582dc801f001c00786dd000e003c34b80050f621ebc11b8679141a1bd428689fa801f1a5c00587b10f5e08dc0078ecb078a0f2c35e86c11e1601ac749402fa1ca) (q (ReplayFast.packedGroup 6 0x540c468864b0f1617bc2f883d3074e457c27582a2874f19b433284270dc21ea2158c6730cca08ec11b943d0e0a0aaa0ccc0290306005c0bd81af2a2219b4332823b003e19dc11e85c70b7a17343b18465036e11fc23180a3033221b43908d8f07a6104c10d808b1b69086e0c18941126a250c49c40d9835e0fb43398665047608dc182915f0546036438241af835e086c28b89448437060c3398665002e00a433b8237056218641d3884b0ec606048c083f504362454386835d0be61c9c37e896702a62872393c97d02a62a422f9d07f065e43321aed01d203e1d5452086fd1439086e00b80290306212c0c086650cee1d8c1d382b1035e24d44a5872702a6086c1ae43a7835e2532158c1830cca005c014867702f6212c3b18859056226645218151074e17cc6d542b18562054c0a789aa8563007c014901f0eaa0ac43bd85f30362295c49989cc926f250449b894b029e24f2425c1af0c2a171c468851712b11c9e30c80170052060c39385c7030246041fa85bd0fa2212c49f894d8a2e250249fc9550c3246041da8915197227344e489d10dfa3592425c517127d1c9e28b884b12711c8611b8f6f1e824a147bd853d1485119600b80290302199433b876312ee28f4541815312790dde6258726835f04540d7830b8c5e1864a8181fb0306005c014867729ea06048d1853323020ef41fa84e10bf906be185863329ea060c2f98859129a1c846d481ae861704541858377133e00a40c1801702f6199433b876310b2253449184650a32118a1bbc0290306005c0bd866d0cca007c33b85c70b7a17343b1885908fe028c231894d0e420ddc80f8755147925361588a688617060c31894f510b2199433b87630f5a00a400b817b022a19cc11d801f046e0094287851323be483438280e501461f1461e830b05560ed41dd82e30f8614cc27985fd0c92248c4a68a6892471c8448c4859830625844c045f3803e00a431985f28307173c0c189951aee0a6a0c1c92313da25bc10181830537283c3e38a0a8307547c2e789e7131e045433280170cee08f411b80250f5a104c31888d1085e362ca7a926903060fb46b1885913fa369414d8fba9247279c21087cb141e18c43bd94f513d6248c4c289fc936719cc332918707ea1c148af499f8c5e53d24c7c517127525be1d289ec8307005c01486150c32060a4a6c7d11b5225343bd8a490c62297ca7a8313070a470c55349598f9625624a6c7d11b5235dc4d948f58472007c014823d081a365c47a415582aa25ba4a1c94d126e184c94e840b080625643bd894291eb08e411e88f485631f2c55541af8a6a06f451c899f056218343aa8823116655a453681af14a236cc4c2c313238506be11c823d082e06bc3c0838086bb1d544c2835d0f96276a1aec239205606f400f80290ef606c44df900d031a0d744e88779208126163aa860b037a007c01483fd1ae61f446d48ab30ef616f43bc8d7d0ee706c46c343a792c200a400b817b074e267c3e889b2874f08e400f8029074e28e44dd83db275a0ff440f8821231e21fc3b98a35036206246d99289200e08742128a4d0566477c51247738ef636aa1d3c7550cca19dc29a8763003e00a44c281b1201a0e9c0c4877313850e9e528838b074e40e24c2c77b12d336a453d87c714ed25864b5895d12e61d543b987cb12de1dec4c7472182a2054c4cc4377846e0ddc0a98721011624ea390cf491e8e3d0c2428f4d0f3e1e647a2832b1ea50dde4a0899901161c82158c99f040e29a20aac3771b5a05544b08a39056246dc3d68daa85630ac40aa8dad12c228e420f8daa856336b40aa896b1b6200a400f82b092c336b40aa896b1b6200a41bb823b003e08f472483d308220ac60d889bb0312410a0aac99502aa053c01480171b5a05ec6d8901282ab0ddc6db897302aa46dc3d687cb131d05566db897307f225741f081f7062636c401480171b5a05ec11c801f1b76263c20f841d036225844b48dbf1302247c4c281931d1a055441687df0562415248fc637123d36fe11c8157124240a4804898506ba1de481d4dbb9b6e1f2c4b94db79b6e104c6da4db786ee46dc3d68db5931e1f1c4c54db39b660e1c1c289729b6725ac1c48a389b6336c41c389649b6336b44f3437783f636b41bb8029002e07ec0bd8965132a279c4f5814f070e37ea1bbc3c303fa0dda6d6c017005208f411b8347068a1d840be43778472007c014823d06ed231e1949213039e231a6d5c7cb149936a63e58a0e86ef0ddc6cbcd9706f10a0e142828320e929065208755152136964ef80bd1329367e4ae80bd12cd366e189948e974f0e14a864773870a1dca58fc0c1017e2e9a581cb1f16061bd458247239b261c8a6cac7bb1f39043618b810d0f5e00142208a2d068d364e00d801101c936460ea93869b1753d43b14d898c1621ca6c1c6310ef216f420dcd7d11a2178c6c1410382064e2a080c41b020208a26c2c3ef0c3253846c29180992b46549b08c949b0f13e42ca4d8590da35546de4d73aad235cc6a7444384e60b8418082db236a110c1514d8389f2163a6c0c631118935f631b87bc9af71864a814d778c3223422a1c60d02ae150a6a9c18b1aa535ce459882e8e3f1c7c38d86789ad700d402f92e1267d359e3e387d118d9348e6918c6a9ac70eec14e830f07de038a4a8c0b512a1357631d85d69ab7) (ReplayFast.packedGroup 6 0x51cc7e782830e2713e486842838d6650da096c94d0e2612040968f7d006a121c24590b3218a51cc34a92cd1f9e408408e879f1efa429c0e58905110e4342096c713129a1ae403682832166010c24190c5025a4a1c8538959108647ec4b0d46512bb1e648694959a55237fc86884ff1fe90a0e4a68da7099a1ae403682e7047e265ca3990cf1f9e0a0c122803b177620d47fa91992552251627f90d08e27253435c806d05ce08fc4ac8f7d025a12fc38990b3132e51cc86782a71f9e0a0c1228b01106a466412f82f3194d1c4e4a689591efa12fc09684670e2625147f790a692b300d44ac8fcf023a4b624acc035129a51cc859868f276e20d44428817244e37ac867827b099a197a4a6d0cb129a432c35c8481091a12147be90b3025a256402580a5292a01bc41a8ff5233237fa4acd0cb1f9e2534240848d090a12247be90b3218a04b402284e7014a364ca0c949b0c3a0fd42a9918092ab00d434187ef106a239c048922705f21b524a6c68324e1252e9998ff4825b1ae4099812d1f9e3fd413f803b1bfe2eec6428843099a42cc8fd8da711b6432a4a2c65720421664a1190d30f32431232bc6b900da245c4218893267e195c1434713a17a1c4c94390c51287165418c8c728e271c4c828494180e60124136493f8d56313c9a888e7204248ac04c933520a124e603b807b063124de0e681c720423554828493582da4ed2499c22b045217846a6492388c2118c27184df0a8a17f2221c5fd0b06191c2e94441806e12449914433865a072c5a2431f802a00440db430180924d3a16dc2bf20c24a446f2400d88660032086c415060255d413982db04ca0c7c0868443079a0f4c1f684412a6a31b43e38d2288831054180957504e60b6c132831f021a110c1e683d307da1102221c415060255d413982db04ca0c7c08680cb03fe0f4c1f682e185c211063e88d390ef6348a170cc6b1ace1dec69c410d882a1ebc180844105c209cc16d8a2d2aea04343d68a8d18a61f1c628431f882a0edc18e831f0196110a086c3f10219026e81a81bf1f2d01a6034809a86db0db405049198b3a33ea47ac63f19fd23ce00294a091cb001463148bd87d623ca1b3c04106cd1eee24587ba9103017c45e4859800a51c2162c0050589212e002940e8fcb017c9544099808e02623e2c5b719f11e462068b4e85d71854175477389824d62393c1db21a9092619782488e430014a14470d8d2e4a9a220c3bd08810ea69b08bf885830ea4160467b94ea4b4a2f9c25b18b517c61eb888086670014199426d800a09b22f4cdc11da5106620192a2847b104c1714183847608f43d6841307a500a64a28973144e007c0148419030629440d887c51426270a232c03b1462489a17bca0b05ee277a20dc0692552434494f90c887f30ff4a578e8c86630e141898330874f15142c04377873a48421a0c14f1b2106be3e48a0e833306642de8421035e0ddc1a08dad076a06643e582e3141d0dde1bb8341033210840d783971b5218b400f802913d21dcc3de437783321de46d44341833216fc3168da90ef2106a0cccda90c6226549d483a706ee1f043b2834129ea06641fc87d113ae2acc6a98aa687f31f444c543419b5218c44ca83a706ee10840d7836d0052007c9d481bb0f5a0fe421081af074619b433281f103de0d04a0487aa87f346dc2f488e486ef10840d7863127520ed41bb83a3046e08f41a2814b270e207c3e8918f14be275c7468ab286ef0ed421081af0c62005c014823d046e36b41bb8791069a53d40be4377884206bc1b686310ce619b43328017003e19dc3de850f0a2e144c27c80a319da0ddc4f9436d8c62173c1fc836d08c90fe600b8029046e173c2e3817d07f111966d68017005208f411b85c70f3a55b2213c34d0f3a0d121fcc7970f1e0d2a1d3ca091b510d76292854285070a0c7e282811f8d0c2e13f8e5c830707f40c1421b830e15d20ccc3fd07f226fa0c1c7ad083e46da06cd51701b2104c50780a10f9228120aac625233d036654780d881c7038c51186f51435044e50f87cf1445038e37e86f71531036606c843107de0faca8f89df0052005c0bd8237132a279c4b2814f20220a0480740d9810646dc1f783eb002e007c014899513ce02ac05083a5073628140bd896513d61f240a78a0f05c606dc500818d2009028628b80d9035e060c3328017003e00a433b815507de05ec05085c70b9a1d8c051846508c61c84071808b126d038e00b802501c600a40bd896b126a25746cf87e5130102860148183002e06bc0aa83ef02f6036433986650cee02843198d8b29ea192c30b92690e1a044c4b5895d1302055c1ae41139246290c4d5814f06b902860d7818301420e6c47a40a181b2005c01281af02aa0fbc0718029030605ec00f823703620284214928112d624d46cf8fc51f760ca47e440a1803e060c0d780d9002e00940aa83ef01c60ed4336823b0142066410d8c3d022613fc78241998052060c00b817b0cca19dc316950329de362c93489fd13ce259433d891882ab03640d78183002e08ec00f8029047a0094a888199061605ec07183a70bce17a41e98411081e06c43e28155084e17c449d4155a50205522f8c0a118790e9ea8c81998306005c01485c703320604a9540d981b2549c18540d9835e0fb4a88866d047619dc11e823701b2066415886170a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc06290cb0016420439880c70fee23bc08c42418aa2520208cd5bf09021b62063c00b2102015c81095c92b7e56cc85e8481218a018499b400b80063fd406290cb204200fc0058119219e031c47491fb292a236c7e7827b00a213b409440c79efa432c27d90bd018e1cc44a241199efa432c01f8737102e47ec4748967018f123454f400ba196002c8fd88e9132e433c39b80c705fa42f2063d0cf21961424120400ba92a236c40b8fcf04f6433c27692928007002c00184b31ef9000e00584810006420406290cb204200fc02d811b0f06530408c87f10fee3f3c86791fb11de1a6c27688db04f6025486886a70e6215aa005c003210203dc84480c52196408401f800b055e0adc86880c7219e49247be811b02310bf634186ab0da5046606290cb00064204810803f102e20f43fb873701ee42243c18e3125fa125482890bd11c64312063c003210203dc84480c52196408401f800b056e434436282af0d061a6c8d68fcf023202bc13f8465099a538c230400b80163df402d811b018e433c8d68fcf12f65304398848d05b74344159c4f92179031e39b881705020bf2005c04b018e3f3c8d6800b219e42f440b91fb11d213e4120c66b21a1031e3418119015e25ec13f84650e6e13349be90ce80171aac34191ad219e1cdcabe8816800740843518003007200cc7e78f7d09662472001c6a300ae03148658e6f00063df406380730016252485e86c500ce4344120848126723a8c44a8fcf11f6564c6dc90ce848347f42888c22818f000c7be86a3018a432c844933310861ff4259899723fa247486784cd1f9e046405780c680071a8c02b80c5219640847378e710236056c0e581bf039a429c82890c50006422499988470fee1bbc240848d124613dc85e400386d2244403e921725ba42f415786a5091a000a0adc15b0482126c85e424182b61204a6687ef2456016c99c415b9a52422408d8e6f1ce252048fe815b217a49cc27290ce82b7146c6d040c5a04239bc738815b1fea0acc84c82db217a127c3eb8f7d0066046c062908901ee420402b897d290201fc29a9051037e04f471887f110224d1ca3740c59ce239bc3eb8f7d0236016c040864d12fa01448408fcf04fe02bc9a480af0066201440387fd23f61fcc0628241029e17d216dc2b32132056c7fa8695204251cc2588fcf007213f484482db1b4e11848fe8f7d0022420444b897721890b6ea398fcf015e04642588695099a139416d90ce89fb51cc7e780af023212c434a80f7210256fc8fe90cf099a0b6e06387fb11f224146dc90d08567056c16d82b2896b511486842db896a3fd427e8f7d28e63f3c34a8e19120a376c36090d1217a0b6c84444fd896a1a5491b85cb02910ace0ad8ff50d2a40847378e71218a0acc7be87d7009612e448290bd21a210e403386b128e639fc09b8fcf2112029401c80af046a01c48288319027a4fea159d0c502b640840e68ff50d2a51cc25889051bb63f3c86890bd0916511a0add02109fa004403b806f00f601e48288f7d217a42240df813d006625bc84082b32132509ca37815b218a24e4245898124720a1a0adc01128de0c8ca13827b2922433c25a92b7290247f4a5c90d30a6a133486886850e56056c977885f10250ace01980591aea431425a92b721a60acc019832d108251cc7e7811d011a1fd490c94a289fb13f4840805710b2431425a94810aa2434c4c79099096a015c9c9879f014e429c0558f7d1082108c5a4498fa922262e3d990ce90b339c473784fd210225f442c90bc9303017c7378e79011e429c08a9449066525f602b849f2562141c28d948090b313f4840897d1efa39bc42c908920420734019805f09164b1a4bec59b00ae12e4053870d29020e8c3b087a489fb408427e908925d64264a3984fb09623f3c85e8897218a25dc7be804b18dd25de13f803f023a07340308e81011a434c3f891fb1c3625ce3cd90a6912f00fc44b8f7d0d824b743cc879f06a2434c8538841299d1cfe2a790d089fb259c07b909905063df402f803f04661a547378e7108721ae4097947309623f3c27f90d112e64bc424590c50f3e429c4bb90cf0d120a1412286e31ad620d446e835106b248ac39f905109fa13d423989230ace0c7c4be845d0b0248524bec45b0b9214824bbc4b109ca51d41b74973839607344acc959214d25be07b909905063df401a8695002201dc03d9051217a35d486284b5259a4adc231902121a614d40df896b827a4d7a443d3b7217921060e881cb218a4b34810428380de04ac9f7412d8502433a07bc0f71efa39c409690bd1cde0a0c85987d721961ab434184f921a21cc44b588411fe90a0e141896b1fe90a0e09690bd01ee3df403a82831f9e0114443811527d9221e02180f71efa0a0c7e7804500ca04b485e84f90266434435992a9108647ec40b86ed219e09ec27580e7015a2782141c065025a42f444394d881ef0a0c8598035025a42f407b894c92ab46e4389428380be04b485e828321961ab44aa92a9266643442848ff492ab00d4421919923f62554a4a881709023f3c8d690ce92d704b44b3c4fb2179253627d8ff485671e7c85340f7856604b485e894d102e433c4b380f72195259e02f86ad092628548cc895481ef04b407b90bc92cb12444acc79f2189253602f8887906a46649548712850704b485e84fb1fea) (ReplayFast.packedGroup 6 0x52ca019c00327221b3c3d08033001a3df400180551cde39c42a987db08c6197401c848d217a51f423f4039800601542a99533219e1f6c0068f7d00be1ab47378e71169600e427384df09c6050c7e78443048a42f441a85d1027e4142019c00d1efa000c00e8033217a01fc82880570072431202bc495038e2d2a01cc0550aa630e43ed817d0672139c27182168067007402f86ad006a000c9c890d30cfe12345a580331fea01dc82881c70ba2431441a94b1187100ce07b9099000639bc73885fb21a200cc57981171f9e13cc273949b0a4218bc93d4033822a04d42b68fcf04f60a1473b90ce801b000c2fc81e3211203dc0a4909880171a8c28a4003806642f402c803920a2015c00690a70006426406290cb2042002c86994971bee3df4844804b026e4e52005c059006642f400690a7001603148659021254215447be9481091a1ad4974908080b300cc85e800d214e002c06290cb2042120425b8f7d00c2031a01cc03900af002c06290cb0d0619fc840824121a500e601990bd001a429c00580c521964084a4b93551ef900ce0058e6f1ce212740199081290247f42a284f710d500ce005849d001a429c0019099018a432c810803f00663df402592a121a600e48288df703824224a6786cb089900e609b9442806700cc00690a7018a432c01c908901be320a01cc00d214e40840e580c52196484c41a8819001612744718da120a2159c02e813d26360652019c00d214e002c0019099018a432c8108e6f0d561ab435390bd2112434424e88f311c6368441982cf210241442b38f7d23ba484c02e81bf027a0d44069400d8006426406290cb001a1aac15090bc801b002c0019099018a432c8108e6f1ce2003484480591efa00e4019908100ae1a8c14b88f304da3a4412a90bd00f201f47e7828f091a3fd48288363022e06fc25a4059809612dc0f4934e8073002c01c879d21a500e60019099001a422400580c52196408407588351032016401c8481091a42f448888c91b424a3c8284059a04203ac8fd88e9018a4fa4865400da04208d40069081025601647be819100a23f3c11290d301d620d441e87f726763fd49db8966844b1e740054191846a0034840812b00b23df4005819121a61a7c2a884af08c5064602f9021001603ac41a84af044a221a02cd021007e002c0019099009612dc950936303d24d540538b9113ea434c7fa905100b23f3c07580af032104ae00690810016000c84c80df007300e47be40df89020314865825b00be123485e822500a213e47e780df106a4664095825e81bf002c81080eb048a434c06f90ce844b002c00190991cde39c4ae190cf044a09ec1428fcf123a139c09a865d29365064270854d0b0611fa112c0c52196408401f825b11b620d48cc825f09f204ae27d8b3a801b002c0019099018a432c7378e71001a1204a40854d0a8a00e47be848d217a31c4a3f40398902111a006c0032132015c35182551cde095c1998e911f9e4fc4869800b018a432c810800d1efa12dc223400d8cfe017c01c86d704c2239c477835123321fdc12f809301224cec15781bd037e04547fa9051044a0b52005c0032132031486590211cde43140058f7d092a003485e812b214e0a8415a908100ae4fc447990d3211219fc9a242b5818a432c0019099001a42f415090c500163df424a90210d060ad49a29088856b0314865800b1efa003485e812b214e408486281cd092a24440f6849b16950a8635686a72112434404093148257003485e80c5219643140058f7d092a000c84c9021025642046419207118e4224353835121a20b3c8ee412b818a432c862800b1efa003485e8495204239bc47990890d5a38743fb88ef255e5724867400da04243140058f7d018a432c24a8061001a429c063d33d0d69003606290cb204243140058f7d039a00cc006908100ae4fc4869867f248500360e68a28801743140059081018e42f406290cb0d5600343419021240e429c95580c521961aac025933520a212cc9b440c7a18a002c8409021018a432c0019099009600342508e6f1ce2031c8538329240e311c35287a70ebe165a063c075014a04c47e7812b1fea02bc0538683007e08cc9b49051027a018c4fa839d0fb2232447494b3211100360258003213203148658481091242f403a8c86801743140019099018a432c00584890019002e86280032132002c006c3ad2179002e06290cb0d561a8c00190991d223f3c0259021096604dc6378c23014a3fd48448071046a3ffc8284003818e002c840805700063fd400684b718dd003606384b30019046692c9088801b0314063800b21021a8c02b948123fa0464006922504ad04660059081290214d415b90bd018a432c862848900063fd4063806f0d46015c2a490d30cfe1e9c9b48257014e414419181bd0ca9031e0018ff512ce3df406290cb091a031c844805f204200cc005908102320a8486787371cfa0bf493942a1a04200cc02b80c5219656cc9c190c48233031486580031fea002c84090210066031c844811921a21a8c33e90cf09ca4ca208cc6ad00be015c15a91b9067e19f47e790cf09da0a8409440c7818a432c81080330016420406390cf0cfa1cdc08c90d10d4e0adc85e848d24e6018436a82fd823a23bc7e787f7296a4cdc86242b78006253208cc0030a9e3fd2063c0031fea)) (q (ReplayFast.packedGroup 6 0x1b049658415285e0dec25f8047047201cc36092cb063a00b41e391f1082a39bc3b990c5000242cc7389395014e000c85e938f115a322c07e400388ce120c2ca8c72800300047be800d21961a540018e7f2111000e001800d21964b3486280011efa12e400590bd04b601b435c856520a20c6401990990506057c59d814903c611cc853889b06b20862019c00b0006003486592cd218a00047be84b90aca0c642ca905101ee4204a3585f3214d00360008f7d09660032018d27f2179002e0008f7d1cde39c43eb84a1001a432a000ce6f1ce20004865800b210200cc8288031217a01fc4be403180060004865800b210251ac8538e6f00aa00cc82882c5211204fc96690c503a208dc738848b00763fd403b8d5500323f3c05b8031010e536c3f7856723324b441a881bb044e49ec25894808077002c8408001219639bc0018055006641441629089259a431424585fb21a21aec70c40338006000486592cd218a002c840946b214e0744042818703e200cc2ca831916a100ce001800121964b34005908128d602140c381f1218a429c0e8869500aa39bc738849f12fa1934283939108c6007484490d30a6a194c1918d9d230e05ea005c0012196002c6ed90bc8017000c00090cb259a4314245806108ce00d400590510632071c86b400b80664224001800121964b3486292cf214e002c86984b1272100ce001800121964b34862848b006600d434a80551cde39c46ba86b920a251cc258846f09be3f3c23190cf24f61a2412282851ce620d46b5856d037a46641a88115022e37947fa82af044e0b52019c0030002432c34a805509621182005c68d006a39d419594a48003000c00684810002422401d90bd0d56002c47e90d3095e431401990811452246c0e881c711ce429c828922b00fa0da44ff921c8067000c005800d095e43140009089007642f435584810d4600cc28a949300fa429c29a842d20a1002e0068481000612bc27384e5218a3f3c867800b210239cc0de81c700ae4142005c4e309ce0034257845708aa00048448085000601540198515003a01f40f891a302f90006006848100061ab4000800b0fe21fbc8fd922b00b21154257849b09ce139486290bd1f9e433c99a824520a21c9c840405980161fdc477800d0902000c47e90d30cfe52ca005c05f001a1204001800b210200d404981bd095e126c86290bd038e414402b88fd2176434a02bc13f00aa115427384e3234646ea005c0010016000a000c00d0902429c0008c832132420402c80571f9e0a646ce84e7026a524c6e080e880b31ab4006848100061fbc3fb919911de4bd49d7905121a604fc47e8259230e400a02bc031090239e402b4001801a1204853800300023f3c02c90890d5a320c44090810fee527c044405980620034240803b217a0184a609081006601e403e8ff520a207140ad4001801a120400180590076000202cd0a72112320c8408237293e564c86990cf0cfe1cdc034809d20a235547fa4001a17a429c11c805d21a200342a78ff50236000402bc4af218900ce02b9099007642f43558239001a120400186a30a2a429c0198fcf0062047491e4033a17a1aac00684810066414402c90c509ce10b429a94928067000c02a813f1aaa00b47fa811b000243142a981dd0066524a000d0bd0d560034240800303a2000427387f711fa022647793af21a50176355800d0902000c02c90c503a2022447388ef24561fdc99a92e3010e414401c8ff480af015c98a90d080af00ec85e86ab04720034240800300aa39bc02c90c500ae429c136908100ba3f3c0629051038e4cd491c8bbc818b08e40018055027e373c1b49217055e041c23e8ff480bb0164862800d0902000c27388fd21a6246c51488e7126e48ac9718ff480b312bc00640578006074451490810d463a44acf8fcf219e00c4829403b8936003201ccd551f9d003600180552722434c33f800d00723df401d9081006a51948fd88e900ae54cc867866b21a2016493f82b280b3123415940578076420400680032722434c01c8f7d006a51948fd88e91076243419585350aa62f4424a90c48077000c9c8800d07061b3ca4085530f4d00e601c800300aa01cc01d90810d46520412b8171014d00ee02b90c500720034001939121a619fc7378e7100b2155c01d91fb11d2246c61690bc8077000c9c890d306565194121803b1f9e38ec8d6812d21310166001939121a6003419580390cfe0154a9990cf00b209141218fcf050238ec84c405980060154a9990cf00ae43149c890d323f623a448d866b05b5015e01c9359000500e6001939121a6003433f908900ae154ca40908100b201a464190511efa076401c40598006015c2a9948121024224006939121a601647be848d006a42f4a328c41106a41448cc92f480b3422400180570aa6520484080f721320154a9990cf001a079401c905125ea210c8fd82451f9e04c4054403980aa118c332813f00e200e40164057801a0e0c367800327221e9a006c003214e00340059080801b0034853403980aa1f6c019c70b237500360199089001a3df4001939121a6015401c80570aa654cc4c5405780060154862805720a224446e78fdf00fa0da432e921d08c618e42a58eb2807306f4514839d119242f2019c00d1efa00d4001939121a619fc02f8033037a079c86284952532) (ReplayFast.packedGroup 6 0x48598003211200e40279021039a017c220800a809f013c01c800d214e000c8448001216651ac840879b21a6014c29b90cf1c0e1a4413d91bc80a703dc84c800121661a3c2cd805f006e39bc73890d30a6e375c2208e07110a223c0de81c704f60a148cc87f90fce41447e78803048e04fc0268115064605ec0c08309041a083c15782d30592156c12e83d30a560d440a0404fa1a2013c86786e3000242cc343800321121acc01c800d214e017c01b8235086e39b4029946b2102015c86985371bae11047038885111e071c8cc88dd0fce097c99f8743048e0af41ef88631b35015e006897280a7000c8448039000242cc02790cf0d0e408402f8c5c809f434401c800d214e000c844805f000242cc027908128d6408462e93370d161fbc8699199067a1f941299098809f000c84490d10d6600e400690a700be000485980371cde39c407b868f21323174810804f1f9e390c7fa84fb058e04bc85e8d7520a2076c029827b283a489a029c07706120c3c15782d10852097c1e9884706ca2264144404f853e0134a28813509d60c24094840f1e02039a01cc959001b000c844805f000242cc01b8039001a211c3fb88991cf2024c86281c520a212a402e40398072420400090b30902121c85e86bf04cd003600690bd0006422402f804f09f2015a027c967001b00e484082370006422402f8001216600dc4708de525a241441578351009e226c3fc8e79001a024c04890c5204206f408a8053027e016408782d480b300e484080032112017c02b84bb2971013e00181188073000c844805f000242cc01b868f0072013c3f887ef23a647ec91586ed048e5194192832700b213ec02ed25921790166869869304f600048598deb099a1dbc9159199000642243478235086e39b47fa8057012a433c13e86f309f242f435c8de5050e237415d852510f21d1202bd08921a22ceca2b404f8006422400090b3007200dc73c8563218a414425490bd00064224a0e89608073000c844805f000242cc01b8487092242f486284a909f641443cc835921a6519441a919904ba13e459d400d890e1ad2001c6c1000242cc001902100723df4027908100b242649758ff500b6003485383210902121c24886e1217a431434994030102434c9278432801b013c840805700723df40019021259e00343cf879b20a2222c86290d3027a205450b4059809e420402c80391efa000485980032042046c7fa84fb217a121c03083210b32002c853404f80b200e47be8e6f00ba426408e811b1f9e3fd402780791095017602c80391efa4bac1ec8ff5022e3f3a02cc05700723df400090b30006408402086c100b24bac7fa805b011a1fc43fa91d323f647b400690a703ea420413384810976129486290bd0a721f34a22905125b6434202cc05700723df400090b300064084020909900b23fd402e888f0ff2533202ed09900b2015c01c8f7d000640843608001216601748678d79001a120425d90a703e60b6456690812b2604e202ec0391efa01647fa805b00ae000c8108001216639bc34394ad218a1e6486983671ba63a04268848721023f3c85e804f0102212a02cc05700723df400090b30006408402086c11dee13ec1a890bd090e018404787f10fea474c90c805700723df40069319214d015e01c8f7d000640840e581bf214e4b3c8284039800640843608e6f0e424b2c84080391f9e015c7fa80012166010425f8d79219e1344142805d2132568402c8801217a23dc27c890321a1017625f800121660524a04839d0d26429c86983290a7a1ed202cc285000242cc26880411c5656842418801218a20f43cc824921a5015e01c8fcf000242cc737872121021a3c360800320424bac2a7909921a212fc27d8d79217a433c26881791206120c47b90c5111a1e641b390d2807714f49af403980e600ce25f92468007000c3608001216600ec7be80370066120425d84a5218a42f418c8061259e01f485392dd03a20d4404987ef0fea48ac90c838f0846426497592bf1fea4b8c86840338d8200cc862879921a635e44c5403380763df400090b30006159c6d090bd090e1b046bc90cf047239bc18c92cf00fa3f8c85388e5006607448408ff51ce600e201dc0030ace1dcc25f938f218a159418c4003800600ec7be84bf0bf100ee00090b3259e4144006888b23da1e7c3cd90c521a612440e385370b65003600090b30f3e1e6c8628dd721a5002e3cd90d2800700347fa800b00063df485386c1006608bc7f18269217a41440e280012166121c6398377169500ce3608d79219e429c00090b31cde39c401990bd0102494c6d088c909f22394278841521a2420401d8491218a12a487087990afa151ca1783b7078e0c7486994c906563f3c1558928807735e4867872b18ed00ce3608d79219e00048598037090e00cc84c82cf04ce4344370908125c61a4c449873d21a500ce00090b3090e00dc3c187f10fde47ec91587ff25c64204a5c90d0801b002c0018f7d0d8200048598e6f00f24bac2a788e52132434484084fb1af242f4867848700c21ac43ff922d08e1002e00584a52179002e0018f7d00c212048538001216612ec862846d1126226c8e987f91bae39d4869949f2101000e11c8073008e47c415780030aca04fc04c8481095a00b408a80fb217a02b47fa806725f611b2001c07323e2))) (q (q (ReplayFast.packedGroup 6 0x1a04398800c801f000c86580012166001c2498f7d090a42f427c90d100ea123c86284810d0207a40a48a8721323f3c39894eb21020036a1f827f1072216cac4894c800f00347be80012166000c8658681000e1fbc3fb922b11de1b240194007801a3df4003800321960004859800f094613ec23a8477218a3fd402d8e651f5e40840de81c726f64142007c001216600347be80030076432a006c0070006432c00686ab094e42f2006c00f21320004859800321961a0400680390e62434427c8037006100e600680012166000c86586810daa00de00090b30006432c34088e923a6114429a88e72456001c25e84a7218a42f41e88e03266a434c810905103b2245c09f91f321010036003800321960004859803d1f9e12f425381330019003e00190cb000242cc00384bd026e129c006d0c5127e42f2003c0390006432c02090bd000e433c27c800f21a1001e0278fcf0006432c00090b3000e3df401b88e923a603d426688ef0fee010485e93bf0019013e0038f7d11de1fdc02090bd26762532020c0012166001c7be80031e4a432a01dcf25217900e600090b30006432c340927f00671b5c00490bc801b13ec84c87831fe9002600190cb0d4e1c4a003c03300124224039930f2042003484c8007217a000c86580012166313c47491d31ba6434c3ce94bd214d00ce86280032196001c85e86ab000242cc4a1856526a24082006c007217a00348628003219600048598137127d003600190cb0012422400390bd001a42043558073261e40842239207214d003609b8c22800f00248448da10066161c03988c9045e0034840804918460c040038105021a0e54128400d806600248448073261e408411788c91b42161c006909900723f3c0228007214e50bca3140398006432ca4487128067003484c90c5006600248448da10ace494c0398239000242cc00190cb0d0239bc73888c9045e0d4420a80a7014a06944568395020a41442c98ff500c614c465e802d2042322c08540338006432c00090b3008a011c0248fcf2042420429c830a801b00248448da10ace1b2c929807304720004859800321961a0471d826b119208bc7fa83510216002c862800d2042220c44787e7006601248409213214e24448288063197900ce0398239269e00b40d2831d2ab100360238565005a050c2c9400b9c7608bc08582cb055e23241a886cb04d63fd46d0856700e608e400190cb26b2161c8109051027a018c00590a721c2070418e8195005a206c02491fb24264202005ce3b1f9e02bc00090b3007a10dc7378941257a420408a82330fb9002600590810012433cac09099001a42f4019932b1fe900ce00490cf0006432c00090b30d02002c84095812132003485e8f091289003600590810012433cac09099009200346378ff4801b0004859800321961a0403289548013000c86586ad000242cc340800d0daa23a48e980091f9e00cc49690bc80670004859800321961ab434093b9001b002c84080490006432c00090b30e6e42641d68137029242f4052800d23a600247e78299283246a49f58250801b01b444993388017000c865800d11d2002a006c0012166010c00190cb23a647ec07a88db099a09ec006865f219d003600190cb000242cc340804323f6091c46d91d30ede03d407b90990d5a08d404284370df6134437c87530a4e0c543a28137101e048c58d400b80024f9c8594003800642240058f7d0066420407b9099001a408401c81e300a6052201cc00d204200cc840803900163df40019089000242cc8538041218a00ec25690bd124a195c828403b80064224853800d204200e40058f7d0aca00ea020c0032112429c0058f7d001a4084023803909824a5401dc6db20a1003600190890066420401c800b1efa0004859803b214e07d4a118835218a48ac260800d00b900ee00190890066420401c800b1efa0004859879f218a01ac442922b007612b402e403b807200cc840800121661e7c862853902961e6c8698561065e339c1d08d090fa234b2019c033218a1e7c0058f7d00664314a1d90510076408409e80012166010401c90a7038211ac4ae403b80163df401990c528764144260803900064224a3586db214d00ce0058f7d007642f4a6982370072000c84480012166166c019902128d6527c02790d30ace16543458537050e01c409f80991126032c8e9805680670004859853900b21aec86880032112002c7be803b217a1ae402480392802414403884bf18de00cc0528ff516763f3c08a88ea80b3014c13340579aae3f3a029c00b097e3df2027d0a7000642240058f7d007642f435c94d30e1a0fc401c8001216639c4a4f90d30a6e10b482880f31b964dbc74a403b8d2e1afc25686e08073000485984810072431424190bd0d7e00ec13390808077002c7be8001216600e48628483217a24b47e784810d7e35e486784d10006422407b8285213204dca0493f50d26011c86982dd20420cbc3da40398f3e00e484084810006002c7be804918de1a5c4828b3b2112429ca1d905106b20df4a698c3505be3fa41b9814918aa173c21a40398f3e429c240800b1efa000c8448001216608fc07b90990f3205240a690d30696172c810832b260d003600090b30086002c7be807509524c3c3cc90512042434c0e0813d0075002e00090b3001a429c4b2800d214e) (ReplayFast.packedGroup 6 0x4b409c889f030e064c457849914a61504042839d24f904f607180b912ea04a40638a6f0a2629942cf8439027a07e44e2811d0b9e3bd209ec0e3027a28244e2413d8252182c06380e314de144c532859f0c5203dc0c9877b14a502e607180c714de02e44d081290a2629942cf80f4827310f421d862710e902e609480c701c629bc2898a650b3e10dc21e813d017222ec458812f8c16150205cc0c701c629bc09c8a7d0c4e04a42898a650b3e10f421c80b90aea27140c3818d0c6604ba09cc13d0252031c0718a6f0a2629942cf8437087a10e409c89c52576061c3058541115e22e42bc8765187504f630c812901c6052c0a98e85147504e609480c701c6034c537412981c604f44cf81288263143c54e410d887a10e4086412982622ab409c89ad09ba18c40fb80c7154204a42e7864b0c2e2aa45498159022504a64c180c70a262a140948131155a04e44d6861309ba07dc550877b14b2063407b81598c52273c0a6c4ff1b7904e609883ef02722ab46c08413150235da0a0c6470c324e640fd87ad09ba13cc2a3413d933e29aa082c0c70a26062c110882f0fd202e42cd8849020904e630c85c72a3104de06386270c5626bc03689d28263267c3e38aa8825f2a8c529412d8c4e03da095c60909aa00842a040df886e10ec05f861109a9031e2de80c701c629e43e380de822710dc21e843b0c1e04b206fc0e3018e29f406380e311a217fc30c86171342299c09b812e818f18b442480c7047a145c4ad87c70255031e11e8131099a144c21b843b01be3664a7780c70dd6045421b8439134626b44af808b0b5a044a06fc4cd027a031c09c8141136a10dc21e843b03ee02fc06f41418c56276209ec4cd018e1f1c09cc9b7026f10dc21d86ea826318b43258617026208f454e41318c5a192c30b87c7153504be28b8946825b1bd4a7e40f7887a10e407b411da60a142465540078c5a001a082c9af0b4e268a071c7d101c6143c54d40e3820a04746bb87d1136a038c095c51712ad04a609485ad0b4e2a82094c9830b3e261a091c7db29364f1a089cf732156044c85a4105820a04763e587d115890436053949c820b04342cd87d10b9e171c082410d8c3218c43d685bd0b361f4455a93a90b9e263408689d901da107c27983a8820b04144da411b88be11740089262823350cc2a04105931a04145544113809601d4051410f886e10f421d86090b3e134c010853e821b18a405c8d25262d042e0c685f0820f00248c04105886e10f407ec60d02a21b449d640fb8bc6164207bc0a7117615d207ac613086e10f40a886d11b1903ce410939e81c710dc21d923b0c221b9a06fd46d09a9034e31481f9087a10ec2d08d8901a5036621e84390ed215ea069c8bb0171032e3bc91d0818f184c30789a6818b541446640b9887a10e40c58574816f18e4a9040ad98fa30bc37c8c8e814f10ec21e8872814301ac9e080b8813b01347f8817c813318cc02f822c812b139464b40938c7a131c30f804101260f141de822d00324602049c1fb10ee17f2048c3f5042d023e13982e4811b02340478b3102ae2dca047c14f02a62ee2046cbad16ce054467340899ace348a043c6bd02da5022040c32f24aa091a004c0091aa901e6004871e80e7002464a406d80123612035c0090fc50066004801880d300241b5406780120f9a031c0090e990186004905880bf00240d3405d801233aa02dc0090f090166004871c80af002464f405380122ba2027c00919350106004810e807b00243ba403b801206a201cc00902dd00de0048678805b002401640338422084c1da80318bc208b2014c53b007e25aa00bc83701d50026004823b046e00a450287d313da03641f682a50de2020c0c18016805300243398665141600a44f681991366277c17b87071d5500a600480d9109e0a6a012c3d707f10026004851100520024339866d0cca19dc28b8025060a00c40718e61030606bc56087c715750096339866d0cca19dc012403180120c0c18283ef022626544f18a0b06be27e2014c0090ce619942888704804b00947f28a70804b1f4c3e78a76803f06241c48fea802f06bc50240098012282a007c78f068d00361f69524801716042fe40098016002400b823b003e00943e887cf12d225443d680a107e2477c006956100522e12006c0a107e20ac41b6831080170c3c004c00907d61f3c0508950801324ec3e387cf016a00242178413141d00261d080a0800f14a42db859280071f2c59340018006432c00090b3000e124c7be8485217a13e486880090d02002c84083ad21321cc4478800321960004859800709263df424290bd001642041d690990092003c27c8075091e4314240800d0b0e414420d90890d96308c27d92cb045e029c1ca810d27f9003600190cb000242cc0038485217a12046d0908909f6252a005c00f214e001c24080012166000c8658485217a002424790c509263df421b8e6f1ce208cc021803103c207948289021027a484c19488351076466440a943902b242241018da1001613ec27890991fea160c00680631f9e1f54022813309d202b40724031801e429c0038481000242cc00190cb090a42f400484931efa01d424790c5150e3f3c0069099001604dc84493030146408400a9213106a4664a1c90510b0e13ec97b400d8006432c00090b3000e121485e84f921a2)) (q (ReplayFast.packedGroup 6 0x67c03480f981f200b2086c62301b307e43e98118819f00840868623019e07e421d843d0c0a27da067c0d91b5e0434067812b8fa62712067c16b042a037406740d9821a036409589cf01ba1f4c0278a6a8257043406c862327d603743e98437087204ac06287551c96395c7288e690d3e52aa095ca3b137a013e208804e81b304340fc86230c3e181407b819327d61f4c08c83ef29be4e6452c814b01b1046653580c51475043604280c7818e254a067d2f9076e033c0b0805d005a0ed42e5921b0451010630f80850c4e18a456189d5260a131c06e88f50081031621b843d0876182c3aa80c481b310dc21e843b0c020462010c021010a26243e7898c80d303fcab94021821a062c0108993031a267420b92968043034c08680210316063403487d3030e2714529841727e501ee01889ce80d3061c0c58437087203642088229257608b42f09399023a01a403d90a90aa642d208ec7c91559043e3e4895a821b034c08e810d021e036407187c914210476069810f023904a61608360823b1f4c31184370872271430287c901ee29f47288e4b1cae127408e41138dfa136a039c63f00e50436087810d0fa62682086c9930c0a1f244db863f087210f43118575118621a495988c5133a1d9408683af1b3622f44cd410f8c4607e430280f681a7021450340c7810a02d205cc60f152d02862f680a080e70fbc20880728043021406980b9022626c44ea810f004204a44a94021810a04ac54b860b004217842f380c7148e359437e87cb1442132c53940c78a6a524c21b843d07e605cc93380c7115e15040a5834d04220efc1e380c926c22e12063c567018e04e2010c60b010a10dc21e843b1b8a288437e8d65148e0fcc7428217029602ec2a0802109b504ae042812912a647343e58a728253182c29a8567010a10dc21e80c704f204e452388af02a61502087c10f0ace14d40428437087242ac8548f6f0956174a087c0b90c1614d42b380c70c4e10dc21e813901ee22bc08741138f9202e2087c1bf0a81031e04284370872395c72880c71c9500c620880312731038e45e82b88173034c05c80df810a26c43e789b48173284405c808513aa03663e789d8818f12742e940b98c1610dc21e843918761d9405c87cf0fa62afc45d88b10a82054c53c88bd149502e60428abd01721f4415c8a728173021413c83b112a5029e0c392ba810b02e40638085014e037c55c89af01b23604209811281bf037c0538085017204a407189b70c32472c9cc80bb029604c421b843d087604aa071c0b91b02104c071810f02271e5ca9d410f8172037c6c08765014e04a42898437087a10e421d89a30c16143c4d389b50dea134c08788a511521d5445c88a11166266c2bc84990a8255740df895e81c702e406f84391fe642d206fc0a7010a04a4289859b01b2167c5458d77134503660538085018e2ae46bb89ae814f029c0638a02814f0214053862901b2037c08980e303162642071c0b9010a029c06c80df0c52044c0c98a63081a061c094860d03ee0e64a6f83b701c60dea089c1290c1a07dc07b40df8c5204a430681f70172038c6c040d9817204a4289859f0b422a2c4bc955d0ef628fc4908a54814f021405c8513014e2a2c07a89c6814f04a43068085017210dc21e84390876167c05380d913ba36043b2850f1396276437a84d3021e22943aa88b9137a15e4aae818d12c5036604280b90252104408980d90a1e0a4caa88a9d12b6293c05f80df29da53da089c0b901eb04146de40a78252167c04280b9014e36f407a8a63020b13fc26e40f5810a544c95980d9825203d44c840a7810a27743bd89c0810b02e40948437087a04dc313810503ee183409c88af010a029c2cf812d021a150429f81870ed2052c0ab875110da27041a489bc814f189c05388bb017204a428989c710da061c09680d90b422954a898978810b04dc3138129020a18340fb80a7105a04e440f80b90a26102c6a7808512f23a341038a552a7a28fa042c105081604dc31381290c1a07dc053882d1a9e04e4457889d040602e421b843d0872167c24c812d021a1504042818703261d940a5813d074a07aa082c50f020a04dc31380b90252144c0898a7f134e167c30c806d02b2272c069897e8227041409b8627017204a42898437087a044c0fc815b114a22a445c88b302be18640369399138e052c2cf854082bf02e40948513087a10e44d189930b3e086c436415b817210dc21d84d309aa1bd40ad4113820a04dc31380b9086e10ec09c8113114a13540adc0bb239626d2082c1370c4e02e409485ff0c1218bc287864b134e01b44e5840b020a173c4bf4137817204a4063815b135e04dc0b7860902bd05be06380b900da274c0fc91cb017610dc21e843b119622ac26a815f8a1e2a520adc15b03ee031c2878a9502262ad20adc0c707d204a430680b90c56274c14988bd0a1e253c5228a95017e055ca7880de82b302e40948437087a10e49cc83ef0296537c2a088af117204e42b981f90ed2270209ec0b90252257c4b88157158e25b2071c765021902e606380e314de04f453e8627017225d40ac89c52a26294c3b481290a2629942cf843d087215cc3f4892f035622fc4518437092e1cbc53c415983f2031c0718a6f027a29f431380b912ea04a42898a650b3e10dc21e84390876143c533860910e6) (ReplayFast.packedGroup 6 0x1eb43198619075213d498240b381662d42068c0bf01a502ce06880b318cd03569ae81b2816702e428780b31732035406f91df0201037e6478af923be4e7c41288ab103e463c05f86130dea1f1c0848c1b0bb64214681839b1fd2197c97640d581722be43198dbd10da22f4a7a950101fe02fc05e8ca881672be45cc80b901ea02cc08080bf01aa037c3e380f319b102ce63e8af9273e2094455881f10c2463c05f8d810eca18c49d484130c2602cc086810317d230641af8be4821b0c2436640b39b021d9431893a915f202cc5ed81038206176c0848cef08323402084c6f509b1040e8cf9085198103d657c8b99017218cc6de886d117a53d407f80bf01ea040207fc17f01fe197c0748fcd1f76053c5e940ff87da544418f926501fd040669d87c71a7903fe0bf851f1f7503d607a80b881e73b943e3882d01e634ea07cc151269503de3e38d2081af460c10440d181a2319c05c850f0172035c20780b929fe472c02686192a025464a9d91db01b3171c55b40d795f2144c04991cb0176035406f87c701ae336404580f101b1037e6a58cdb1a7a0bcc06ec60f0dea034a06ccee129ba047a06bc7c71a61035660d87c71831034e07881211012202c8c788a72a12467a068c0b900da347c3e38a091a41033e3098e208193496c16140c799de06b45e340c58fa6319a05ccc8d016f1f3c64740b387da0eca058c7c9014f1f3c6a540a18f9e306204cc6190b9e2342049d4ff0c3207ec3d6863109ba36046bb84f30282552c2fe4085958e4c2c3c8407b8c3253848c0804d082e0264058937680e720b441787df10ca535a034c83f2109017617f83a1085500ce34f845c804300840198a1080a71d841a4402181a61f3c010404f8c76357402989350f810086034804f01a629e411e8ab50c4601cc3b2805d13b2029c010405d81a6188c21e843900b901ce027878d14f101a69d58a608043008430981f7087a10e421d83908043034c01080de80bb064c7468d250af5010623d8590804300843e4804100ba01a403985ab0b4a2ab411e8aa080e726444c1823d0b3a261a034c05d00d21f4c4ba40698b56040202ec6050fa61f3c3218a7907de54444c6859b087a10ec2d785a500ba01cc11e89d300d2296a039c43d08762774531806983f2177c842405d80e62a2c0348ab880831f243e98041141a0172034c6391b8214a430e81fb00d2214c8c0855d04261d741da83bd08b2345c11680b3007501a631c852902ca05d40348e7b007600b423c80b680d318e4294861d03f608ac8ca8d5100760f1499840518212024a010c02100671f24069402180420214019804f00a22ac411e8a7280a301443e78ab480a308f402e404f8fa202143e98abc80831f3c5624033958a02143e78ac28043037c01080410066013c02887d300bb1f3c53c4051809e021453987d11579013e02780a1010a10dc21d8c4d0176014454b84d5010a36bc5528437087a22a4459853f0ea21d547128a4680a3013c6268daf01420174050807b0c4610f421d805100d2272a028d3990bc2313421b8439006210448ca9361030e065c05880f7005a014427d8eda80f7188c62680bb086e10f421c843b09aa229445488b910ea22cc48c81f90a7e061c3a88755006238944de405d8c4602ec21b843d087210ec54984d5114a22e443a857503f2061c03d404f809e0214063816b02d2052c050862301b2040421b843d0872150445788b9157e1d943e987c9138a30ec53e404f809e02144a98a0d021d013e04280b5014210f421d8623009e0174034c1f913ed01763e4810c809f059c0274033808200840198daf23ce085497c83b7076a0344064805d00d202860428605017101a605d8085086e10f421d8069152e275451081f90c521bf443a88a509b501a605d843d0876188c07f81f90fa621d445280ce80bb058407c805d045100ce0108041018a00cc2ff85d50bb218148d280a0806700cc0ae8167029610dc21e843b01ae150445788b5116e22e445587ed00d202ec06a80dd1396044c4dc40dd81aa032405d808501f2017458c80ff019e037454b406982d205740b3814b010a04644ea8a4700d2040c3aa8a5d03b60cc42968a72823305740b384391232061c08187d30f922714086ca0d13b9040e07c893281af021455289cf01f24c1408e4033810a00cc55289cf01ae3134080c7d314d5035e06880c901ae03fa019c08500662a5c4ea810101a2032406e80d714e504060428437087a553c1088a4707ea1d54510853f124e372206ec085086e10ec05d80d10192035402e8a2102021bf451984db10a20a2a019c0dd0c4610f421c80ff2a9e040c45d8575030e00cc0954103886e10f4458853f0eaa1f4c51d40ff81a20324095805d0205037621b843d087210ec9cc8c4d0bc202ec06880c901aa035c4dc89cb0dfa136c45288b9157e1f243b288c513b9035e02e8030818b0084020862903f2021421b843d087603148d281692a9e35b42ff80bb01a221d44528909019e1f4c5108113152d033e21b843b1432044c53340c58c5207e4050860501b203dc1f78193019e0314a888a36819f0fbca6f8a588143021455280c5148d010601080850c3e033c6b491cd01ae469448a80dd02ba028407f89d500822a9452381f9018903fe086812a8143085c1da80f9045235440ce80a100b903e607f80f880d3)))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c2d286030c4619149d581ac818f016c05085a50c46180ca4c8663018e52fc3e781da818f1694301818b182e100c0d040a18826028406381b90f9e06ea0dcc81f231e4eac0dc40c78142003418294990d9a06e496b80c68373189484281b8818f1f3c06341d5829e075210dc3eb2a2108663e48bcc842b23042ee8576842706340c58bf2841f06343b491b0841b1da46a9420b8f2e41220f5c755299507960c68387068107860c6818b15c9077614789f083b72e347108bf083772f1c6f88cb283731f3c68041b18b1a161c3d041af8dfa2f9a0d6c8d7231e421462f41718f921f3c66f405b82e2016a0d4c1f7104e55ba0d3cadf1be22c120cfcbe71be22e320cecb1f15c2030c58341098c1e0422048c3e10121009e013800c82bf1854679415d837a147a083c6af0e29018e3e78cca80b71f4c02d860502be067406882e307ee2c2c3bc87890c6e06840c48c170b362f3c38d81070a52247c0ae80630b1e47a40cf87a0820f1f3c08341a18f9e317a0cfcddb0ac100ee01d822c833b1f3c5b741998dea32da0cbc083032e0f3208bcffb1f16045c7e841978de24ad201cc03903e506565ce939f1901064602580470ab9060e03880752a4105ee3d98f7a82f351ec154402782e2009a0bac77d02da1b820b9c04b278505c611e816f8f9e112a0b5c1c51e8105a60dc8f411eda073c7b941678cba4f320b2c66102c319a43704159a8be165209ec40f04e60fb4444810f0d861c1209bc1ff23e904863a3886e821f0aa434e82a281971d24a2c40918626053ca5b4027804e1f4c3e78b1280b71f4c0ac402780b61f4c0ac87ad13d2559417183c30242146c302802680b71f4c02d85b902b255943bc82e316160efc1da83c124c201e43ae87a10d221a5c18682a480b71f4c0ac80cb0e9e1f4c68991df13d21de41718b0b077e01e409b9201145e0e8c741809100b5032e0af87d31a260564013cb0b0e360b8c3bc91df0f1218d409b8a2f08ea1704741852f0196043c298813d004e4d5a0acc7c902b104de3e78d1b180604dc2d486251055057e3e987c913d205663e78d26826f332c0aa8c02820f346c2d58b6e80b71de43a7805b0b82032c29887791d06056409b81b11b2601c4083412d87e2092a090c6350e9e1de46be87c107820efc1f88bcf00f200dc1268121025a462a02dc317072e480402d415d8a52163c03f92a482b70bec1778c3e82b31de4982841f2aca3a0c0d0813682af1d8c3d040278b86009c9c241418282055c242890a82af42dc2498f70828342a4856848d1edd04f63d0950f098504e61c28984826f0b5427f8eae82635204a9982aa820f0c3461e40f787ea4602048c77907ea17048e885e30a1a024407b81070b8218dc23a852f0ef2215c32094210e3601e4087875f0f4104b63d6829d083a0c32094c5e3285900de3818701006d04861e0824d061a0a8a08cc3ff08121012087c6dd0dbe00da02cc0cd00b103de1fa85e30a6202448c080db030103d603a93888147028ca21806f0455037e3e487cf184103463e78c02815b1f243e78b86814f0074008818080b3036c016402b8ee2016200fc74b028e14ca006c00d05ce007ca8f800d15f200ac633400d81be034407a80a7015a003430b840f07d2184c101801f0b9e0e9432585192aa217ac2f680f30ea203dc05d884d03e6052c105882912561edc61786f7191d03de3a883e90c26007c07b810f0aba13bc0a586f10fd61eda087c45b0ab246aa07bd56709de46749c8804b03e503ce3d287ab010e186a006c0df01a2103c006801e815b037c06880f50406007c57c83a51fd203a408c865f015a3f32068c0d10a1e029a068c0df014e03d457c812101ee03cc3e380d081e7336460c80f31a9503463098cdb1a7a306c37a80d081ef048400f820315f2104c31884dd2aba5494a7a84ff07da03a408c865f01ee3edc7e680f1021e336207bcc0f18262fbca7c8be481eb037c07a840f003e554c5cc40f5814e007c06f8af901ea546c5e487c7178d03d626e80932aba2ea45d783e3029a2e2c0fc840701e2024caae8baf09ba1c44209877b2a4a2ec41f6831306e22e8a06fc0df23be043206fc0df01ea03dc06fc0df0fa2323a06fc0df1a3e2ecc66480a715f204a42878d148253184c05f86f501a2035c8f08c0081bf037c086c0f501ef03dc68f40df814e026400f40a7991a1f4c05340b18e82037a053c0a715f202d48ef80b0814f0434090801f0252029c09687c71a8d04b6090801f016204a61d28af90826283405a812923b202843e7862519b232cc8cf812ba5ae55c2094c7cf178d048600f811f874a240208ec5e11dd5046608c80c1017e2e8a08ccca9017a2efa089c7cf0169029e0538d48821f1bd437b8ca8821b031468e40c9821a08743b28831231e2dfc42a887d0e220322086c3fd0712062410e8831105e463c42a886510fa04a2081c633083e529c3e140b39012202c111882107562b8a00fc0b3003e1f445c041018e2e23ec080401f803e02cc8ef80f480570bec647401f803e143c05c4021804200aa080c021119d03fe01088de81bf00843b5401f81662be405c801f0fa20f7469d8cd924760fec17788210f9621fc6a584250ef60e24680401f81be1f441ee8c1919b2101c07887cb05de352c3bd801f18bd037e06f80f58fa215a206fc77b01be1f445e340df883e) (ReplayFast.packedGroup 6 0x2d206fc027016a02643e88b24816b546c01380b5004e2c445928a0d06a5034601380b4816f009c57d40ad804e0a52039c0271925018e392841d2481016e2099524804f34cc0b78663049a05bc69980632566038c02d864100e602dc01380ad0226018c07192b300e6016c05b802716aa2e740f28c5e816f477c039806318761d9495980e3047a016c320800d015a044c31180b70b4a317c123840103ca06341c38d9b174a06e410a8866816f2ccc5ad8b6301a22daa056c05b0f9e2b7c56c81e5161901ce031805b023d018e06f8641022608f402d8063001a28349d58c5f0c4618ec462876517be01a45aa406380c6016c1f6930d05fe009c03994990492092a039c0630c820fb498680df275601cc0898b9c80e7037c320811300b6009c0568073047e3052056c2ff00b6009c06f823f032a05544168821040e3222031d1df0c82037c08980b700b608f400680df0c0a4eac03180ad1719018e0318ba502e22eaa031c063134a04ac5ad40b781be190408991df00b608f400680df0c0a0f8c9d581a917f62e345f380b717d506a611f81a902e206545d541a9994232c44908ba482e30554416840703f208ec1ef40df8f9e016c57e40d187c207dcab8827128cd02de13881a880b705bc02d8d33047a02da02dc05b02dd02b659e81e517f5016e8ef82450446076c02d8245041e181c06880ad02e234cc4d2829301bd09169d58245044609363e78c50848b034402d82450497092c3e78cc284971f3c1234245848a034402d82498f9e2e743038b55134a2f7a123cb63175607962d281e481a31f3c068816e848b0a4c69940d19a66016c5ce84132aa2314411f80731911018e3038b631986018c2d280d0832b2fac661806312423352077c59b06b901ce2ce80ee804b3a340c981f907ae00941c2831300e503460c680d081df1494077405b8a2209143e7805b032a2df202dc05b16a909160b78a0d1a6505862f08216824304840b0876282330464666840119ed07ae30581ea832b06f40ca405b899a016a039c40100e502062578922807f00fc0404241874a07c2027c413009d08fe20983a50b96013a11dc31318bd01060d180408473067459041a9862610040d4411f8222047a095c12b1d3106660cc8cae846f17ac2f0855e81833e7c06087e10f7619c2117cfb11ebe15c47d2422b85ea30ca0b5c1c102d508a696482290e5a1cc48b94229a2ee1cdc8ba4227a2ce15c483142258cc219743c542239a66198c0b7421994563d7a107c7cf0431082e1cb8e8680c7082c031866302e1083661288fe84171f3c65d40638fa6018a028c63d07de2354028862083b71f2462941d5808a49e20ddc3fd151100e62dd803883730c4c20083df27c906b614a8d38835743047bb81cd2039069680c9005038e3d020cfc19f126206aa0cfc627041d05061ce8140829b16846144141834a4bfa076c77b01d900ee31c803a827b18cca7a4123a3f22d1a077c7550a8503661dc82771ddd01ae1f98e8502c601ac10b40d781ae1ccca5440d7a12e1cec86440d381de4dda061d0570ade448a060cf9f0fc23652059cb53169a06b4059865f01a62d6c37e851715b203040618fcd29fe0fbc8ed804d0c5e21c406c884881a71bd43e380d3018618641f7806d01262cfca819511170606d40cf8b6c818703a47e680c3018202fc59640d381a6035c5ae8b6506be0bb459a9095026a472a06bc09316862d041af8b2a81a7103c18180ab212a1cec863879529764752061cac901862b3a059cb4d0a2e0fb40598ad901a618648e594ff00da024ca808b3d170e2d8c07895112a06317c5c081b50ed2064c0008fe10c5e144c42494f509f62de40918d450f260502069c51701662b641f68b33017e034c59e84111b7a03bc21882e701ad034e28b80b315b22ccc9cf881f231e0fb40698b871dca3b845b180ef081e0bfc139813d183e1c8a069cad91b0254045b18e990ef22e02059c60f0a2e1bd43e380b3239601b404980bb2a02034c59f40b3816654040a68b3f16ca2b6c59a8dbd05e602fc07780d6829b0fb426e84130372213c0dd814d165106ee17380bf01ae03bc9bb8b36837318c42098ac915964acc33194f5085e2b4c5688ad707062612059c6f50c1e540405980d315b602fc59a40b388262b340dc80b3165506e6597939f0ef608f440f8b5f13ca2d82069cb6515b60bcc06940939b0218c426e87ad03f61864049884909e655aa059c0f105e602fc0598f0c835b2d243e88b54833f064c82640ed81da27a430c819e834f1de458b81871b0d06860d08b710fa22e1a0d0c7c70f962dba0cfc63f083e1eb498285050751065602d87cf190103461c381d51c4102063468080818f06340c58bf68173102c10640a18142207a02dc7d300b634ca050c8b92361016e050805b01c605ba02dc7cf0142016c05c80c70b4a188c301864511b220841498195034d031e149800c8173190402d80a1099602e42d286230c06191446c8821032a2bf2050c16f014234cc3e78bdf0f9e0fbc209805b191e16940c5953f036a18ec462820b085d031637e904c814305bc02d80a1018a03440c580c70cbe1f3c65186fd209a4eac0da40c78f9e016c0b780a1018a062c2d28603176a18943d68c171352101c2018ce3199633d44fd93a88143031c02d80a10b4a188c30181a1297e1f3c0cf41a18142)) (q (ReplayFast.packedGroup 6 0x2f6089802f021d02b6316839b0b7a1e042c9828d025217dc0654041a3225152017c1130b9e0e9401787a50b461eaa017c02f0226173c02086930dc219a4a8c85e11b150106a8f83a500ae01047f4830300b602f4074865f04723f3202dc50f02250106089850f074a044c2e78747005e547c02b862f0a2e53d43258d8b06121a642f185e50bce197435083ed00b65444a929367042201048c894c906ad00beaae802e813304bc00640578226143c63b802b00ae085404c87c70cc606a204cc057005602b410a40578a2e00ac04c819b0c3203641da918129c20f0428b80992a32006420780dd0156035c0818057054a51ac39c87352125035e093879f01ad040e84a873b0f3e431a06cc51701321864a8c81fb02060fbc00c94ff239654ec21881e701ba540477780d90cbe015c73183350b8e004a06ec2e70176042c3e38d2b163a0374606410b8f8e3342081c02b0a2e066c04cc6192a32166c0fd802b0f5a024c3188a2f161e1f0c3e080030e4a13fc27987650166331c98285fd17fe148c2bf80f1043e003202bc6f50dee3292015c7d100ae00ac5c983db0272044c081877b197e315c09784210332333c58d8c812476208443f84250712053202bc02b17260f6c08981030ef6315c09783110b8e16f42e78d2d001a042c5bc402b8206044c04c812f00ae00ac5bc40578206044c04c8057016505365bc85cf034d04e63e591df18f1043e28780b281971e9406587a881f303e4107410b831a0e240a640578c32015c46841038f9631e2076cd0702722ffa070c1a50165032632d816b027d03162f6864a817b02f45cf40578fa2040c04c877b0b7a2fd40da80c92a4e320432f80c500ad00ae3e8802b1aee16f4006877b18ae30ec8c380ed0eca31448d3810a80570f746bb85bd001a302c3bd8c57071210840dd819905ce00ac8d380e104e60fd408740c982061f4406491df199d03263bd8c571816032457e41a7941202641888b9307f6145c3e88c8118162bf491d80f1103e463c74c821d034e003212dc46118c2117a046c203011a4e1a106c317081a083203bd2bb00ee4c1212cc0652332093212bc17f0349094e12980b2837f411c0df901683a7118422f869f02bd031e0e980c719f909560bf854729e5094e0bf816880e71f1c03942478c2e131c37f423984721bdc37a8c2a8473320437e8c32823b09ec08e8238817b09ec1238add017a2eda126c6b32681092e17580552325054e628814f02a5092639a872f1f65091e71c8adc848b2bf43e887c7162908fe28b80a88443185493641d183a241a48a481c51f4907460e8905d038e3e520e8c1c903a23d7210cc7c715f906b629c81ac84230ed491f4207a09a081c7bb40519bbe0142103c1bf2039075e82581bf203506560ca91fc83a7031c0c48c0e839b0c1428b8d38834b06940e981bf039a41220e9cf7303863d5a0dcc76102bd06be31894f482a731440a98bc483332c6c66782ef1a1d04be28b811281f31dec5bd40edaac203b205cc5cf0f55015e65982070b36173c2e685c716b6329c658819917ce03e45c782070172052c0a9805718a102e6314818b0a4a03e45c780b919464c5c41787e90aea207441688b103a6121c09740b9840e0fbc0499511196e02e465040f981f2102c2038cb723be32620ccc2070b9e32cc0cc8b8f0032328c3e580ed196d066610385c7196214942e68ca70b9e2d6c2cd860d02a24e1c411881d116615042248cad03322c1404581d3030e06344368ca119461decacc41998a3a081a0b0c62b0816075c110404f8b8e013a0a2cfbd1fa6073c7ec413f8cb63d5c0e59004826f04dc10c81d1039e3cfa09bcf5b20be0734804411d833a02f45e140df83321bdc37e8d4081b71bdc5d040cd8dea1bdc5f1406d835e304202fcba50dfa2f0202cc18b031a2fea028cdef1abe06fc70a40318002394c70a857100190066018801900da0a4c06f87c7047a06e2018c06d01a1006614980032a7e53a453a803100be0fbc028863d0cf600641084031aa7e0a4c001841107de00c418f80db02c208b2018c293000654fc03694e914ea02dc1f78031027e006402c8160806300c4626405faa7e0a4c001841107de0c7c46a8b19023a08b201dd0a31eee072c80e40198822188400c822c80630454066841101b600ec00193990062178402f9361036e04dc14893c8826f10441f781fb026e1884116814500320f4c2f39398826f10441f785e10bde04dc9cc405988224d9402c423b89e217f2083c7b90d5e08ec3b686590ca23eac083423b8d5e244c46988fb11da193c08341ad891e471444140f98c52062c07c4027804e06b2059c027016508de01385b48447009c2d84215804e3432107c02716ed081e0138cb483f3009c5a941e5804e32420edc02719ad06e60138b268353009c69a40c9871206241fe82ef01e203220cac5c52925064e6c9924682e3143c3ed416f87aa49d20aac7c7180504e63ac939e805700ac20e94ba805700acab1412b80ea11fa02bc6191d0900963e880270256145c0aa8bcb1a8e33c460e802527563412012c0270c520ff40c98139004a2e9c9a58d4319ba1d940a585cb083a1efc3e08057046d05561d8812b8a2e10d2077c75501dd047e18c83e50001044e0138c7481c7139ca4d40df804e2c9205ac7d10f963082001d51b01a2546c01380df0006) (ReplayFast.packedGroup 6 0x7562de83c5078613cc04d404f8742013a0b0c18b02c105de7b6879f1ee502de10c80b715fa558405994ff02ee472c049801915ce2c845918d7b2a2e0264289800d0bd200ac0c586f5277e419a01ec03d070107363e38c808393047408c81091ed6424c6d3908c838f3f0c7ec81c91fa5070e2e387aa83330664003811d215106ee8588f7b000e430a098c35b0001010e0218452812b025409891248373145c013406b8c3201aa0aac155180906be008847e8353419483581131ec1036e7bb90af022642e202fc05f171e1be406d405780ae2e3a0d3cf7302323dc20cdcf7503363dca0d2c78118d106761cb87611a7d06563a487a282bf043c0fc41338c2e113a098cf8902264462085c1330262042c092912482b7530ca2540d386461e7c3cb879d0c9200047bd8f750cfe1aa447491fb04863d9c19b81950676034c8c08b9480c70b9c0af815b04e6018c04440d380563dba067c0cf01a6033c62a83871889063e27d818e833704947b741999ee204247b7418f919213e416f40b181623dbc7ba810b1ee10626972818882b704540ad812882bf057c17c82fb184d057e1158c6a81873d5c2b88f70816302c48568113216d02c608f81272151025604a86bf09f602c46d0920509f20b7c0618f3b1f1e3e047ac82bf031e057c0ed418f8a2e00340afc56f0f2a3e4a061c0072562004435f92050f2a009c28785170a0e030c00640b1812a057c83a819b000e02c43cd802705d6143c125939c816313e42b382330f2a1e6c013850f06de447c88e912322421b8c3dc86890d5e02c20afc18f012b06640ce811d02123e142378055012a1e6c0af8026833b066408e819b9f1a1e6c3d98f9083333e1c0039117033213947894199a2521e6c37241899b420df20c3c5c3023505ae8528f79038a413a0abc7c717f90546091822e81ab10fc8d480d4825b0fac1cf8870804b0e9409b8025004e07a4317850f29e630c2012c151029e04b40ef81e903c64e3c3cd856107461e54050800d004a34645d989ef19c105460a78137004e07a409c807508fe0dfc31786690cba192c30a83a302ad04e609c90b7217e0424856414f818202220a6c04b04b504e609c8119024a42a209cd0b5021642aa09bc513004d04d630a8230818b17940624133a236449c084912c8263446408c9116825f089c8ac412d804e000c0f1813326e104a66358af105e630da003c491000d049e2498006824b123c00341238b4e001a08fc48d000d04762458006823312240034113890e001a085c485000d04262418006820b11a40034103892a001a039c19d00e503e61c9820c81e31eb412240ef826a1ca2076c12503a90386032824c81bb045400140d9998a046200fc58b003d035e032824d108a23ec15f86b30dc61c62069c38b0712310a067c1231691033630c9371008e468a065c43f0e1d03066c18026817b3c7c3c340bb860e073418640ad81a202da013c02703c9028608f87568137171c32486472915026600c8d7b2a7e06d2048caff0ed22bba045c08b000d01b6066806c80e70474657405d80e6017409f408d83da0382039c1370136070c0e38f4480bb07040e481c51e95016e00291fd2902137c75b40279a7201cc331802680af053c0a88c9c805f0304003402b8892001e0158007005e344402b8d0b145e0b8a02bc02b000e00bc68882150ef6016c26680070056085402b8b9318ae01740768517161d01760158007005e344402e83b1161d01760158007005e344420f805b00ae2e4c1f4821515c602fc412880d1a1e044466380d31e19016e003802b00b6341a01bc0a1274d00be01580070f8e343a003c113006e001c0178057172622f409e808c806f00dc003811300ae2e4c02e8091273e143c6724091806e044c28b8b0880bb02f40038057019e2e4a01bc12f0122001c02b8b93006e01746c687c71a59017601787c716f100de02e80910742044c02b8b93000e082405d938702960fac01781f7013202cc5bd8b7315aa03e430b86311b02104c11e85d70eee35c462b86cd001a2d640ee8e8d0c52149401b812d026220b42628d88813302441d0811300ae2e4c0039387029600bc6c68d2f1b021dec11e834f17ea02a409f40918436198c08994ef022618541f587610742171c3d587a50d7a1e2c18d874b068e143c669405d800e044c017805717262ce406793871b1a2fb40a581b9180d001e05e8091188e044c40f918f000e032c45e8bd4800f001c639805d0122311a02ec23d117a0372003c11301222094455881f231e015c639823d025e001c62b9289080642140c48b1d19d208742ed80f119a2143c02e8d2b1a6e06740844007822616f41cd87810f521e9434980072b4e1e42003c781047a044c048881f231e33a4a0a8187000e02b2048c81f231e044c048809901ae032c28b800c81973a3455780ca81af00bc5ba8b791d1a315c3e380f88133044c048802f00ae2e4c04c80b316ea2ce430b8633027a192c0778b728133044c06b8dbd0132041463c4099904622cc089813d012202643e381eb1a59035e60595230226208c4598091181207ac0d78c068197315c3bd8c788123032c62b811300ae2e4c191882310ba00bc11e80d70166024406c80dd027a161206ecc0b0f8e303206cc81f231e4a2463c40d7899e044a065c113064616f41cd87810f521e9434994ef0241))) (q (q (ReplayFast.packedGroup 6 0x3aa00bce61002e3e8c6bf80291f6a01ac01ac033016a13c42aa4029806a3eb40dc8d7f1cc200fc86784f7263e3d8c03591fd1efe13c4046811b24f600347a781230051023603584f1263e074c3ed808c807f1d040358d7f1cc247f47bf80e30a6a00fc7a7810f816a13c493d40e3a3fa3dfc01a8fad0fb63d3c29d803e806b00d42c380e328ee081c08740e3806a15f46bf8e6103a100d60358da11f0635fc73091fd28ee046c7bf8f4f014e15442a280b50a063ed42fe8f3d01d6140441a82591f65005e73090af006a005c035811b014e151402dc0b509e204b200bc0170b0e01aca3b8206806b42bc00b81031cc23c4401a84f100d6074c3ed81aa806b3c4473080b509e201ac08d927b0355005e08181870372005c6d090ff09f601ac27c8ffd016647f48bb800321c6383c421884723f600d43fb88db0bea09ec0748fd8802f040c0c38f111cc2055400b80a70a5208ea00bc1551cc2016c87180e31fb213ec03581711ffa00cc81e85f5002e45e20c3c06b021f02cc0878186828f01f40a8867509e201ac09680b3021e16020a0c1b9015103f601580fc81e701ac6d34093812603ca098c147026205020c1c0a702a215140964147828e04c489b414782621ccc8be41418e761cbc89f41318e561ce439a91388233160409640938232047404941199f0e04647c54071833601c40938103215504b62fe8091000b0ef4002405180a202ca066c0f5150e005406640bf828e02fa079d12d1f12047c89240d1887e488a038c071033502fe27d920325ed02961788aea813f010c054408580f602a2038d0bf000e42b2024c1a70206047c85a4047801206e4187865d0d7601ac05a8091014e11740b381b900120314285800301a206e4012819317ba03cc43d83f10241002635d865d0cd206e41d280c5000603cc00480b500d6142c0cf8f1303260122004c3a501e61aec32e866903720e940f9949f03e2031405a806b0a16067c7898009008d01265ee8047825a0844aa8404584020ab2021c04301e2055403880750b22178c048404383ce009407881bd014a027c0238043009240cc8189035008a049481b40498ace012484d81ad213d012685080452139010e0788025014a011c0f7809f010a01240f38567037a010c464858d008a02fc0a08131030607d441d91ed217e14e41114183865206b4909883b2432421c0f280008263050485690ab118e04c48414141a03640640929014817f02fc8119027024a409205fd07720fa06b483d40458d7e014c3704043809241e4023901701e206e40f38141008a011c854868f02ae42d47e5853903ea2e5c57b883d017e223402140a5837204dc052414182aa03c40dc80a70a52060c0c881e1028202920f3c15501e206e40f38183280d079e07881b9009600940f384b302e1079e25991aa82b305d4029815883cb0d6c1c641e383720c3a029c69302da1e92013c053004d07560ea8026809f013c01340b98172009a0a6c14d004d04d609a802681a7034c01341e1a776009a099c133004d07766bd80268133026401340cd819a009a04dc09b004d0316062802683b7095401341d38442009a0e8c247004d070e0e98026827b04f401341b7aa3a009a0b8c171004d06a6424802683431f14013419f9b16009a0cecc7f004d06668e5802682c753bc013415da9ea009a0add519004d055e9b8802682ab18b401341518c8e009a087c5c9004d04362e3802681e316fc01340d98b7a009a05ac62f004d029e30a80268123192c013407d8c92009a03dc5cf004d01ae2878026801f009c2f385ef0c960016013803d0b9e08fc0138005001e173c2e3817f007a01ac0af808b02ba3562035c0270b7a0f143d681b901e20034a88842f0f2e0244000403d8b9a009a002c027001e00141e283cb2a86109c28b80270b9e171c1ea85cd0f5a530c07881a101163582007c027078a00f4ab0815f2a86009cab085e72302058c2de807b0b9a085c02687ad021a029c05a806b0316385c01385bd000a0f141e5807d2b5206d40078c6880f7009c2f783c500f608b49b081b6814f1eb407880b50116029ca218d60807b009c2e380270b9a00f2053c18b1c2d00f601385ef078a179c10b9181009a06e4001926f045a029c0a5859b0f620f3c3d783cb0b7a00340878da125624e0423f84fb0a1e0b9432e86c702ce02cc3b1803d0f460e0c06c801903c22bf40aa8e2c81b31eb405a80d905ad043e01385e7042e038c2f783c5230201340dc800324de08b405394c3002600340a8810f2a2210bc218879f01de00640f08afd0352055639a8e2e82a302c41e283cb0f261e7c1bd80cf1d9635bc0898ec6825f16340174115a56216540e8800d02460544089812e816b02d40aa402f898600ba06ed185004d03460cc8f73216a044c85540ada56200449ce40938206449a00cc0ad022a034406e810f02b606740068019031602a404c8f568033056c06880dd033a043c08a800d012602b400c80a92a7e02640cf81c30c36055c7b28be0833f048c02c8f5f0b8e2f640ab8bdf0e5e067c5f0415782ae317a0e1cf6100b306340ab8058833b35ec068415b8a2603420a0c1d902b502b608a80ad022a0504001810e8283144c04540fd8a4a168407e4085828206e40128d5b0b8611ecaaa959c80a70e6c2e3813d0ec2014c0ce808503861dfc49a85130dc1) (ReplayFast.packedGroup 6 0x740288012800300f4086807b01b200140058017000e06e43ce879709f201ac05984fb1b421e7c00080591ed23dd47bd8f791e7208d435b82490cfa1d0437182bf020100560028797001613e4764807b007a00ac27d938b00d602cc08680d9002e06e41c1859b001a197c00380df160601b40458160802306e408680d9007a054403e800b002201ac00d802300f6001400b801500b6050c01480e5003a11fc27d84f90f3e059c016401b807a01f4005810d00f60364002801700d60544008801500b613ec27c81b90f3e2e6c299801b0cc219bc010802901ca1c14016c131187a2bf2014c0f701ce055a010c0d9021a00f403e800b00f6001400b806b02a2004400a805b0a6619bc3308b9b003613e40dc879f02fa0604382820307e604c47778355191209ec0694015840207ec0ff805107aa00b2008c4f100d606e400a8011173611fc096865d0cce09bc0cb8708802f01f40dc8447025603d433480151122004e299805a801706e4002879f007a01ec00580210162368c00b400b837200f403d80a9001600143cb800103721e7c01e80d900f60034061815f037e047c0eb400b837200143cf803d01b201ec08680210162002c1cd82e0801701f40a8831f036a118c22f81fd0cc2137c08c400580d6001401d8029001601ec0598013007a0364086806100aa00d40184061816606e4006818d031601d40c480cd09f64e2c5ec80c7042603f45c44031807600a4005807b0166032401880559c8e07146af403b807a002c03d802a8053002c03d80b3007a03640868029271e4ac4002803b03f60f5409f403b805200d6005803d01b24e3c03d80b3019213c402a4029801601ec059802901923854018c00500fa054406c810d09e2016c04d81432a92065200cc35b0075002e0dc807b001600f400c80a90161006606c81b9001a01ec0598061031a00643c98031000215c484e81c1038a405c7b880350ee6530c85c837d00de4e2c62f86f5018d01860dc8019001600f403d9045208e044c0548f568033043403d80d900320184005803d005202c43c98799037202cc0098035000e019c2798ec9048a022c0bd4067821a01ec06c801900c2002c01e80290162001402a406183fa07ec0b740598116020202ac165013500d600280d90d22539438286e90135006601a807b007a002c059802901621e6406c81b9001a00640e58f7b1ee23dbc082879300021d041969313121e1f9c483919900f602cc0e5803d03ea025c7b393731ed100d601e800b005202c42cd909b213a044c0bb402980f600f40a0400b80b200f406c807b021a005c014800b00d602cc61880c88017001403e8151087e118c22f866109be002a014c00500fa054402c803d01b204340308417045a4b9c01a802909be0152014c00509ea00a201ac03d021a00d2030c03d021a00d403d803d037205440308059002e0364033831f0192057a033c07d007a036403d810d08c6467422f87a309be089447a92bb00ee555a030c04b014501660308058806306e4018406180260b8202cc03d021a520403d8da307760f241a28013019e391a026c17f24a20fac93b4021807a021200fc1490155004e0dc80ab00b20fb418481110025006680a901702263d02009c0d9002601ec0da843f00b20eec1da83b70132043400c817f007a050403e815102be00841bc8793003e04b403384df0385008602c83ed0026006406c807b087e09440dc80ab0612026406a81b5001a04340bf803d028200ac0af8375059a099498a81b3027601343cc8e9f2b2e001c02b900f0042022c57b893d15d9008679b8f7b1ea23d247998f551e8e1d0435786e3020a02bc010405782a61bdc02b404d8026036403d810d007a050401580610099016600980d900f610bca8884110369013601e80b08033036403d88bd043606d2009c1b900f600f4054810d00f600f40af806b015606e40648059033200640268afd016e2bd400980ef0dea001a02cc03d021a01ec06c815f00d6032400281b9013a05fc1f58663085e0efc1e083c300fe016405e83430eb6075404d816b0992000438287b90556037c003405980f603640af80c9021a05fc1f5842f077e06e40068663043600f403594e901562d5ca0d9491000e020404580591ead020657e86f515e901fe03d815f019204340bf83eb085e0f0c1df803d00d61f6c03e87930f1e506c8b5805b0161019e06480b1005700146ef802a80b3062c02c4061887e06d41ba919d0f4501562fe929b003e1e8a01fc30f011e02ea01dc72f020d001e0038f77007600fa00bc00500fa0544a3b80550aa6139c26f8081025a198400b814301e214ca01fd0b9023e431a01dc03b000e036a01dc03f259a01ec3cf803b02bd00fe8608f77023a001c85c40358d2a01ac22e402980fa05442fe8183074e198422e401780aa050c8d1916a800f005c00380291eed00ae03e807f028e016c0de80be8053049c86340079eee001c03580b50052022c059807b012100a673084f109f2001c0148017037201ac57a802b016a056c0ae84a900f61e7c3c98b2302be093c0b54029816a3b240c2816d00c1001e00b807d1eee001c860401780d6005c0148f1d1dd21a540334029802e398427890af006a00a40e9819d06de02343d040299cc200d48fe84fb09f2368408d80ad021e43a4800917d220a45fc81f80e12336)) (q (ReplayFast.packedGroup 5 0x1ac08d940b09f2002427d8da10a92152c002818f03c600fc10895c302ce06ba002c009017600bc0318005022d00be0dc8009017600bc83a800515da40bc197913a805f06e457e80a5025100b60128140805706e40a7839b03ba0e840048467013e001c000806b09f602cc9e2802b005a058c12b402d800206c42c4928d2a2a04d4019402b83720004233809f00e2001e003800100d63c4c0048795074600940158089037202d40b287c10f7a0dcc1da83c100f202ec0bc86950d2e0ba404a402b800e02d43ca802b09f21ef2015c0090111001e3cd8141000201ac7898007016a05741b787b3037500a6004815e8047000409c4021a9024e44026401d84ea0a9a00dc3d52589005600a8c810fa2319200ac01509ae320200cc3eb0742103418b87810416069405e95a6802b002405980152756030400c80c717ae2e540dc80c1001a18a43c687652756002405983e9006e006c0278c7a803731643c68765001202cc0348c488033550427f93c4802b000405a81a880171f1c0394005801600147b5400b83720004002800b09f213ec0818015088a2bf200ac72f2261002e00286cf000204dc0494005826e01ac012800b003a0004002400b8016000408584f909f60084000800b021604ac3528da106fe06e4006801d037a00540ef81670046006488c912f0d0200a200cc01b024a0062014d0ef22623fe45b491350452035c11a86e30ece0402011d11b22723fec89e90f1222244dc1ad823500ca0afc1318843108a23ec34386e301fe1d9c38c4019a23643b488f801922450086005801d0002010c0a684670215002e0dc800100420034035804308ce12fc005402181e60004848908d097e159c9c78109211d00760ec80148037442c88882372059005e05a815c802b04dc0358015002e02d4000815d186204e41bf80250f51005e0dc8001002a4e3c0068087014100560788043036e119c07d4009800204dc004806b0035002600b8025002a4e3c02980092811006e00b8015004a006c09c837f0f51006e05a801702ba30c200bc13700d6005c1d287a9017207cc0f888fd263e00ba00bc017074a547c0298137008e1b8200bc4a50d7e00549028240802b03c400a8137074a014ca2f8015036e178c078813702ea4fe200ac137002a01ac0b18025017205cc021846701e204e200ac3a501e207c40f9806b002a04dc3d487db025d005607881f10346003c0aa80a70a52011401c401380923dd485f811d216d004632f814500ae3eea007c3bd001d002e84781c9212100160dc81f3009646aa000c10d00f6036401e80050016005c03e806b00220054000829f29ca059c06e847f07aa) (q (ReplayFast.packedGroup 4 0xdfc000801c800b0014044400980120006370800100a5002600087a8800b001409b8002800b02d40ae8137016a06e40148005000206a4004800b001a006c0bf83d5004222f48f481590c360452006c001005205a4004801e801706e4004806b0152001c00e4005800200143c087a900a61e9409b80190dc21afc0d08120800b01ac00580b5037200140098029000206a400480e91b263fa407c935b00820172005d499016a06e4002801300524eac00081a9001e052c006865f0016071c04080df00be01b4557882d1042081400a400f816a00140098029275600040d481b9001a197c005814500da062c7e08fb9039e3efa005c1b90015001605a81b9005210349d58001035200240fe93c5000a04f445e80c5085e003c12981db07da03b4008800b80e600940058afc804b38e40e64013826e06e400480d1000200a40b480b5001210fc00081a90196009c8dd4007800600041b780330f55000e0008007000600b40094005800204ca001c00500060504003801d800201c2002c02b000202d4035811b014e0242001c1b9005600940018007000201ac0028d9308fe197448e8070800b00ac01283a3073a001c0008071037213e4278806b016a002427d8da12816046c002802f07860eec01f801d0472020a017c0a70bfa1eb404440058372) (ReplayFast.packedGroup 1 0x145e78001026e000c0044001826e001400b800b179e01ac00180070002008a005cbcf018201ac09b8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30996 : (runProg 6 (evenMask 217) (s30996,get4 s30996 0) p30996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h62 h64 h80 h84 h103 h104 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z7158,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4290 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5262,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3616,(R (R Z7409 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1108,Z4556,Z1108,Z1108⟩,⟨Z1818,(R (R (R Z5386 u20 20) u84 84) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6378,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z334,Z3827,Z7614,Z334⟩,⟨Z1230,Z4803,Z1230,Z1230⟩,⟨(R u103 Z2015 103),(R Z5694 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2770,Z6586,Z2770,Z2770⟩⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,⟨Z1412,(R Z5043 u120 120),Z1412,Z1412⟩,⟨Z2219,Z6014,Z2219,Z2219⟩,⟨(R u124 Z3035 124),Z6806,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3452,(R (R Z7200 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4351,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5309 u120 120),Z1606,Z1606⟩,⟨Z2382,Z6254,Z2382,Z2382⟩⟩,⟨⟨(R Z188 u84 84),Z3654,(R (R Z7438 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1140,Z4651,Z1140,Z1140⟩,⟨Z1848,(R Z5450 u120 120),Z1848,Z1848⟩,⟨(R u113 Z2557 113),Z6436,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3873,Z7649,(R (R Z377 u16 16) u40 40)⟩,⟨Z1304,Z4875,Z1304,Z1304⟩,⟨(R (R u104 Z2082 104) u120 120),Z5742,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z2831,Z6660,Z2831,Z2831⟩⟩,⟨⟨Z545,Z4147,Z545,Z545⟩,⟨(R u124 Z1452 124),Z5093,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2246,Z6058,Z2246,Z2246⟩,⟨(R (R u124 Z3099 124) u128 128),Z6842,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7290,(R u1 Z44 1)⟩,⟨(R Z904 u20 20),Z4434,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5339 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R (R Z6300 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z263,Z3722,(R (R Z7469 u16 16) u80 80),Z263⟩,⟨Z1169,Z4706,Z1169,Z1169⟩,⟨Z1864,Z5526,Z1864,Z1864⟩,⟨(R u113 Z2605 113),Z6484,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3998,Z7679,(R u65 Z440 65)⟩,⟨Z1352,(R (R Z4937 u20 20) u84 84),Z1352,Z1352⟩,⟨Z2158,(R Z5813 u120 120),Z2158,Z2158⟩,⟨(R u49 Z2895 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z568,Z4207,Z568,Z568⟩,⟨(R u93 Z1490 93),(R Z5161 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2276 124),Z6106,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3260 u128 128),Z6925,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7348,(R u1 Z92 1)⟩,⟨(R Z960 u20 20),(R Z4499 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1761,(R (R Z5362 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u113 Z2508 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z293,Z3769,Z7534,Z293⟩,⟨Z1198,Z4767,Z1198,Z1198⟩,⟨(R u104 Z1954 104),Z5602,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6542,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z489,Z4054,Z7749,Z489⟩,⟨Z1383,Z4973,Z1383,Z1383⟩,⟨Z2186,(R (R Z5972 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z2988 124),Z6773,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z600,(R (R Z4256 u20 20) u84 84),Z600,Z600⟩,⟨(R u29 Z1506 29),(R (R Z5207 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6148,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3324,(R (R Z7053 u16 16) u80 80),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3392,Z7177,(R u1 Z11 1)⟩,⟨(R Z695 u16 16),(R (R Z4296 u20 20) u84 84),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z5271,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2334 45),Z6208,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z148,Z3635,(R (R Z7421 u16 16) u80 80),Z148⟩,⟨Z1118,(R Z4576 u120 120),Z1118,Z1118⟩,⟨Z1826,(R (R (R Z5399 u20 20) u84 84) u120 120),Z1826,Z1826⟩,⟨(R u49 Z2529 49),Z6404,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3843,Z7624,(R u103 Z341 103)⟩,⟨(R (R Z1250 u84 84) u120 120),Z4828,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u103 Z2022 103),Z5710,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2783 u120 120),Z6594,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z518,Z4103,Z518,Z518⟩,⟨Z1419,Z5061,Z1419,Z1419⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨Z3044,Z6822,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7216,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4381,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1643,(R (R Z5317 u20 20) u84 84),Z1643,Z1643⟩,⟨(R u45 Z2395 45),Z6268,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3674,(R (R Z7444 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1145,(R Z4659 u120 120),Z1145,Z1145⟩,⟨Z1852,Z5475,Z1852,Z1852⟩,⟨(R u49 Z2577 49),Z6452,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3878,Z7655,(R u104 Z383 104)⟩,⟨Z1321,Z4904,Z1321,Z1321⟩,⟨(R u109 Z2110 109),(R Z5757 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z6676,Z2841,Z2841⟩⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,⟨(R u29 Z1469 29),Z5109,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2253,Z6068,Z2253,Z2253⟩,⟨(R (R u124 Z3103 124) u128 128),Z6851,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R (R Z7300 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z908,(R Z4454 u120 120),Z908,Z908⟩,⟨Z1723,(R (R Z5343 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u104 Z2472 104),(R (R Z6308 u16 16) u80 80),(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z275,Z3730,(R (R Z7475 u16 16) u80 80),Z275⟩,⟨Z1178,Z4733,Z1178,Z1178⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5536,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),Z6498,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z455,Z4012,Z7698,Z455⟩,⟨Z1356,(R (R Z4941 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2170,Z5856,Z2170,Z2170⟩,⟨(R u113 Z2927 113),Z6755,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z575,Z4218,Z575,Z575⟩,⟨(R u93 Z1494 93),Z5182,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2281,Z6114,Z2281,Z2281⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6935 u16 16) u80 80),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,Z7363,(R u1 Z102 1)⟩,⟨(R Z984 u84 84),Z4526,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1774,(R (R Z5368 u20 20) u84 84),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R (R Z6337 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z297,Z3794,Z7552,Z297⟩,⟨Z1203,(R (R Z4784 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u104 Z1965 104),Z5616,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z497,Z4066,Z7760,Z497⟩,⟨Z1394,Z4997,Z1394,Z1394⟩,⟨Z2196,Z5982,Z2196,Z2196⟩,⟨Z3018,(R (R Z6780 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z611,(R (R Z4265 u20 20) u84 84),Z611,Z611⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5229,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2317 109),Z6160,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R (R Z7072 u16 16) u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R (R Z7190 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),(R (R Z4311 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5281 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2338 45),Z6224,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3642,(R (R Z7427 u16 16) u80 80),(R Z164 u20 20)⟩,⟨Z1124,Z4594,Z1124,Z1124⟩,⟨Z1833,(R (R (R Z5408 u20 20) u84 84) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6414,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3852,Z7637,(R u103 Z346 103)⟩,⟨Z1254,Z4854,Z1254,Z1254⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5716,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z2787,Z6636,Z2787,Z2787⟩⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5075 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u124 Z3082 124),Z6826,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z7238,(R u1 Z36 1)⟩,⟨Z776,Z4387,Z776,Z776⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5322 u20 20) u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R (R Z7450 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1149,Z4675,Z1149,Z1149⟩,⟨(R u104 Z1856 104),(R Z5490 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2587 49),Z6460,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z391,Z3885,Z7669,Z391⟩,⟨Z1330,Z4911,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R Z5775 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6696,Z2847,Z2847⟩⟩,⟨⟨Z559,Z4171,Z559,Z559⟩,⟨(R u29 Z1477 29),Z5132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2265 u60 60),Z6080,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6867,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,(R (R Z7305 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),Z4470,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,(R (R (R Z5348 u20 20) u84 84) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z284,Z3738,(R (R Z7484 u16 16) u80 80),Z284⟩,⟨Z1182,Z4738,Z1182,Z1182⟩,⟨Z1943,Z5550,Z1943,Z1943⟩,⟨(R Z2649 u60 60),Z6516,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z472,Z4030,Z7714,Z472⟩,⟨Z1360,(R (R Z4946 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2176,Z5956,Z2176,Z2176⟩,⟨Z2946,Z6760,Z2946,Z2946⟩⟩,⟨⟨Z585,Z4230,Z585,Z585⟩,⟨(R u93 Z1498 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 Z2288 124),Z6124,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6976,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7388,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4534,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,(R (R Z5375 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z308,Z3800,Z7572,Z308⟩,⟨Z1210,(R (R Z4788 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5643 u120 120),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2734,Z6560,Z2734,Z2734⟩⟩,⟨⟨Z501,Z4075,Z7788,Z501⟩,⟨Z1402,Z5011,Z1402,Z1402⟩,⟨Z2209,Z5990,Z2209,Z2209⟩,⟨(R u124 Z3026 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4273 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5243 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,(R (R Z7077 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3422,(R (R Z7195 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z722,Z4327,Z722,Z722⟩,⟨(R u93 Z1592 93),(R Z5299 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2359 109),Z6238,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z172,Z3649,(R (R Z7432 u16 16) u80 80),Z172⟩,⟨Z1133,(R Z4606 u120 120),Z1133,Z1133⟩,⟨(R Z1840 u40 40),(R Z5427 u120 120),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2553 113),Z6426,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3856,Z7645,Z356⟩,⟨(R u93 Z1286 93),Z4862,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z2067 104),Z5732,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2813 u39 39),Z6644,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z541,Z4138,Z541,Z541⟩,⟨Z1445,(R (R Z5082 u20 20) u84 84),Z1445,Z1445⟩,⟨Z2241,Z6050,Z2241,Z2241⟩,⟨(R u124 Z3092 124),Z6834,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7245,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5330 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6286,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3716,(R (R Z7456 u16 16) u80 80),Z244⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨Z1860,Z5512,Z1860,Z1860⟩,⟨(R u49 Z2591 49),Z6472,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3982,Z7674,(R Z400 u80 80)⟩,⟨Z1345,Z4927,Z1345,Z1345⟩,⟨Z2151,(R Z5798 u120 120),Z2151,Z2151⟩,⟨(R u64 Z2855 64),(R (R Z6733 u16 16) u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z563,Z4195,Z563,Z563⟩,⟨(R u93 Z1486 93),Z5150,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2271 124),Z6090,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u64 Z3216 64),Z6901,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨Z88,Z3546,Z7338,Z88⟩,⟨Z934,Z4487,Z934,Z934⟩,⟨Z1753,(R (R Z5354 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u49 Z2499 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z289,Z3759,Z7505,Z289⟩,⟨Z1193,(R Z4747 u120 120),Z1193,Z1193⟩,⟨(R Z1948 u40 40),(R Z5573 u120 120),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6528,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z480,Z4046,Z7734,Z480⟩,⟨Z1368,Z4956,Z1368,Z1368⟩,⟨Z2182,Z5964,Z2182,Z2182⟩,⟨(R u124 Z2975 124),Z6767,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z593,(R Z4239 u120 120),Z593,Z593⟩,⟨(R u29 Z1502 29),(R (R Z5201 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z6136,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R (R Z7402 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1091,(R Z4539 u120 120),Z1091,Z1091⟩,⟨Z1800,(R (R Z5381 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z328,Z3818,Z7590,Z328⟩,⟨Z1217,(R (R Z4793 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5666,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨Z505,Z4083,Z7824,Z505⟩,⟨Z1408,(R Z5017 u120 120),Z1408,Z1408⟩,⟨Z2213,Z6002,Z2213,Z2213⟩,⟨(R u124 Z3031 124),(R (R Z6789 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4278 u20 20) u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5253,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6188,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,Z7111,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,Z7163,(R u1 Z4 1)⟩,⟨Z671,(R (R Z4291 u20 20) u84 84),Z671,Z671⟩,⟨(R u29 Z1565 29),(R Z5264 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6198,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z139,Z3620,(R (R Z7413 u16 16) u80 80),Z139⟩,⟨Z1111,Z4562,Z1111,Z1111⟩,⟨Z1820,(R (R Z5389 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3830,Z7615,(R u103 Z335 103)⟩,⟨Z1235,Z4804,Z1235,Z1235⟩,⟨(R u103 Z2016 103),Z5697,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2779,Z6588,Z2779,Z2779⟩⟩,⟨⟨Z510,Z4095,Z510,Z510⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨Z2220,Z6016,Z2220,Z2220⟩,⟨Z3037,Z6813,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3454,Z7205,(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R Z4354 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u64 Z1624 64),(R (R Z5313 u20 20) u84 84),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2383 45),Z6256,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z189,Z3656,(R (R Z7439 u16 16) u80 80),Z189⟩,⟨Z1142,Z4652,Z1142,Z1142⟩,⟨(R u104 Z1849 104),(R Z5460 u120 120),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2558 113),Z6438,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3874,Z7650,(R (R Z379 u16 16) u40 40)⟩,⟨Z1307,Z4888,Z1307,Z1307⟩,⟨Z2083,(R Z5743 u120 120),Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6664,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z547,Z4151,Z547,Z547⟩,⟨(R u124 Z1455 124),Z5096,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2247,Z6062,Z2247,Z2247⟩,⟨(R (R u124 Z3100 124) u128 128),Z6843,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R (R Z7296 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z905 u20 20),Z4442,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5340 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2441 64),(R (R Z6302 u16 16) u80 80),(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z267,Z3724,(R (R Z7471 u16 16) u80 80),Z267⟩,⟨Z1172,Z4707,Z1172,Z1172⟩,⟨Z1868,(R Z5528 u120 120),Z1868,Z1868⟩,⟨(R u113 Z2613 113),Z6488,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4002,Z7690,(R u65 Z441 65)⟩,⟨Z1353,(R (R Z4938 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2159,(R Z5843 u120 120),Z2159,Z2159⟩,⟨(R u49 Z2902 49),Z6750,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z569,Z4210,Z569,Z569⟩,⟨(R u93 Z1491 93),Z5164,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2278 124),Z6108,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3261 u128 128),Z6927,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,Z7355,(R u1 Z99 1)⟩,⟨Z962,Z4511,Z962,Z962⟩,⟨Z1762,(R (R Z5363 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u113 Z2509 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z294,Z3773,Z7547,Z294⟩,⟨Z1199,(R (R Z4768 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u104 Z1961 104),(R Z5604 u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2682 49),Z6544,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z491,Z4055,Z7750,Z491⟩,⟨Z1388,(R Z4975 u120 120),Z1388,Z1388⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨(R Z2997 u126 126),Z6774,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z605,(R (R Z4258 u20 20) u84 84),Z605,Z605⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5213,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2314 109),Z6152,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,(R (R Z7068 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3393,Z7181,(R u1 Z14 1)⟩,⟨Z696,(R (R (R Z4298 u20 20) u84 84) u120 120),Z696,Z696⟩,⟨(R u29 Z1569 29),(R Z5273 u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6212,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z159,Z3637,(R (R Z7423 u16 16) u80 80),Z159⟩,⟨Z1119,Z4587,Z1119,Z1119⟩,⟨Z1827,(R (R Z5402 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2530 49),Z6408,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3845,Z7633,(R u103 Z342 103)⟩,⟨(R Z1251 u120 120),Z4839,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2029 103),Z5711,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6596,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z519,(R Z4106 u120 120),Z519,Z519⟩,⟨Z1425,Z5067,Z1425,Z1425⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨Z3051,Z6823,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7224,(R u65 Z32 65)⟩,⟨(R Z772 u80 80),Z4382,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1653 u80 80),(R (R Z5318 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2398 45),Z6270,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3675,(R (R Z7446 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z1146,Z4670,Z1146,Z1146⟩,⟨Z1853,Z5476,Z1853,Z1853⟩,⟨(R u49 Z2578 49),Z6454,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z385,Z3879,Z7657,Z385⟩,⟨Z1322,(R (R Z4905 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u109 Z2115 109),Z5760,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2842 64),Z6680,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z555,Z4162,Z555,Z555⟩,⟨(R u29 Z1470 29),(R Z5111 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2255,Z6074,Z2255,Z2255⟩,⟨(R (R u124 Z3104 124) u128 128),Z6863,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,(R (R Z7301 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z926,(R Z4455 u120 120),Z926,Z926⟩,⟨Z1725,(R (R Z5345 u20 20) u84 84),Z1725,Z1725⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6309 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z276,Z3733,(R (R Z7477 u16 16) u80 80),Z276⟩,⟨Z1179,Z4734,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5538 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2617 113),Z6500,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z459,Z4022,Z7700,Z459⟩,⟨Z1357,(R (R Z4942 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2171,(R Z5859 u120 120),Z2171,Z2171⟩,⟨(R u113 Z2933 113),Z6757,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z579,Z4219,Z579,Z579⟩,⟨(R u93 Z1495 93),(R Z5183 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2284 124),Z6118,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R Z6937 u16 16) u80 80),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,Z7364,(R u1 Z103 1)⟩,⟨(R Z985 u84 84),Z4527,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1786 u39 39),(R (R (R Z5369 u20 20) u84 84) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2513 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z298,Z3795,Z7557,Z298⟩,⟨Z1204,(R (R Z4785 u20 20) u84 84),Z1204,Z1204⟩,⟨(R u104 Z1966 104),Z5618,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2714 113),Z6554,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z498,Z4070,Z7776,Z498⟩,⟨Z1395,(R Z4998 u120 120),Z1395,Z1395⟩,⟨Z2197,Z5984,Z2197,Z2197⟩,⟨(R Z3020 u60 60),(R (R Z6781 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4266 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5231 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6170,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3337,(R (R Z7073 u16 16) u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3415,(R (R Z7191 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),(R (R Z4312 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1583 93),Z5292,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6228,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R Z165 u20 20),Z3644,(R (R Z7428 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1125,Z4595,Z1125,Z1125⟩,⟨Z1834,(R (R Z5411 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6416,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z347,Z3853,Z7638,Z347⟩,⟨(R u29 Z1255 29),(R Z4855 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5718,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2796,Z6638,Z2796,Z2796⟩⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,⟨Z1440,(R (R Z5078 u20 20) u84 84),Z1440,Z1440⟩,⟨Z2238,(R (R Z6042 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u124 Z3086 124),Z6827,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z7239,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4403,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z5323 u20 20) u84 84) u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2412 109),Z6280,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,(R (R Z7451 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1154,(R Z4678 u120 120),Z1154,Z1154⟩,⟨(R u104 Z1857 104),(R Z5495 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2588 49),Z6466,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u104 Z392 104),(R Z3958 u120 120),Z7670,(R u104 Z392 104)⟩,⟨Z1335,(R Z4917 u120 120),Z1335,Z1335⟩,⟨Z2133,(R Z5779 u120 120),Z2133,Z2133⟩,⟨(R u64 Z2849 64),Z6714,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z560,(R Z4174 u120 120),Z560,Z560⟩,⟨(R (R u29 Z1483 29) u61 61),Z5142,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2266 u60 60),Z6084,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6874,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7315,(R u65 Z69 65)⟩,⟨(R Z931 u84 84),Z4471,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,(R (R Z5351 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u49 Z2494 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z285,Z3741,(R (R Z7486 u16 16) u80 80),Z285⟩,⟨Z1183,Z4739,Z1183,Z1183⟩,⟨(R Z1945 u40 40),Z5566,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6518,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z475,Z4031,Z7715,Z475⟩,⟨Z1362,(R (R Z4947 u20 20) u84 84),Z1362,Z1362⟩,⟨Z2177,Z5958,Z2177,Z2177⟩,⟨Z2956,Z6761,Z2956,Z2956⟩⟩,⟨⟨(R Z587 u16 16),Z4231,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2290,Z6130,Z2290,Z2290⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6987,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7389,(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4535,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1791 u39 39),(R (R Z5376 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z321,Z3811,Z7573,Z321⟩,⟨Z1211,(R (R Z4789 u20 20) u84 84),Z1211,Z1211⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z5649 u120 120),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2744,Z6564,Z2744,Z2744⟩⟩,⟨⟨Z502,Z4078,Z7818,Z502⟩,⟨Z1403,Z5014,Z1403,Z1403⟩,⟨Z2210,Z5992,Z2210,Z2210⟩,⟨(R u124 Z3028 124),(R (R Z6786 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4274 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z5247,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,(R (R Z7078 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R (R Z7196 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z724,Z4334,Z724,Z724⟩,⟨(R u93 Z1593 93),Z5302,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2360 109),Z6242,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z174,Z3651,(R (R Z7434 u16 16) u80 80),Z174⟩,⟨Z1134,(R Z4607 u120 120),Z1134,Z1134⟩,⟨(R u104 Z1845 104),Z5434,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2554 113),Z6428,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z359,Z3861,Z7646,Z359⟩,⟨(R u93 Z1287 93),(R Z4864 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2069 104),(R Z5734 u120 120),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u103 Z2827 103),Z6648,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,Z4139,Z542,Z542⟩,⟨(R u124 Z1446 124),(R (R Z5083 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨(R u124 Z3093 124),Z6836,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z7246,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4427,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5334 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z247,Z3718,(R (R Z7458 u16 16) u80 80),Z247⟩,⟨Z1165,(R Z4694 u120 120),Z1165,Z1165⟩,⟨(R u104 Z1861 104),(R Z5517 u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u113 Z2602 113),Z6476,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,(R (R Z3986 u20 20) u84 84),Z7675,Z406⟩,⟨Z1347,Z4932,Z1347,Z1347⟩,⟨Z2152,(R Z5803 u120 120),Z2152,Z2152⟩,⟨(R u64 Z2858 64),Z6736,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z564,Z4202,Z564,Z564⟩,⟨(R u93 Z1487 93),(R Z5153 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2272,Z6092,Z2272,Z2272⟩,⟨(R Z3237 u61 61),(R (R Z6902 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7340,(R u1 Z89 1)⟩,⟨Z936,Z4491,Z936,Z936⟩,⟨Z1756,(R (R Z5357 u20 20) u84 84),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R (R Z6324 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3763,Z7507,Z290⟩,⟨Z1195,Z4750,Z1195,Z1195⟩,⟨Z1949,Z5576,Z1949,Z1949⟩,⟨(R (R Z2654 u20 20) u60 60),Z6533,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z483,Z4047,Z7735,Z483⟩,⟨Z1369,(R Z4962 u120 120),Z1369,Z1369⟩,⟨Z2183,Z5966,Z2183,Z2183⟩,⟨(R u124 Z2976 124),Z6768,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z594,Z4250,Z594,Z594⟩,⟨(R u29 Z1503 29),(R (R Z5202 u20 20) u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2303 45),Z6142,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3320,Z7019,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R (R Z7404 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1095,Z4550,Z1095,Z1095⟩,⟨(R u103 Z1809 103),(R (R Z5383 u20 20) u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2522,Z6366,Z2522,Z2522⟩⟩,⟨⟨Z329,Z3821,Z7592,Z329⟩,⟨Z1221,(R (R Z4794 u20 20) u84 84),Z1221,Z1221⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5668 u120 120),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2753,Z6578,Z2753,Z2753⟩⟩,⟨⟨Z506,Z4084,Z7827,Z506⟩,⟨Z1409,Z5020,Z1409,Z1409⟩,⟨Z2215,Z6004,Z2215,Z2215⟩,⟨(R u124 Z3032 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4280 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5254 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z6190,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,Z7112,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R (R Z7173 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z693 u16 16),(R (R Z4294 u20 20) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),Z5267,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6200,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z141,Z3632,(R (R Z7414 u16 16) u80 80),Z141⟩,⟨Z1114,Z4563,Z1114,Z1114⟩,⟨Z1821,(R (R Z5397 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2527 49),Z6390,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3841,Z7618,(R u103 Z336 103)⟩,⟨Z1241,(R Z4809 u120 120),Z1241,Z1241⟩,⟨(R u103 Z2019 103),(R Z5698 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6590,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z511,Z4098,Z511,Z511⟩,⟨Z1414,(R Z5047 u120 120),Z1414,Z1414⟩,⟨Z2223,Z6018,Z2223,Z2223⟩,⟨Z3038,Z6819,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,Z7208,(R u65 Z29 65)⟩,⟨Z767,Z4370,Z767,Z767⟩,⟨(R Z1627 u16 16),(R (R Z5314 u20 20) u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2386 45),Z6258,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3671,(R (R Z7440 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1143,Z4655,Z1143,Z1143⟩,⟨(R u104 Z1850 104),Z5464,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2575,Z6440,Z2575,Z2575⟩⟩,⟨⟨Z380,Z3875,Z7653,Z380⟩,⟨Z1309,(R Z4894 u120 120),Z1309,Z1309⟩,⟨(R u45 Z2084 45),Z5746,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),Z6666,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z548,Z4152,Z548,Z548⟩,⟨(R u124 Z1458 124),(R Z5098 u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2249,Z6064,Z2249,Z2249⟩,⟨(R (R u124 Z3101 124) u128 128),Z6849,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R (R Z7297 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z906 u20 20),Z4447,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5341 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6304 u16 16) u80 80),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨Z268,Z3726,(R (R Z7472 u16 16) u80 80),Z268⟩,⟨Z1175,(R Z4719 u120 120),Z1175,Z1175⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z6494,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4006,Z7692,(R u65 Z446 65)⟩,⟨Z1354,(R (R Z4939 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2164,(R Z5849 u120 120),Z2164,Z2164⟩,⟨(R Z2916 u61 61),Z6753,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z573,Z4211,Z573,Z573⟩,⟨(R u93 Z1492 93),(R Z5174 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2279,(R (R Z6110 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3263,(R (R Z6932 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7356,(R u1 Z100 1)⟩,⟨Z979,Z4515,Z979,Z979⟩,⟨Z1763,(R (R Z5364 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u113 Z2510 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z295,Z3774,Z7548,Z295⟩,⟨Z1200,Z4772,Z1200,Z1200⟩,⟨(R u104 Z1962 104),Z5608,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2687 49),Z6546,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z492,(R (R Z4058 u20 20) u84 84),Z7751,Z492⟩,⟨Z1389,Z4978,Z1389,Z1389⟩,⟨Z2188,Z5978,Z2188,Z2188⟩,⟨Z2999,Z6777,Z2999,Z2999⟩⟩,⟨⟨Z606,(R (R Z4260 u20 20) u84 84),Z606,Z606⟩,⟨(R u29 Z1508 29),Z5216,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z6154,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3327,(R (R Z7069 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3395,Z7185,(R u1 Z16 1)⟩,⟨Z714,(R (R (R Z4300 u20 20) u84 84) u120 120),Z714,Z714⟩,⟨(R u93 Z1580 93),Z5276,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2336 45),Z6216,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3639,(R (R Z7424 u16 16) u80 80),(R Z162 u20 20)⟩,⟨Z1121,Z4588,Z1121,Z1121⟩,⟨Z1828,(R (R Z5403 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2531 49),Z6410,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z343,Z3847,Z7634,Z343⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4845 u120 120),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5712,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R Z2785 u126 126),Z6630,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z522,(R Z4107 u120 120),Z522,Z522⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5069 u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u124 Z3080 124),Z6824,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7227,(R u65 Z34 65)⟩,⟨(R Z773 u80 80),Z4383,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u128 128),(R (R Z5320 u20 20) u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2409 109),Z6272,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z194,Z3677,(R (R Z7447 u16 16) u80 80),Z194⟩,⟨Z1147,Z4671,Z1147,Z1147⟩,⟨Z1854,(R Z5477 u120 120),Z1854,Z1854⟩,⟨(R u49 Z2579 49),Z6456,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3881,Z7667,(R u104 Z386 104)⟩,⟨Z1323,Z4906,Z1323,Z1323⟩,⟨(R u109 Z2116 109),(R Z5770 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z6690,Z2844,Z2844⟩⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,⟨(R u29 Z1474 29),Z5117,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2257,Z6076,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6864,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z7302 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z927,Z4466,Z927,Z927⟩,⟨Z1727,(R (R Z5346 u20 20) u84 84),Z1727,Z1727⟩,⟨(R u49 Z2490 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z281,Z3735,(R (R Z7480 u16 16) u80 80),Z281⟩,⟨Z1180,(R (R Z4735 u20 20) u84 84),Z1180,Z1180⟩,⟨Z1924,Z5541,Z1924,Z1924⟩,⟨Z2626,Z6508,Z2626,Z2626⟩⟩,⟨⟨Z465,Z4026,Z7702,Z465⟩,⟨Z1358,(R (R Z4943 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2173,(R Z5865 u120 120),Z2173,Z2173⟩,⟨(R u113 Z2934 113),Z6758,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z580,Z4226,Z580,Z580⟩,⟨(R u93 Z1496 93),(R Z5189 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2285 124),Z6120,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u64 Z3273 64),(R (R Z6941 u16 16) u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3582,Z7378,(R u1 Z104 1)⟩,⟨(R Z986 u84 84),Z4530,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1787 u39 39),(R (R Z5372 u20 20) u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2514 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z299,Z3797,Z7568,Z299⟩,⟨Z1205,(R (R Z4786 u20 20) u84 84),Z1205,Z1205⟩,⟨Z1969,(R Z5621 u120 120),Z1969,Z1969⟩,⟨(R u113 Z2720 113),Z6556,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z499,Z4071,Z7777,Z499⟩,⟨Z1396,Z5001,Z1396,Z1396⟩,⟨Z2198,Z5986,Z2198,Z2198⟩,⟨(R Z3021 u60 60),(R (R Z6782 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4270 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1528 93),Z5237,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6172,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,(R (R Z7075 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R (R Z7192 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z4313,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5294 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2356 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3645,(R (R Z7429 u16 16) u80 80),(R Z166 u20 20)⟩,⟨Z1127,Z4599,Z1127,Z1127⟩,⟨Z1838,(R (R (R Z5414 u20 20) u84 84) u120 120),Z1838,Z1838⟩,⟨(R u113 Z2551 113),Z6422,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z353,Z3854,Z7639,Z353⟩,⟨(R u29 Z1261 29),Z4858,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5719,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R Z2808 u39 39),Z6640,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z536,(R (R Z4126 u20 20) u84 84),Z536,Z536⟩,⟨Z1442,(R (R Z5079 u20 20) u84 84),Z1442,Z1442⟩,⟨Z2239,(R (R Z6044 u16 16) u80 80),Z2239,Z2239⟩,⟨(R u124 Z3087 124),Z6830,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z7241,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5328 u20 20) u84 84),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6282,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3712,(R (R Z7454 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1155,(R Z4679 u120 120),Z1155,Z1155⟩,⟨Z1858,(R Z5499 u120 120),Z1858,Z1858⟩,⟨(R u49 Z2589 49),Z6468,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3974,Z7671,(R u104 Z395 104)⟩,⟨Z1336,Z4920,Z1336,Z1336⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨(R u64 Z2851 64),(R (R Z6716 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z561,(R Z4175 u120 120),Z561,Z561⟩,⟨(R u93 Z1484 93),(R Z5144 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2268 u60 60),Z6086,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6875,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7321,(R u65 Z70 65)⟩,⟨(R Z932 u84 84),Z4475,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,(R (R Z5352 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z287,Z3756,Z7494,Z287⟩,⟨Z1184,Z4741,Z1184,Z1184⟩,⟨(R Z1946 u40 40),(R Z5568 u120 120),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2651 u20 20),Z6520,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z476,(R Z4034 u120 120),Z7723,Z476⟩,⟨Z1363,(R (R (R Z4948 u20 20) u84 84) u120 120),Z1363,Z1363⟩,⟨Z2179,Z5960,Z2179,Z2179⟩,⟨(R u62 Z2965 62),Z6762,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4235,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1500,(R (R Z5198 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6132,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3317,Z6989,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R (R Z7399 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z4536,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1796 103),(R (R Z5377 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6354,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3813,Z7574,(R Z322 u39 39)⟩,⟨Z1215,(R (R Z4790 u20 20) u84 84),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5659 u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u62 Z2748 62),Z6573,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z503,Z4079,Z7819,Z503⟩,⟨Z1406,Z5015,Z1406,Z1406⟩,⟨Z2211,Z5994,Z2211,Z2211⟩,⟨(R u124 Z3029 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z618,(R (R Z4275 u20 20) u84 84),Z618,Z618⟩,⟨(R u93 Z1534 93),Z5248,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3355,(R (R Z7080 u16 16) u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R (R Z7197 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),Z4342,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5303 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2362 109),Z6246,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z176,Z3652,(R (R Z7435 u16 16) u80 80),Z176⟩,⟨Z1135,Z4619,Z1135,Z1135⟩,⟨Z1846,Z5436,Z1846,Z1846⟩,⟨(R u113 Z2555 113),Z6432,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z365,Z3866,Z7647,Z365⟩,⟨(R u93 Z1292 93),Z4867,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 Z2071 104),Z5738,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2828,Z6656,Z2828,Z2828⟩⟩,⟨⟨Z543,Z4143,Z543,Z543⟩,⟨(R u124 Z1449 124),(R (R (R Z5084 u20 20) u84 84) u120 120),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2243,Z6054,Z2243,Z2243⟩,⟨(R u124 Z3094 124),Z6839,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7273,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4430,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5335 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z261,Z3719,(R (R Z7459 u16 16) u80 80),Z261⟩,⟨Z1166,(R Z4695 u120 120),Z1166,Z1166⟩,⟨(R u104 Z1862 104),Z5521,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2603 113),Z6478,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3988 u20 20) u84 84),Z7676,(R u1 Z408 1)⟩,⟨Z1348,(R Z4933 u120 120),Z1348,Z1348⟩,⟨Z2156,Z5806,Z2156,Z2156⟩,⟨(R Z2863 u40 40),Z6743,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z565,Z4203,Z565,Z565⟩,⟨(R u93 Z1488 93),Z5158,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2274 124),Z6094,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3258 u128 128),Z6912,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3566,Z7344,(R u1 Z90 1)⟩,⟨(R Z957 u20 20),Z4495,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1759,(R (R Z5358 u20 20) u84 84),Z1759,Z1759⟩,⟨(R u113 Z2506 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3765,Z7524,Z291⟩,⟨Z1196,Z4758,Z1196,Z1196⟩,⟨(R Z1950 u40 40),(R Z5577 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2662 124),Z6534,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z486,Z4050,Z7736,Z486⟩,⟨Z1380,Z4965,Z1380,Z1380⟩,⟨Z2184,Z5968,Z2184,Z2184⟩,⟨(R u124 Z2986 124),Z6770,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z595,Z4251,Z595,Z595⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5203 u20 20) u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2308 45),Z6144,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3321,Z7027,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R (R Z7405 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1102,Z4551,Z1102,Z1102⟩,⟨(R u103 Z1810 103),(R (R Z5384 u20 20) u84 84),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3823,Z7600,(R u103 Z330 103)⟩,⟨(R Z1224 u20 20),(R (R (R Z4795 u20 20) u84 84) u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5674,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u62 Z2754 62),Z6580,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z507,Z4086,Z7833,Z507⟩,⟨Z1410,(R Z5025 u120 120),Z1410,Z1410⟩,⟨Z2217,Z6008,Z2217,Z2217⟩,⟨(R u124 Z3033 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4286 u20 20) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2328 109),Z6192,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,Z7153,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3385,Z7175,(R u1 Z10 1)⟩,⟨(R Z694 u16 16),(R (R Z4295 u20 20) u84 84),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z5270,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6206,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z146,Z3633,(R (R Z7416 u16 16) u80 80),Z146⟩,⟨Z1117,Z4564,Z1117,Z1117⟩,⟨Z1822,(R (R Z5398 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2528 49),Z6402,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3842,Z7623,Z340⟩,⟨(R (R Z1249 u84 84) u120 120),Z4812,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u103 Z2021 103),Z5708,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6592,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z512,Z4099,Z512,Z512⟩,⟨Z1416,(R Z5053 u120 120),Z1416,Z1416⟩,⟨Z2224,Z6020,Z2224,Z2224⟩,⟨Z3043,Z6820,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z7209,(R u65 Z30 65)⟩,⟨Z768,Z4378,Z768,Z768⟩,⟨Z1637,(R (R Z5316 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u45 Z2394 45),Z6260,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3672,(R (R Z7442 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1144,(R Z4658 u120 120),Z1144,Z1144⟩,⟨(R u104 Z1851 104),(R Z5469 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z382,Z3876,Z7654,Z382⟩,⟨Z1318,Z4897,Z1318,Z1318⟩,⟨(R u45 Z2089 45),(R Z5749 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2835 u120 120),Z6668,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z550,Z4155,Z550,Z550⟩,⟨(R Z1460 u84 84),Z5101,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2251,Z6066,Z2251,Z2251⟩,⟨(R u124 Z3102 124),Z6850,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R (R Z7298 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z907 u20 20),Z4451,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1712,(R (R Z5342 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u104 Z2466 104),(R (R Z6306 u16 16) u80 80),(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z270,Z3729,(R (R Z7474 u16 16) u80 80),Z270⟩,⟨Z1177,(R Z4720 u120 120),Z1177,Z1177⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5532,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),Z6496,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4007,Z7694,(R u65 Z447 65)⟩,⟨Z1355,(R (R Z4940 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2166,(R Z5853 u120 120),Z2166,Z2166⟩,⟨(R u113 Z2921 113),Z6754,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z574,Z4215,Z574,Z574⟩,⟨(R u93 Z1493 93),(R Z5179 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2280 124),(R (R Z6112 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6934 u16 16) u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,Z7357,(R u1 Z101 1)⟩,⟨(R Z983 u84 84),Z4519,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1765,(R (R Z5367 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z296,Z3793,Z7549,Z296⟩,⟨Z1201,Z4783,Z1201,Z1201⟩,⟨(R u104 Z1963 104),Z5610,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2708 113),Z6548,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z496,Z4062,Z7752,Z496⟩,⟨Z1391,Z4981,Z1391,Z1391⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z3011,(R (R Z6779 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z607,(R (R Z4262 u20 20) u84 84),Z607,Z607⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5218 u120 120),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R (R Z7070 u16 16) u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3399,(R (R Z7188 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z715,(R (R Z4310 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1581 93),Z5279,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6218,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z163,Z3641,(R (R Z7425 u16 16) u80 80),Z163⟩,⟨Z1122,Z4593,Z1122,Z1122⟩,⟨Z1832,(R (R (R Z5404 u20 20) u84 84) u120 120),Z1832,Z1832⟩,⟨(R u49 Z2532 49),Z6412,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3849,Z7636,(R u103 Z344 103)⟩,⟨(R (R Z1253 u84 84) u120 120),Z4849,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5713 u120 120),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6632,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z524,Z4118,Z524,Z524⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5073 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2236,Z6034,Z2236,Z2236⟩,⟨(R u124 Z3081 124),Z6825,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7232,Z35⟩,⟨(R Z774 u80 80),Z4385,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5321 u20 20) u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6276,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3707,(R (R Z7448 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1148,Z4672,Z1148,Z1148⟩,⟨(R u104 Z1855 104),Z5480,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2586 49),Z6458,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u104 Z389 104),Z3883,Z7668,(R u104 Z389 104)⟩,⟨Z1327,Z4907,Z1327,Z1327⟩,⟨(R u109 Z2121 109),Z5773,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2845 64),Z6692,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z557,Z4167,Z557,Z557⟩,⟨(R u29 Z1475 29),Z5121,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2260,Z6078,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6866,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R (R Z7303 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z929,Z4467,Z929,Z929⟩,⟨Z1735,(R (R Z5347 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2491 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z282,Z3737,(R (R Z7481 u16 16) u80 80),Z282⟩,⟨Z1181,Z4736,Z1181,Z1181⟩,⟨Z1930,(R Z5547 u120 120),Z1930,Z1930⟩,⟨Z2628,Z6512,Z2628,Z2628⟩⟩,⟨⟨Z471,Z4027,Z7713,Z471⟩,⟨Z1359,(R (R Z4945 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2175,Z5954,Z2175,Z2175⟩,⟨Z2942,Z6759,Z2942,Z2942⟩⟩,⟨⟨Z581,Z4227,Z581,Z581⟩,⟨(R u93 Z1497 93),(R (R Z5193 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2287 124),Z6122,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R (R Z6944 u16 16) u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3585,Z7379,(R u65 Z115 65)⟩,⟨Z988,Z4531,Z988,Z988⟩,⟨(R Z1788 u39 39),(R (R Z5373 u20 20) u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2515 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z300,Z3799,Z7571,Z300⟩,⟨Z1209,(R (R Z4787 u20 20) u84 84),Z1209,Z1209⟩,⟨Z1975,(R Z5639 u120 120),Z1975,Z1975⟩,⟨Z2731,Z6558,Z2731,Z2731⟩⟩,⟨⟨Z500,Z4074,Z7779,Z500⟩,⟨Z1400,(R Z5008 u120 120),Z1400,Z1400⟩,⟨Z2199,Z5988,Z2199,Z2199⟩,⟨(R Z3023 u60 60),(R (R Z6783 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4272 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1529 93),Z5241,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R (R Z7076 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,(R (R Z7193 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),Z4315,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z5298,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3647,(R (R Z7430 u16 16) u80 80),(R Z167 u20 20)⟩,⟨Z1132,Z4603,Z1132,Z1132⟩,⟨(R Z1839 u40 40),Z5418,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2552 113),Z6424,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z354,Z3855,Z7643,Z354⟩,⟨(R u93 Z1281 93),Z4859,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z5721 u120 120),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R Z2810 u39 39),Z6641,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z539,(R (R Z4128 u20 20) u84 84),Z539,Z539⟩,⟨(R u124 Z1443 124),(R (R Z5081 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2240,Z6046,Z2240,Z2240⟩,⟨(R u124 Z3088 124),Z6832,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z7242,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4423,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5329 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2420 109),Z6284,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3715,(R (R Z7455 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1158,(R Z4680 u120 120),Z1158,Z1158⟩,⟨Z1859,(R Z5505 u120 120),Z1859,Z1859⟩,⟨(R u49 Z2590 49),Z6470,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u104 Z398 104),Z3978,Z7673,(R u104 Z398 104)⟩,⟨Z1344,(R (R Z4921 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2150,(R Z5785 u120 120),Z2150,Z2150⟩,⟨Z2853,Z6731,Z2853,Z2853⟩⟩,⟨⟨Z562,Z4187,Z562,Z562⟩,⟨(R u93 Z1485 93),Z5148,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2269,Z6088,Z2269,Z2269⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6886 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,Z7333,(R u65 Z71 65)⟩,⟨(R Z933 u84 84),Z4486,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,(R (R Z5353 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u49 Z2498 49),(R (R Z6321 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z288,Z3758,Z7496,Z288⟩,⟨Z1190,Z4744,Z1190,Z1190⟩,⟨(R Z1947 u40 40),Z5572,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6524,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z478,(R Z4035 u120 120),Z7724,Z478⟩,⟨Z1366,(R (R Z4951 u20 20) u84 84),Z1366,Z1366⟩,⟨Z2180,Z5962,Z2180,Z2180⟩,⟨(R Z2970 u60 60),(R (R Z6764 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4238 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5199 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z6134,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,Z6996,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R (R Z7401 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R Z4538 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1798 103),(R (R (R Z5378 u20 20) u84 84) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2519 113),Z6358,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3816,Z7581,(R Z323 u39 39)⟩,⟨Z1216,(R (R Z4792 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5662,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u62 Z2749 62),Z6574,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z504,Z4082,Z7823,Z504⟩,⟨Z1407,Z5016,Z1407,Z1407⟩,⟨Z2212,Z5996,Z2212,Z2212⟩,⟨(R u124 Z3030 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4276 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z5249,Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6186,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,Z7100,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R (R Z7199 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4350,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2364 109),Z6248,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z182,Z3653,(R (R Z7437 u16 16) u80 80),Z182⟩,⟨Z1137,Z4620,Z1137,Z1137⟩,⟨Z1847,(R Z5439 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z6434,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3868,Z7648,(R (R Z375 u16 16) u40 40)⟩,⟨(R u93 Z1293 93),(R Z4872 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u104 Z2074 104),(R Z5739 u120 120),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u103 Z2830 103),Z6658,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z544,Z4146,Z544,Z544⟩,⟨Z1451,Z5092,Z1451,Z1451⟩,⟨Z2244,Z6056,Z2244,Z2244⟩,⟨(R u124 Z3098 124),Z6841,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7278,(R u1 Z43 1)⟩,⟨Z883,Z4431,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5336 u20 20) u84 84) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2424 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z262,Z3721,(R (R Z7468 u16 16) u80 80),Z262⟩,⟨Z1167,(R Z4696 u120 120),Z1167,Z1167⟩,⟨(R u104 Z1863 104),Z5522,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2604 113),Z6480,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3990,Z7678,(R u65 Z434 65)⟩,⟨Z1349,Z4936,Z1349,Z1349⟩,⟨Z2157,(R Z5807 u120 120),Z2157,Z2157⟩,⟨Z2893,Z6748,Z2893,Z2893⟩⟩,⟨⟨Z567,Z4206,Z567,Z567⟩,⟨(R u93 Z1489 93),Z5159,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2275,Z6102,Z2275,Z2275⟩,⟨(R Z3259 u128 128),Z6921,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,Z7346,(R u1 Z91 1)⟩,⟨(R Z959 u20 20),(R Z4498 u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1760,(R (R (R Z5359 u20 20) u84 84) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2507 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z292,Z3767,Z7526,Z292⟩,⟨Z1197,(R Z4764 u120 120),Z1197,Z1197⟩,⟨(R u104 Z1951 104),(R Z5583 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u124 Z2668 124),Z6536,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z488,Z4051,Z7748,Z488⟩,⟨Z1381,Z4967,Z1381,Z1381⟩,⟨Z2185,(R (R Z5970 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z2987 124),Z6772,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z599,(R (R Z4254 u20 20) u84 84),Z599,Z599⟩,⟨(R u29 Z1505 29),(R (R (R Z5204 u20 20) u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6146,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3323,(R (R Z7038 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R (R Z7406 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1107,Z4555,Z1107,Z1107⟩,⟨Z1815,(R (R Z5385 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z6374,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z331,Z3825,Z7613,Z331⟩,⟨Z1229,(R (R Z4798 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5693,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2757,Z6584,Z2757,Z2757⟩⟩,⟨⟨Z508,Z4087,Z7834,Z508⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨Z2218,Z6012,Z2218,Z2218⟩,⟨(R u124 Z3034 124),Z6801,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4288 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5258,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2329,Z6194,Z2329,Z2329⟩,⟨Z3375,Z7154,Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30996 ok30996)
