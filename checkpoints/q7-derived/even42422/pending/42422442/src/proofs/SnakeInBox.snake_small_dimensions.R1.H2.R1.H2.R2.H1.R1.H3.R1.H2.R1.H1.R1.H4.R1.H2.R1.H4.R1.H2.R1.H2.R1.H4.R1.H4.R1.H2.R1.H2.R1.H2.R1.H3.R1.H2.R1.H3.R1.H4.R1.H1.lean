import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s41526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13798732086116386390070) (lf 7969732107153134878732) (lf 57349)) (node (lf 1286173) (lf 819744752848519196) (lf 9076861048134287851600) (lf 1286173)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493385) (lf 936833944576983060) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 10268778631) (lf 17249067249) (lf 6789077440436839301140) (lf 10268778631)) (node (lf 99517413499013) (lf 1008892084880637968) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 8855256906177794457646) (lf 8523358271) (lf 8523358271)) (node (lf 123710025179345) (lf 1044926383417786406) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 26939175854089) (lf 3391789) (lf 8781587010278994346006) (lf 26939175854089)) (node (lf 90673421238059478307651620) (lf 1144030862041055248) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874766045320) (lf 9371954901322555981888) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577781927) (lf 1153035864219058256) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517546408279848181766) (lf 3195235) (lf 9076590809066900946982) (lf 84023517546408279848181766)) (node (lf 11879702701) (lf 9371657643955939688476) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 1153059502443986952) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 7674521149379438624776) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1335435) (lf 16577896665) (lf 9076861010750892507148) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 1144009973803499566) (lf 9076861061328427384936) (lf 86441664369572064459407374)) (node (lf 12416639129) (lf 109961766567966) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 1130494776001740822) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3293443) (lf 9445471637450629873684) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 810742494416699408) (lf 100617059360903) (lf 100617059360903)) (node (lf 9371810785588483047582) (lf 123156980039726) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876647) (lf 936845489918836784) (lf 876647) (lf 876647))) (node (node (lf 1204243) (lf 3408183) (lf 6494001601647080685604) (lf 1204243)) (node (lf 8707655931444491223180) (lf 6346391613663047041048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 139651667968076) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 1130534363923857512) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 3342703) (lf 8560118009296671146032) (lf 7895918115861830975622)) (node (lf 16308936883) (lf 6715425576528734748700) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109332) (lf 1130522263121756172) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926083956785) (lf 8707655911099364409352) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 11074084997) (lf 17248755897) (lf 9445471634152094990350) (lf 11074084997)) (node (lf 1946361873) (lf 1008916278633300040) (lf 1946361873) (lf 1946361873)) (node (lf 1564861) (lf 95669054717996) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1130538756467507222) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835717) (lf 3260687) (lf 8781623037976501747732) (lf 112711552835717)) (node (lf 12416491657) (lf 11677319184) (lf 12416491657) (lf 12416491657)) (node (lf 5704884297) (lf 117659824472116) (lf 5704884297) (lf 5704884297)) (node (lf 1876069) (lf 1153018272033013808) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3473729) (lf 9002803831672416895012) (lf 99516071190675)) (node (lf 91277957943850287122137102) (lf 6715425574329711493144) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040681615) (lf 698134917183275016) (lf 16040681615) (lf 16040681615)) (node (lf 130307497500845) (lf 1108016360619688046) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677893641) (lf 3187075) (lf 8707908134668730171440) (lf 1677893641)) (node (lf 134702591025301) (lf 9371810766343270563868) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1130493675953225742) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419347121) (lf 9445669789237164769288) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 10134610055) (lf 115457138711704186634616894) (lf 8560226076996030562318) (lf 10134610055)) (node (lf 1351843) (lf 918817891967762448) (lf 1351843) (lf 1351843)) (node (lf 1548349) (lf 112161729380396) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1071946881670430756) (lf 15101321431) (lf 15101321431))) (node (node (lf 9961448981879765196810) (lf 3473695) (lf 7674593214670058078230) (lf 9961448981879765196810)) (node (lf 11745468587) (lf 1008911876090232848) (lf 11745468587) (lf 11745468587)) (node (lf 5436416009) (lf 9371900852629469298742) (lf 5436416009) (lf 5436416009)) (node (lf 16443547813) (lf 1107986671322202139) (lf 16443547813) (lf 16443547813))) (node (node (lf 7822230218758660702340) (lf 3342673) (lf 8560262117887677497380) (lf 7822230218758660702340)) (node (lf 1450033) (lf 112160387203096) (lf 1450033) (lf 1450033)) (node (lf 12396716473473078755400) (lf 1130504670667014152) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 7969633025762309292040) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094446217) (lf 98966985670672) (lf 8707836081472738623544) (lf 101715094446217)) (node (lf 65424633159703) (lf 123155772080156) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 1071941932995690510) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007157) (lf 7969633027961332547596) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 90119) (lf 17114783987) (lf 7969786150348663422988) (lf 90119)) (node (lf 121506572181645) (lf 864780749256523806) (lf 8707908156658962727000) (lf 121506572181645)) (node (lf 11511056563710617616408) (lf 8264961087021922041886) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 14564368537) (lf 1044920335634071572) (lf 14564368537) (lf 14564368537))) (node (node (lf 110511187370117) (lf 141304358772929) (lf 8707538824106122330132) (lf 110511187370117)) (node (lf 30239724199943) (lf 774706000279355408) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 8265006131814288850990) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 1071947981182058534) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44533509398543) (lf 3408175) (lf 8560262110191096102934) (lf 44533509398543)) (node (lf 95119232770189) (lf 15033171984) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663115) (lf 8855355999663247949896) (lf 1663115) (lf 1663115)) (node (lf 1621357445551800420) (lf 1062968269717995608) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 87421443301511) (lf 3211625) (lf 8707800042780114944038) (lf 87421443301511)) (node (lf 16174686383) (lf 7084324429206577840156) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 698140415009931276) (lf 1744981) (lf 1744981)) (node (lf 62129856913457) (lf 8781325793804024987656) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 872488965) (lf 17249001657) (lf 6493929531958414721038) (lf 872488965)) (node (lf 999903581552459918) (lf 954862087988478004) (lf 9445804952201567518828) (lf 999903581552459918)) (node (lf 106115288703129) (lf 116558836432926) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 936833944711200790) (lf 1827027) (lf 1827027))) (node (node (lf 42334217674763) (lf 3482023) (lf 8707655917696434176020) (lf 42334217674763)) (node (lf 12416508069) (lf 954857684640038928) (lf 12416508069) (lf 12416508069)) (node (lf 8657575993) (lf 7822239241346715402292) (lf 8657575993) (lf 8657575993)) (node (lf 13060808272824844976162) (lf 1044931880975925296) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 12013707411) (lf 3211577) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 1433647) (lf 7822131139562495524888) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 139652204838996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 1153059508886437992) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 9445561724836340236336) (lf 7896026205551422750854)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1071941932861472780) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225898279995991730552880) (lf 9445525674049088651272) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 738671712145571973) (lf 1153056760913395896) (lf 6789194530728616263694) (lf 738671712145571973)) (node (lf 6509797393) (lf 14362632278) (lf 6509797393) (lf 6509797393)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 792723704772952100) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828891447050372) (lf 3424531) (lf 9445804903823055896596) (lf 918828891447050372)) (node (lf 15637881009) (lf 954862082686615568) (lf 15637881009) (lf 15637881009)) (node (lf 1459221260487163908) (lf 7896071254737473241142) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7047258149) (lf 1130517868027969592) (lf 7047258149) (lf 7047258149))) (node (node (lf 86321931657349) (lf 3195205) (lf 7969822192339821985828) (lf 86321931657349)) (node (lf 131403519221903) (lf 8264961083723387158552) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 698139315229851656) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1080994218401956012) (lf 1130538762775740532) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 48929945329673) (lf 3383707) (lf 8781713125362212110384) (lf 48929945329673)) (node (lf 9002857885867424759972) (lf 109961632350236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 1130500273023090702) (lf 14967038103) (lf 14967038103)) (node (lf 9445818464107210014896) (lf 9076770936559321677832) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 1237127) (lf 141304358887615) (lf 9445669792535699652622) (lf 1237127)) (node (lf 1351717) (lf 1080947480969019408) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 8855446056262632734764) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1107975678689460260) (lf 1827031) (lf 1827031))) (node (node (lf 10671480971) (lf 3195173) (lf 7674638250666331865110) (lf 10671480971)) (node (lf 15772016811) (lf 918844280247222288) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 139650191573046) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 972891879123910736) (lf 7986815079) (lf 7986815079))) (node (node (lf 17044108140563) (lf 3211609) (lf 9445705833427346587684) (lf 17044108140563)) (node (lf 35737416622097) (lf 123155503644696) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206733) (lf 1130522262853320712) (lf 15101206733) (lf 15101206733)) (node (lf 17114734831) (lf 6493920521460625080328) (lf 17114734831) (lf 17114734831))) (node (node (lf 828746454143238280) (lf 112155286593552) (lf 9445795916415010439224) (lf 828746454143238280)) (node (lf 101717107859607) (lf 139648446742556) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 1107970730014720014) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13724904574675183108148) (lf 6051198665889813790732) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1106053) (lf 17114783959) (lf 7674674273965792755724) (lf 1106053)) (node (lf 990895282651873420) (lf 864785697394393132) (lf 8781713147352444665944) (lf 990895282651873420)) (node (lf 1405158271937314840) (lf 7896071241543333707806) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 14564270233) (lf 1071941933398343700) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 141303419248833) (lf 6125057704176870785044) (lf 1138699)) (node (lf 10847144907794593103878) (lf 900806791724777488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 8855337970971087274030) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942040) (lf 1107976778201088038) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 3288473613) (lf 3178801) (lf 8707908120375079010326) (lf 3288473613)) (node (lf 130304007577765) (lf 6346382606463792283672) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996941) (lf 123158724870216) (lf 5167996941) (lf 5167996941)) (node (lf 1621357445551784008) (lf 1130537661385048152) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 118207768879239) (lf 3342697) (lf 8781623047872106397734) (lf 118207768879239)) (node (lf 132504104607917) (lf 94568469331996) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433429) (lf 1130494775330652172) (lf 7852433429) (lf 7852433429)) (node (lf 62129722695761) (lf 7674584199774221926408) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1409392645) (lf 17248985321) (lf 6493992582353198022670) (lf 1409392645)) (node (lf 4362330141) (lf 900819991971561526) (lf 4362330141) (lf 4362330141)) (node (lf 12416622745) (lf 9371954882630858309662) (lf 12416622745) (lf 12416622745)) (node (lf 1728715) (lf 1044920335768289302) (lf 1728715) (lf 1728715))) (node (node (lf 42334217805837) (lf 3227913) (lf 8560117993903508357140) (lf 42334217805837)) (node (lf 11879637129) (lf 810743593928343568) (lf 11879637129) (lf 11879637129)) (node (lf 141300197744817) (lf 7822284277342989189172) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876131) (lf 1062946277337956400) (lf 1876131) (lf 1876131))) (node (node (lf 14161436819) (lf 3391803) (lf 9076545771971115532324) (lf 14161436819)) (node (lf 25841409253391) (lf 6715389545532692463640) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730827) (lf 131956428636256) (lf 16040730827) (lf 16040730827)) (node (lf 13429734148749317144652) (lf 1130537662727225452) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 31337759301653) (lf 3162487) (lf 8781587024572645507120) (lf 31337759301653)) (node (lf 31339638464533) (lf 100066027552796) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856315822102) (lf 1107970729880502284) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 132507192107185) (lf 8707691939896383438856) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617319431) (lf 2056315) (lf 8707655914397899292686) (lf 2617319431)) (node (lf 6510092313) (lf 702645106632753168) (lf 6510092313) (lf 6510092313)) (node (lf 2056383) (lf 8855301941074556616748) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 936838892849070116) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3277079) (lf 6789140491931134230550) (lf 1171471)) (node (lf 1044936280432230564) (lf 954863182198259728) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15503909065) (lf 8265042165009354391606) (lf 15503909065) (lf 15503909065)) (node (lf 958565) (lf 1044936275599491099) (lf 958565) (lf 958565))) (node (node (lf 117108257235077) (lf 3342661) (lf 9445561718239270469668) (lf 117108257235077)) (node (lf 131404458746023) (lf 7379562404179991855128) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 738675560167014408) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574823) (lf 6789032397843495747592) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5973155865) (lf 3506559) (lf 9445804919216218685488) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 9371864809538799108124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 936833944174329870) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 9445777875628221857800) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 40133852209159) (lf 9445881521099733975230) (lf 9076770939857856561166) (lf 40133852209159)) (node (lf 10773348923200854310916) (lf 774704900767711248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 7822230230848925761582) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 792724804284579878) (lf 1826975) (lf 1826975))) (node (node (lf 11745222791) (lf 3326245) (lf 7674674279463350894614) (lf 11745222791)) (node (lf 24741897609229) (lf 13422362640) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564335817) (lf 112163071557696) (lf 14564335817) (lf 14564335817)) (node (lf 7986798631) (lf 1062963871671484496) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650327059) (lf 3440987) (lf 9076843009546522525732) (lf 30238650327059)) (node (lf 62126769446957) (lf 6346391615862070296604) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079633) (lf 1130533257969762312) (lf 16175079633) (lf 16175079633)) (node (lf 140203773485231) (lf 8559955857719852957704) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 972878684850651272) (lf 734173610880778264) (lf 8707836094666878156880) (lf 972878684850651272)) (node (lf 135801968320663) (lf 94568603549726) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 738675560972320788) (lf 14564384981) (lf 14564384981)) (node (lf 16443547829) (lf 8707529812508821061644) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138823) (lf 16577650871) (lf 8707800028486463782924) (lf 1138823)) (node (lf 6375596055) (lf 900815593925050414) (lf 9445804941206451241048) (lf 6375596055)) (node (lf 12416639157) (lf 9371810767442782191646) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 1153059503249293332) (lf 778315) (lf 778315))) (node (node (lf 11476770955) (lf 3195139) (lf 7969732111551181389844) (lf 11476770955)) (node (lf 11745419399) (lf 1080950779503951888) (lf 11745419399) (lf 11745419399)) (node (lf 17114325175) (lf 8855392014166615818286) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 828759092217905179) (lf 843877) (lf 843877))) (node (node (lf 5435957257) (lf 3309873) (lf 8781713111068560949270) (lf 5435957257)) (node (lf 130304812884133) (lf 8264843990133075312664) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315496973) (lf 117661435084876) (lf 7315496973) (lf 7315496973)) (node (lf 1908965) (lf 1153059507812696152) (lf 1908965) (lf 1908965))) (node (node (lf 100615985488007) (lf 3162479) (lf 9076861025044543668262) (lf 100615985488007)) (node (lf 3691421747) (lf 7822203199355556839452) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722499121) (lf 9445480638052814864392) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 172037) (lf 16443580601) (lf 8560027918612425900046) (lf 172037)) (node (lf 6509813785) (lf 1008911880586788928) (lf 6509813785) (lf 6509813785)) (node (lf 1515673) (lf 7527055302971760164908) (lf 1515673) (lf 1515673)) (node (lf 1663131) (lf 1071941933532561430) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093899) (lf 3195149) (lf 7969930269934786052116) (lf 112710479093899)) (node (lf 15637733513) (lf 918829986595848208) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231151800) (lf 112162266251316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 1098975076504469552) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3522875) (lf 7969786163542802956324) (lf 46731190542357)) (node (lf 91276186993368266130636814) (lf 6715398552731947221016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1712271) (lf 96767426125872) (lf 1712271) (lf 1712271)) (node (lf 130307900154029) (lf 1130538762238869612) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5972893719) (lf 3277175) (lf 8707836077074692112432) (lf 5972893719)) (node (lf 93091568025198314593337364) (lf 7822284264148849655836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748119) (lf 698139315632504846) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419363505) (lf 7969930263337716285448) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 9597689991) (lf 2056427) (lf 7674674275065304383502) (lf 9597689991)) (node (lf 10625756967207314849808) (lf 810731499300257808) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1400987) (lf 8855337969871575646252) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079))) (node (node (lf 25840603750411) (lf 3391773) (lf 8781388851895389683734) (lf 25840603750411)) (node (lf 1044936280432214152) (lf 900825483422728208) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 126458200129670) (lf 8855355989767643299894) (lf 126458200129670) (lf 126458200129670)) (node (lf 16443580645) (lf 1130533261190987832) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136348821) (lf 3211601) (lf 8781587017975575740452) (lf 117110136348821)) (node (lf 8781442908838841073806) (lf 105563317338136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 792718755695558664) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995246) (lf 9445363544462503018504) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119307280507029) (lf 89620666875920) (lf 8560226100085774745656) (lf 119307280507029)) (node (lf 31339772698647) (lf 9371900838335818137628) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1044920335231418382) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577880275) (lf 9445804897225986129928) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9740205138888510980100) (lf 70927023743073) (lf 9076861011850404134926) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 864776894657298448) (lf 15369347237) (lf 15369347237)) (node (lf 12684992669) (lf 7527091332868290822190) (lf 12684992669) (lf 12684992669)) (node (lf 6510288977) (lf 936839992360697894) (lf 6510288977) (lf 6510288977))) (node (node (lf 1140973581) (lf 3260711) (lf 9445561710542689075222) (lf 1140973581)) (node (lf 59926672416781) (lf 1144026463994478608) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270217) (lf 116561118134336) (lf 14564270217) (lf 14564270217)) (node (lf 15638257831) (lf 1098992668690514000) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832446984199) (lf 3375457) (lf 7674638259462424887334) (lf 47832446984199)) (node (lf 11216124835161333678124) (lf 7822131141761518780444) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 1130537656016338952) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 9445399573259522048008) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286299) (lf 10939990040) (lf 9445705857616602398800) (lf 1286299)) (node (lf 9076626847213796245654) (lf 6715425577628246376478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509721) (lf 792718756500865044) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975260759) (lf 6125057699778824273932) (lf 69826975260759) (lf 69826975260759)))))) (node (node (node (node (node (lf 90117) (lf 13798732086116386258998) (lf 8560027917512914272268) (lf 90117)) (node (lf 1946329101) (lf 864780749122306076) (lf 9445795929609149972560) (lf 1946329101)) (node (lf 31339772813337) (lf 7084369466302363254814) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 1130517865612050452) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187370119) (lf 17249067233) (lf 7674521155976508391444) (lf 110511187370119)) (node (lf 125906229502117) (lf 1080949679992307728) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 100067235512366) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1130531060959739942) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898505) (lf 3457325) (lf 9002947939163911618582) (lf 44531361898505)) (node (lf 90673421238059478307651596) (lf 1080981565829988368) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679563) (lf 131954281152576) (lf 1679563) (lf 1679563)) (node (lf 1892519) (lf 1153059507275825232) (lf 1892519) (lf 1892519))) (node (node (lf 87421443301523) (lf 3228003) (lf 9445525690541763067942) (lf 87421443301523)) (node (lf 106114751783085) (lf 6420241642551826022428) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 698136016963354636) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946225) (lf 7969669054559328321544) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1335443) (lf 16577896633) (lf 6051198666989325418510) (lf 1335443)) (node (lf 855771350710796430) (lf 819754099167117364) (lf 9445795942803289505896) (lf 855771350710796430)) (node (lf 1515703) (lf 8265060166213724373022) (lf 1515703) (lf 1515703)) (node (lf 1810635) (lf 792718756635082774) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3318163) (lf 6789194534027151147028) (lf 1155085)) (node (lf 127005875364007) (lf 864785690750451728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 131953073193006) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1130517867491098672) (lf 942183) (lf 942183))) (node (node (lf 1543675923) (lf 3424567) (lf 6789149506826970382372) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 6715326495137909162008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472298815690) (lf 117661971955796) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449976939) (lf 1099005862830047336) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900690) (lf 3375473) (lf 8707691961886615994416) (lf 7896026205551489900690)) (node (lf 12282388627) (lf 7084360458003596869660) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 1044920335097200652) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 111225898279995991999184944) (lf 8781442887394336833544) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 10000375941) (lf 15638143161) (lf 6494001589552452780046) (lf 10000375941)) (node (lf 4362313753) (lf 1080973872671359048) (lf 4362313753) (lf 4362313753)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1153059503383511062) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552966797) (lf 3293455) (lf 9445705824631253565460) (lf 112711552966797)) (node (lf 15637880997) (lf 819754091852234768) (lf 15637880997) (lf 15637880997)) (node (lf 1459221260487196744) (lf 123157382692916) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7315726437) (lf 1153059505128341552) (lf 7315726437) (lf 7315726437))) (node (node (lf 117108257235091) (lf 3522881) (lf 9076590807967389319204) (lf 117108257235091)) (node (lf 97318524477583) (lf 7084360455804573614104) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958111) (lf 1130480481410842632) (lf 1958111) (lf 1958111)) (node (lf 1080994218402152652) (lf 1130538762373087342) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3825410069) (lf 3219847) (lf 8781695110963702595632) (lf 3825410069)) (node (lf 134702859460757) (lf 7527172387765978988572) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577650899) (lf 747682759824424974) (lf 16577650899) (lf 16577650899)) (node (lf 132507057660081) (lf 8560262102494514708488) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 11208351879) (lf 115457138711704186097745982) (lf 8707800029585975410702) (lf 11208351879)) (node (lf 1368227) (lf 954846689523597328) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 9371864818334892130348) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1130534359360454692) (lf 1843423) (lf 1843423))) (node (node (lf 9961448981879765196806) (lf 3490079) (lf 8560036930209727168534) (lf 9961448981879765196806)) (node (lf 11611234443) (lf 1080969471201902608) (lf 11611234443) (lf 11611234443)) (node (lf 7047159881) (lf 117659958689846) (lf 7047159881) (lf 7047159881)) (node (lf 1099008067021611172) (lf 1130538758749208632) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 8707836070477622345764) (lf 7822230220957683957892)) (node (lf 35737416622125) (lf 116558433779736) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632368042000) (lf 936833943771676680) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16175194347) (lf 8707502788712033533960) (lf 16175194347) (lf 16175194347))) (node (node (lf 119307280490633) (lf 100066497314832) (lf 8781623057767711047736) (lf 119307280490633)) (node (lf 93696104730989123407855654) (lf 9371954881531346681884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 1130534357884059662) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1675403390463279188) (lf 8559928838321111941132) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 155659) (lf 16577880279) (lf 8707655913298387664908) (lf 155659)) (node (lf 846763051944411276) (lf 1008895937332641822) (lf 8781695132953935151192) (lf 846763051944411276)) (node (lf 1405158271937331252) (lf 100066161770526) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272265) (lf 1130531059751780372) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490004101) (lf 17248952545) (lf 8781325800401094754324) (lf 13490004101)) (node (lf 56628540203047) (lf 783713199668314128) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341855) (lf 8855301942174068244526) (lf 8523341855) (lf 8523341855)) (node (lf 141302345441489) (lf 1130534359494672422) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1140957193) (lf 3440943) (lf 8781623039076013375510) (lf 1140957193)) (node (lf 130303739125925) (lf 16107044880) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 112163608428616) (lf 15772246155) (lf 15772246155)) (node (lf 13282160193960349040712) (lf 1130533263338471512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615985504407) (lf 3228009) (lf 8781587019075087368230) (lf 100615985504407)) (node (lf 132504104607919) (lf 7379472334386467536924) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973385299) (lf 738675560435449868) (lf 5973385299) (lf 5973385299)) (node (lf 70926084202545) (lf 9076473698983914684424) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 1409359877) (lf 16577798361) (lf 7674521152677973508110) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 1008905283517022260) (lf 9076897092324469669996) (lf 8191210140077751713934)) (node (lf 12953526453) (lf 117658348077086) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 1130517865746268182) (lf 1827019) (lf 1827019))) (node (node (lf 24740957921293) (lf 3547567) (lf 9445525680646158417940) (lf 24740957921293)) (node (lf 11208532105) (lf 1080958476085461008) (lf 11208532105) (lf 11208532105)) (node (lf 8657575985) (lf 8264961099116549947444) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 1130531061630828592) (lf 1892581) (lf 1892581))) (node (node (lf 14161191059) (lf 3277113) (lf 8707610890496253411364) (lf 14161191059)) (node (lf 26941189316623) (lf 8264852997332330070040) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097464460) (lf 123159664394326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224444023324234301610) (lf 1071986464089030764) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1253401) (lf 3195253) (lf 7969930285327948841008) (lf 1253401)) (node (lf 31339638579237) (lf 7379517370382741323804) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856315822162) (lf 1130534357749841932) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507192107241) (lf 7674674271766769500168) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1105927) (lf 1108019664322756792) (lf 7674638246268285353998) (lf 1105927)) (node (lf 6510092317) (lf 15033720928) (lf 6510092317) (lf 6510092317)) (node (lf 1564851) (lf 100067101294636) (lf 1564851) (lf 1564851)) (node (lf 15101305037) (lf 1130500274499485732) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828892453707914) (lf 3522835) (lf 9445831925420820168724) (lf 918828892453707914)) (node (lf 15637815433) (lf 12080021520) (lf 15637815433) (lf 15637815433)) (node (lf 1459221260487196676) (lf 8265006136212335362102) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7852630117) (lf 972878680487821339) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339658901) (lf 3227973) (lf 8560118002699601379364) (lf 99516339658901)) (node (lf 131403384971431) (lf 8855256894083166552088) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 1130484879457419272) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 1153059509691744372) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 48932092846101) (lf 3408255) (lf 9003074054247129382960) (lf 48932092846101)) (node (lf 9002857885867424759956) (lf 8265060165114212745244) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 828740400520060942) (lf 16577650839) (lf 16577650839)) (node (lf 8892402629997261095088) (lf 9445705818034183798792) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1368199) (lf 140204310388927) (lf 8560262105793049591822) (lf 1368199)) (node (lf 55528894341157) (lf 10200743952) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094074909) (lf 123156845821996) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1130538757407031332) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745222795) (lf 3227941) (lf 7969786155846221561878) (lf 11745222795)) (node (lf 15771984011) (lf 963880277192015888) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 7822320312737077985344) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274535) (lf 1130522267685158992) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650343447) (lf 3277145) (lf 8707908128071660404772) (lf 30238650343447)) (node (lf 62126769446959) (lf 131951596797976) (lf 62126769446959) (lf 62126769446959)) (node (lf 16174948557) (lf 1044920334828765192) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 6789068426640514777096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972861642219094152) (lf 123156241842192) (lf 9445804923614265196600) (lf 972861642219094152)) (node (lf 135802102669479) (lf 6420241643651337650206) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210304249880) (lf 1130538755930636302) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443662549) (lf 6493920523659648335884) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1138821) (lf 17114783927) (lf 9445561705045130936332) (lf 1138821)) (node (lf 8117414155484147122316) (lf 918828892922937388) (lf 9076861052532334362712) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 8265006123018195828766) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1130534358286712852) (lf 778333) (lf 778333))) (node (node (lf 1006739467) (lf 1157564758318907584) (lf 6493992585651732906004) (lf 1006739467)) (node (lf 10847144912192639614982) (lf 918821190502694928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114341567) (lf 109962840309806) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 1130538757541249062) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5435957261) (lf 3211569) (lf 8781695096670051434518) (lf 5435957261)) (node (lf 103915728511117) (lf 6641530511643681980440) (lf 103915728511117) (lf 103915728511117)) (node (lf 7315529805) (lf 131954818023496) (lf 7315529805) (lf 7315529805)) (node (lf 1908967) (lf 1108004265991782488) (lf 1908967) (lf 1908967))) (node (node (lf 118209782161559) (lf 3195245) (lf 9076770953051996094502) (lf 118209782161559)) (node (lf 16174817457) (lf 9371720694350722990108) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 792718755963994124) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722695729) (lf 9445471630853560107016) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483134469) (lf 17248985305) (lf 6789140487533087719438) (lf 2483134469)) (node (lf 6509813789) (lf 1008906383028650038) (lf 6509813789) (lf 6509813789)) (node (lf 12953526425) (lf 131951999451166) (lf 12953526425) (lf 12953526425)) (node (lf 2056403) (lf 1130531059885998102) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 3260681) (lf 8707691946493453205524) (lf 80999653353768227677749252)) (node (lf 15637815463) (lf 819750793317302288) (lf 15637815463) (lf 15637815463)) (node (lf 141300197695665) (lf 8265006135112823734324) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 1130533260654116912) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3440955) (lf 9445480653445977653284) (lf 7748434236364146507923)) (node (lf 61026049810471) (lf 7527046284777389129752) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027415695) (lf 139653010145376) (lf 14027415695) (lf 14027415695)) (node (lf 110016382146554406048989228) (lf 1108015258624950299) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48929945346069) (lf 3211639) (lf 9076734929752535203888) (lf 48929945346069)) (node (lf 64325255864357) (lf 9371765730346996776988) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1130538755796418572) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419363561) (lf 8781478916191355863048) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 1543626759) (lf 1040507) (lf 8781442890692871716878) (lf 1543626759)) (node (lf 6510092305) (lf 711652306021711888) (lf 6510092305) (lf 6510092305)) (node (lf 1466539) (lf 105564659515436) (lf 1466539) (lf 1466539)) (node (lf 14832738461) (lf 1130517866685792292) (lf 14832738461) (lf 14832738461))) (node (node (lf 17043571204107) (lf 3293463) (lf 7674584207470803320854) (lf 17043571204107)) (node (lf 1044931881714614408) (lf 963870381587218448) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430052487) (lf 8855337975369133785142) (lf 14430052487) (lf 14430052487)) (node (lf 7852564517) (lf 1044936279022436408) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136316053) (lf 3391821) (lf 7969930278730879074340) (lf 117110136316053)) (node (lf 131403384938639) (lf 7822284261949826400280) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 1130493675550572552) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 7674476113383164837896) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 48932092846089) (lf 3539327) (lf 9445831940813982957616) (lf 48932092846089)) (node (lf 1499191) (lf 7896161312436369653788) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 1130517865209397262) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 8781713103371979554824) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 40133852274697) (lf 9445881521099197104318) (lf 9445705821332718682126) (lf 40133852274697)) (node (lf 10773348927598900822020) (lf 783712100156669968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 98967723868206) (lf 12953559197) (lf 12953559197)) (node (lf 17114587295) (lf 1130500274633703462) (lf 17114587295) (lf 17114587295))) (node (node (lf 11745353871) (lf 3162407) (lf 7969822184643240591382) (lf 11745353871)) (node (lf 59926403964965) (lf 1008918473160097808) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638077641) (lf 9371864829330008408128) (lf 15638077641) (lf 15638077641)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 47830836371475) (lf 3490139) (lf 9445777891021384646692) (lf 47830836371475)) (node (lf 62125695672337) (lf 6715326497336932417564) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353741) (lf 1071941932593037320) (lf 132506252353741) (lf 132506252353741)) (node (lf 16040943791) (lf 8707529810309797806088) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269787) (lf 864780748853870616) (lf 8781623070961850581072) (lf 1269787)) (node (lf 7010591510958326464662) (lf 6715398556030482104350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441764505) (lf 1130493676355878932) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443416757) (lf 9445399575458545303564) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204359) (lf 9372058511608756486326) (lf 8707836057283482812428) (lf 1204359)) (node (lf 6375596047) (lf 918829992434565166) (lf 9445831962804215513176) (lf 6375596047)) (node (lf 12953526455) (lf 7896107270340352737310) (lf 12953526455) (lf 12953526455)) (node (lf 778267) (lf 738675561106538518) (lf 778267) (lf 778267))) (node (node (lf 13624254603) (lf 3219847) (lf 8560027921910960783380) (lf 13624254603)) (node (lf 15503581351) (lf 10603446288) (lf 15503581351) (lf 15503581351)) (node (lf 12819226783) (lf 116559910174766) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 828759098861748272) (lf 876645) (lf 876645))) (node (node (lf 44533509398537) (lf 3375413) (lf 9076861016248450646038) (lf 44533509398537)) (node (lf 130303739076749) (lf 8855139800492854706200) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 8855446073854818779212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145161) (lf 1062977065811017832) (lf 16175145161) (lf 16175145161))) (node (node (lf 118208171532423) (lf 3211631) (lf 9445831935316424818726) (lf 118208171532423)) (node (lf 3557187603) (lf 8264925057125391384604) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206549) (lf 1130504670935449612) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084153425) (lf 6789194527430081380360) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 303109) (lf 16443449529) (lf 8781388847497343172622) (lf 303109)) (node (lf 4362330129) (lf 1080969474624847936) (lf 4362330129) (lf 4362330129)) (node (lf 516139) (lf 7822203208151649861676) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1130534358420930582) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552835723) (lf 3244301) (lf 8560226080294565445652) (lf 112711552835723)) (node (lf 12416589989) (lf 954858784151683088) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620231151792) (lf 8855392017465150701620) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925283) (lf 1130537658700693552) (lf 1925283) (lf 1925283))) (node (node (lf 46732801155093) (lf 3350935) (lf 8560081973902582349860) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 7084333434206809341976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 129752774959212) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823949) (lf 1153059509154873452) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 31337759301641) (lf 3309943) (lf 8781623053369664536624) (lf 31337759301641)) (node (lf 134702322573461) (lf 8265006121918684200988) (lf 134702322573461) (lf 134702322573461)) (node (lf 14967054551) (lf 698140415144149006) (lf 14967054551) (lf 14967054551)) (node (lf 132507191877809) (lf 8560226073697495678984) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10134560903) (lf 2089087) (lf 8707691943194918322190) (lf 10134560903)) (node (lf 10625756967207180632080) (lf 819738698689216528) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 2056363) (lf 7822338316140471222316) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1130531060825522212) (lf 8523604055) (lf 8523604055))) (node (node (lf 81604190059559036492267526) (lf 3473693) (lf 9076536757075279380502) (lf 81604190059559036492267526)) (node (lf 1400875) (lf 918839882200645648) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1071957876786708536) (lf 15638241445) (lf 15638241445))) (node (node (lf 6641530511650192507012) (lf 3244369) (lf 9002947946860493013028) (lf 6641530511650192507012)) (node (lf 8781505959783715651726) (lf 7527172385566955733016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 1130500272620437512) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584177088541573166) (lf 6051171642093026263048) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 101715094462601) (lf 89620801110032) (lf 8707800052675719594040) (lf 101715094462601)) (node (lf 65424767508519) (lf 8855401011470265925660) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 1130531059349127182) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880243) (lf 9445831918823750402056) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9740205143286557491204) (lf 70927023743041) (lf 9445831922122285285390) (lf 9740205143286557491204)) (node (lf 12148056197) (lf 900805692213133328) (lf 12148056197) (lf 12148056197)) (node (lf 1564735) (lf 7822239238048180518958) (lf 1564735) (lf 1564735)) (node (lf 8657838169) (lf 1130517866820010022) (lf 8657838169) (lf 8657838169))) (node (node (lf 26939175854093) (lf 3309863) (lf 7969930271034297679894) (lf 26939175854093)) (node (lf 33538124849165) (lf 1008922871206674448) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012041) (lf 117660629778496) (lf 15638012041) (lf 15638012041)) (node (lf 1958119) (lf 1130537660848177232) (lf 1958119) (lf 1958119))) (node (node (lf 84022336846697872777953286) (lf 3490145) (lf 7969786164642314584102) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 8264852999531353325596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5839167571) (lf 1107970729612066824) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 6124994647185017716744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302683) (lf 1143997876691820568) (lf 8707908152260916215888) (lf 1302683)) (node (lf 9076653869361651826838) (lf 7084360459103108497438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 1130500273425743892) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260727) (lf 6493992581253686394892) (lf 69826975260727) (lf 69826975260727)))))) (node (node (node (node (node (lf 155653) (lf 13798700558169410289718) (lf 8707610877302113878028) (lf 155653)) (node (lf 85837127663780156267462668) (lf 1008895937198424092) (lf 9445831958406169002064) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 7379517371482252951582) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 972862741596012564) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 13490004103) (lf 17249067201) (lf 7969669061156398088212) (lf 13490004103)) (node (lf 8412526040113556504708) (lf 10469212176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 9371765740242601426990) (lf 4228309023) (lf 4228309023)) (node (lf 123709890961617) (lf 1062940781927301158) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3288473615) (lf 3506477) (lf 9076734915458884042774) (lf 3288473615)) (node (lf 97318390292645) (lf 14362001424) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1044953871208480856) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 3342691) (lf 9445561719338782097446) (lf 100615582834835)) (node (lf 132503030849709) (lf 6641602571436743295004) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 698139315498287116) (lf 14430134419) (lf 14430134419)) (node (lf 70926084202601) (lf 8559964864919107715080) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 729663413244969092) (lf 17249001705) (lf 8707529813608332689422) (lf 729663413244969092)) (node (lf 999886538786652302) (lf 864790095440904244) (lf 9445804950002544263272) (lf 999886538786652302)) (node (lf 12416639129) (lf 112160789856286) (lf 12416639129) (lf 12416639129)) (node (lf 2056413) (lf 1130500273559961622) (lf 2056413) (lf 2056413))) (node (node (lf 24740152582155) (lf 3350935) (lf 7674638249566820237332) (lf 24740152582155)) (node (lf 8486322024707295297670) (lf 900814488306286608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 139649654702126) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 972874286937866288) (lf 942187) (lf 942187))) (node (node (lf 82814444134824463330082835) (lf 3506487) (lf 7674593222366639472676) (lf 82814444134824463330082835)) (node (lf 8707709974640019669132) (lf 7084261376612771282968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990906280989769868) (lf 123159530176596) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040960235) (lf 1130537662458789992) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026202252887867526) (lf 3408241) (lf 9002839867066505691184) (lf 7896026202252887867526)) (node (lf 16308953267) (lf 7822230220953321111580) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716052) (lf 1130531059214909452) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 111225344864161882050265136) (lf 9002803816279254106120) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 11074117765) (lf 1153056760913527000) (lf 7674593210272011567118) (lf 11074117765)) (node (lf 6509797401) (lf 1008922875703066708) (lf 6509797401) (lf 6509797401)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 747687708499165220) (lf 6241820749) (lf 6241820749))) (node (node (lf 774704907278172292) (lf 3375377) (lf 9445777882225291624468) (lf 774704907278172292)) (node (lf 15637717129) (lf 864790088797028368) (lf 15637717129) (lf 15637717129)) (node (lf 1459212463857270788) (lf 131953475846196) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 7852597349) (lf 936849882931986459) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339626131) (lf 3547567) (lf 9445525689442251440164) (lf 99516339626131)) (node (lf 131403519221927) (lf 98966247473176) (lf 131403519221927) (lf 131403519221927)) (node (lf 1826959) (lf 698136016694919176) (lf 1826959) (lf 1826959)) (node (lf 1080994218402152620) (lf 1153052356893474926) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5972893717) (lf 3416479) (lf 9076843016143592292400) (lf 5972893717)) (node (lf 134702322458773) (lf 7822320292945868685340) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134423) (lf 1130494775464869902) (lf 14430134423) (lf 14430134423)) (node (lf 141303419117745) (lf 8707836055084459556872) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1171591) (lf 115457101795695841518534718) (lf 8781587005880947834894) (lf 1171591)) (node (lf 1400995) (lf 963853888912556048) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 116559775957036) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1098968479434702884) (lf 17114603743) (lf 17114603743))) (node (node (lf 9961448981879698046982) (lf 3244321) (lf 9445480645749396258838) (lf 9961448981879698046982)) (node (lf 15772000427) (lf 12885426192) (lf 15772000427) (lf 15772000427)) (node (lf 5973286921) (lf 123157516910646) (lf 5973286921) (lf 5973286921)) (node (lf 1892455) (lf 1153022670079524920) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309060) (lf 3490135) (lf 8781623046772594769956) (lf 7822230220957885309060)) (node (lf 26941189365777) (lf 117657945423896) (lf 26941189365777) (lf 26941189365777)) (node (lf 12396716465226405969936) (lf 1130517864806744072) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203907735783) (lf 9445372551661757775880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119309428007061) (lf 105564055535632) (lf 9445705844422462865464) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438565912) (lf 1098963530759962638) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1675403390463279156) (lf 8707502790911056789516) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 286739) (lf 16577880247) (lf 8781442889593360089100) (lf 286739)) (node (lf 990878240020267148) (lf 10940039198) (lf 9003056061838852423768) (lf 990878240020267148)) (node (lf 1405154423445291032) (lf 7527136360068471586846) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622395033) (lf 1062934734143586324) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13490135177) (lf 17248952513) (lf 9076473705580984451092) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 819741997224149008) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 105564793733166) (lf 12953575607) (lf 12953575607)) (node (lf 9445746397716005191888) (lf 1098969578946330662) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 26939175837705) (lf 3457327) (lf 9076770944255903072278) (lf 26939175837705)) (node (lf 103915728511141) (lf 17046683664) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 8855392028460266979400) (lf 1679437) (lf 1679437)) (node (lf 1621353597059760200) (lf 1071975468972752984) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118208171548823) (lf 3260777) (lf 9445669805729839185958) (lf 118208171548823)) (node (lf 12953460909) (lf 7527046286976412385308) (lf 12953460909) (lf 12953460909)) (node (lf 7852466261) (lf 1130493675819008012) (lf 7852466261) (lf 7852466261)) (node (lf 62129856716849) (lf 9445408580458776805384) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483101701) (lf 16577798329) (lf 9445408583757311688718) (lf 2483101701)) (node (lf 2080612377) (lf 12080930868) (lf 9445840980998586548332) (lf 2080612377)) (node (lf 12416622745) (lf 8855446048566051340318) (lf 12416622745) (lf 12416622745)) (node (lf 2056415) (lf 972862741730230294) (lf 2056415) (lf 2056415))) (node (node (lf 42333143965709) (lf 3178761) (lf 7674674278363839266836) (lf 42333143965709)) (node (lf 15637733541) (lf 11543085072) (lf 15637733541) (lf 15637733541)) (node (lf 96718788228421268288241712) (lf 8855256909476329340980) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 1062946276330831899) (lf 1925349) (lf 1925349))) (node (node (lf 12013723795) (lf 3309881) (lf 8781397866791225835556) (lf 12013723795)) (node (lf 61026184060967) (lf 8855148807692109463576) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062970472298815628) (lf 131955757547606) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941613) (lf 1130534364192292972) (lf 1941613) (lf 1941613))) (node (node (lf 1677910037) (lf 3277173) (lf 8560226095687728234544) (lf 1677910037)) (node (lf 29140480991253) (lf 7822239228152575868956) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 1098963530625744908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 7969822176946659196936) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1006706695) (lf 1153056760108089528) (lf 7969786151448175050766) (lf 1006706695)) (node (lf 4362280977) (lf 16107462768) (lf 4362280977) (lf 4362280977)) (node (lf 1564843) (lf 7527136367765052981292) (lf 1564843) (lf 1564843)) (node (lf 15101304989) (lf 828752501791981604) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980775231620) (lf 3162391) (lf 6125057705276382412822) (lf 7527046286980775231620)) (node (lf 15637880969) (lf 900819985864507408) (lf 15637880969) (lf 15637880969)) (node (lf 1761481) (lf 105565330604086) (lf 1761481) (lf 1761481)) (node (lf 893029) (lf 972878684984377400) (lf 893029) (lf 893029))) (node (node (lf 117108525703317) (lf 3260741) (lf 8781478931584518651940) (lf 117108525703317)) (node (lf 131403384971407) (lf 100065759117336) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 698140414741495816) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994217999302828) (lf 1153059509825962102) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3825410057) (lf 3441023) (lf 9076861030542101807152) (lf 3825410057)) (node (lf 9002839869819446395028) (lf 8855355975473992138780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 828747553117241358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464106941382832) (lf 8707908112678497615880) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1122313) (lf 9445881521099734106334) (lf 8707836058382994440206) (lf 1122313)) (node (lf 10773132750418740527108) (lf 1143997876691730448) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 131952938975276) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1153011674963247140) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 3260709) (lf 9076590800270807924758) (lf 96217938911367)) (node (lf 8633859947400709554314) (lf 1008916274136809488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 109964048269376) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986864231) (lf 1044949473161969744) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836387863) (lf 3293529) (lf 8781695104366632828964) (lf 47830836387863)) (node (lf 62125695688721) (lf 9372026936926361485336) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101206729) (lf 1130531058946473992) (lf 15101206729) (lf 15101206729)) (node (lf 16175194287) (lf 7674512142180183867400) (lf 16175194287) (lf 16175194287))) (node (node (lf 972878684850667668) (lf 131952334995472) (lf 9445831945212029468728) (lf 972878684850667668)) (node (lf 135802102669463) (lf 7527046288075924013086) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 1153059502846640142) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662517) (lf 7674512144379207122956) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1204357) (lf 16577781975) (lf 7969930265536739541004) (lf 1204357)) (node (lf 1302559) (lf 1080958479508570156) (lf 9445795934007196483672) (lf 1302559)) (node (lf 12416639157) (lf 8855301933377975222302) (lf 12416639157) (lf 12416639157)) (node (lf 1007709) (lf 1130537656821645332) (lf 1007709) (lf 1007709))) (node (node (lf 2885804043) (lf 3162371) (lf 6789140490831622602772) (lf 2885804043)) (node (lf 88859811120685952352403462) (lf 954849988058529808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 112161863598126) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564909264) (lf 1153012774474874918) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 44533509398541) (lf 3244337) (lf 9076843001849941131286) (lf 44533509398541)) (node (lf 130304812916909) (lf 7084252369413516525592) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436448781) (lf 139651399532616) (lf 5436448781) (lf 5436448781)) (node (lf 16175145189) (lf 1130538760896692312) (lf 16175145189) (lf 16175145189))) (node (node (lf 100615985488019) (lf 3244397) (lf 9445705834526858215462) (lf 100615985488019)) (node (lf 1080969475564880044) (lf 6715398554930970476572) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 134704470319253) (lf 1130500272888872972) (lf 134704470319253) (lf 134704470319253)) (node (lf 70926084186193) (lf 6494001586253917896712) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 106501) (lf 17248985273) (lf 7674584203072756809742) (lf 106501)) (node (lf 2080579601) (lf 12215148598) (lf 2080579601) (lf 2080579601)) (node (lf 1581241) (lf 139648580960286) (lf 1581241) (lf 1581241)) (node (lf 1728667) (lf 1062934734277804054) (lf 1728667) (lf 1728667))) (node (node (lf 81000834017446539126980612) (lf 3293449) (lf 8781478922788425629716) (lf 81000834017446539126980612)) (node (lf 12416508041) (lf 864786790262095888) (lf 12416508041) (lf 12416508041)) (node (lf 869299194305118384) (lf 105565196386356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1071953478740197424) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3473723) (lf 6789194542823244169252) (lf 1220629)) (node (lf 34637770711055) (lf 94568200896536) (lf 34637770711055) (lf 34637770711055)) (node (lf 1827025) (lf 139654083887216) (lf 1827025) (lf 1827025)) (node (lf 132507057873101) (lf 1108015261108060268) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1677910025) (lf 3228023) (lf 9445669811227397324848) (lf 1677910025)) (node (lf 64325255864341) (lf 7379562406379015110684) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384979) (lf 1153006726154289164) (lf 14564384979) (lf 14564384979)) (node (lf 132507192074417) (lf 9076626821371245559816) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 2617368583) (lf 2089211) (lf 9076590795872761413646) (lf 2617368583)) (node (lf 10625612833327407104016) (lf 774702701744422928) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1466523) (lf 7527172396562072010796) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 972867689868099620) (lf 6510338135) (lf 6510338135))) (node (node (lf 25839664226315) (lf 3326231) (lf 7969732112650693017622) (lf 25839664226315)) (node (lf 1044936279761125512) (lf 1008906378532012048) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1892567) (lf 109963377180726) (lf 1892567) (lf 1892567)) (node (lf 827429) (lf 1130531062167699512) (lf 827429) (lf 827429))) (node (node (lf 99516339626117) (lf 3490125) (lf 8560226089090658467876) (lf 99516339626117)) (node (lf 7010555477762724118670) (lf 8265006119719660945432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 747682759421771784) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 7969624018563054534664) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 84122774184073) (lf 83565232717840) (lf 9445840948013237714992) (lf 84122774184073)) (node (lf 31339772796967) (lf 8855392004271011168284) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 972862741193359374) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443662547) (lf 9076861008551869251592) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 9739988966106397196292) (lf 9408965512754617893054) (lf 8707908115977032499214) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 810733698323546128) (lf 12148121765) (lf 12148121765)) (node (lf 12685058221) (lf 7084369475098456277038) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 828753601303609382) (lf 1843297) (lf 1843297))) (node (node (lf 783713206178758790) (lf 3211559) (lf 8560117995003019984918) (lf 783713206178758790)) (node (lf 26941055082509) (lf 1080976068271767568) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 8265096213702441074752) (lf 14027399305) (lf 14027399305)) (node (lf 16577798375) (lf 1071971070926241872) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832446984211) (lf 3539291) (lf 9076861023945032040484) (lf 47832446984211)) (node (lf 62126769446929) (lf 7084261378811794538524) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 1130534357481406472) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 8781316786604770230280) (lf 17114718439) (lf 17114718439))) (node (node (lf 237595) (lf 954852741401444376) (lf 9002983999846767853648) (lf 237595)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 747682760227078164) (lf 123709622509769) (lf 123709622509769)) (node (lf 1103514964915290292) (lf 6051207673089068548108) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1335431) (lf 17249001717) (lf 8781623033578455236620) (lf 1335431)) (node (lf 34636696838159) (lf 1008901984982138926) (lf 9445840970003470270552) (lf 34636696838159)) (node (lf 106115288719513) (lf 8265042151815214858270) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608356753915930) (lf 1130493676490096662) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3227907) (lf 9002749779680795328532) (lf 11476787339)) (node (lf 12282290311) (lf 1144001175226662928) (lf 12282290311) (lf 12282290311)) (node (lf 17114325167) (lf 117659421818926) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 828759096714264624) (lf 942181) (lf 942181))) (node (node (lf 5436219409) (lf 3391797) (lf 9445795897723312766998) (lf 5436219409)) (node (lf 6936768500368374268044) (lf 85772107743256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 123158993305676) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974505) (lf 1130533264412213352) (lf 1974505) (lf 1974505))) (node (node (lf 118209782210711) (lf 3244399) (lf 7674674293757002055728) (lf 118209782210711)) (node (lf 12282405043) (lf 8855220867485170778140) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854716114) (lf 936833944040112140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084153393) (lf 7674638242969750470664) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 9463472261) (lf 17248887001) (lf 9002749776382260445198) (lf 9463472261)) (node (lf 6509813777) (lf 12886237248) (lf 6509813777) (lf 6509813777)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 1098963531296833558) (lf 1810525) (lf 1810525))) (node (node (lf 95118293049477) (lf 3162383) (lf 9445669795834234535956) (lf 95118293049477)) (node (lf 11879620745) (lf 1008901980485435408) (lf 11879620745) (lf 11879620745)) (node (lf 1153027620231119024) (lf 116560312827956) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990819) (lf 1107982275759226928) (lf 1990819) (lf 1990819))) (node (node (lf 46732801187861) (lf 3375425) (lf 8707655926492527198244) (lf 46732801187861)) (node (lf 91277957880799342247591950) (lf 8855220865286147522584) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1958091) (lf 138004682096667) (lf 1958091) (lf 1958091)) (node (lf 132507057823917) (lf 1099009161364930670) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945346057) (lf 3342711) (lf 9076770958549554233392) (lf 48929945346057)) (node (lf 101716973625493) (lf 8855301932278463594524) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577667287) (lf 1130485979371716622) (lf 16577667287) (lf 16577667287)) (node (lf 132507057856721) (lf 8707800026287440527368) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11208302727) (lf 70927023792239) (lf 9445561706144642564110) (lf 11208302727)) (node (lf 303139) (lf 864774695634010128) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 1062939682415673380) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961376916589078724614) (lf 3408159) (lf 9445471638550141501462) (lf 9961376916589078724614)) (node (lf 3154485291) (lf 954868679756480528) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 9371864823832450269238) (lf 5973352521) (lf 5973352521)) (node (lf 16443613413) (lf 1130534360702631992) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822122132367603810436) (lf 3260753) (lf 9076734923155465437220) (lf 7822122132367603810436)) (node (lf 8781505959783715618958) (lf 8265042148516679974936) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843385361) (lf 828737101985177608) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541540398) (lf 6493893499862860808200) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 119307280507017) (lf 94568939094032) (lf 9445669815625443835960) (lf 119307280507017)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1062934733740933134) (lf 53332287332425) (lf 53332287332425)) (node (lf 16309182643) (lf 9445840926023005159432) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 9740205143287027277830) (lf 70927023611969) (lf 6051207677487115059220) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 918820090991050768) (lf 15369412773) (lf 15369412773)) (node (lf 4362592311) (lf 7896026214343152943150) (lf 4362592311) (lf 4362592311)) (node (lf 8657838161) (lf 972868789379727398) (lf 8657838161) (lf 8657838161))) (node (node (lf 44531361898509) (lf 3326247) (lf 8560226081394077073430) (lf 44531361898509)) (node (lf 59926403915789) (lf 1080980466318344208) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 8855446067257749012544) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1107999867945271376) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 8560081975002093977638) (lf 84023517438318590189256710)) (node (lf 11216124835161333678096) (lf 8855148809891132719132) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430150867) (lf 1130538755527983112) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 6493929528659879837704) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 734173611149213724) (lf 9003056057440805912656) (lf 1269907)) (node (lf 9076653868811560468630) (lf 7822230222052832739358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 828747553519894548) (lf 119311441666201) (lf 119311441666201)) (node (lf 69826975031351) (lf 6789140486433576091660) (lf 69826975031351) (lf 69826975031351)))))) (node (node (node (node (node (lf 286725) (lf 13798732086115580952630) (lf 7674638245168773726220) (lf 286725)) (node (lf 103914386137229) (lf 10940022812) (lf 9445840965605423759440) (lf 103914386137229)) (node (lf 35737953542169) (lf 7527091324072197799966) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368585) (lf 1130522263658627092) (lf 14564368585) (lf 14564368585))) (node (node (lf 10268778629) (lf 141304358904001) (lf 8559964871516177481748) (lf 10268778629)) (node (lf 1368103) (lf 1144000075715018768) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 7822284274044454305838) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474265) (lf 1130533259983028262) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 5435957263) (lf 3359023) (lf 9445669796933746163734) (lf 5435957263)) (node (lf 97318390292621) (lf 1080987063388209168) (lf 97318390292621) (lf 97318390292621)) (node (lf 1925323) (lf 7822338331533634011208) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 1130531064315183192) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118207768879251) (lf 3178857) (lf 7969930279830390702118) (lf 118207768879251)) (node (lf 12953460911) (lf 6715389547731715719196) (lf 12953460911) (lf 12953460911)) (node (lf 1089988771796639890) (lf 1130484879725854732) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856913489) (lf 8707538817509052563464) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1089541) (lf 17249001689) (lf 6051207674188580175886) (lf 1089541)) (node (lf 999903581552459926) (lf 900818892459933748) (lf 9076870070726705397868) (lf 999903581552459926)) (node (lf 12953526453) (lf 8855392005370522796062) (lf 12953526453) (lf 12953526453)) (node (lf 1810587) (lf 1130504671606538262) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888523) (lf 3449251) (lf 7969786154746709934100) (lf 24740957888523)) (node (lf 11879637157) (lf 918828887084204048) (lf 11879637157) (lf 11879637157)) (node (lf 70922862534705) (lf 7379517383576880857140) (lf 70922862534705) (lf 70922862534705)) (node (lf 942115) (lf 1130522265537675312) (lf 942115) (lf 942115))) (node (node (lf 10134659219) (lf 3178809) (lf 7969741127546529169444) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 7379409281792660979736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027697804) (lf 131955623329876) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906726091) (lf 1130538761970434152) (lf 15906726091) (lf 15906726091))) (node (node (lf 7896026205551489900678) (lf 3457393) (lf 9076626843361478115376) (lf 7896026205551489900678)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991998988336) (lf 9076590792574226530312) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 11074183301) (lf 1153056760913526968) (lf 7969741115451901263886) (lf 11074183301)) (node (lf 4362313745) (lf 14228414548) (lf 4362313745) (lf 4362313745)) (node (lf 1548443) (lf 98967589650476) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 1130494776941264932) (lf 6241820701) (lf 6241820701))) (node (node (lf 918820095354028164) (lf 3457297) (lf 9076861015148939018260) (lf 918820095354028164)) (node (lf 12416589961) (lf 900818886352863248) (lf 12416589961) (lf 12416589961)) (node (lf 1459221259950292996) (lf 139650057355316) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 860261) (lf 936849887965347896) (lf 860261) (lf 860261))) (node (node (lf 117108525670547) (lf 3178821) (lf 7674674287159932289060) (lf 117108525670547)) (node (lf 131404458762415) (lf 7896026202248525037592) (lf 131404458762415) (lf 131404458762415)) (node (lf 1958031) (lf 1130481580922486792) (lf 1958031) (lf 1958031)) (node (lf 8855504637150434525356) (lf 1153059509289091182) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 31337759285257) (lf 3359103) (lf 9445777897618454413360) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 8265042150715703230492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577716439) (lf 792718756098211854) (lf 16577716439) (lf 16577716439)) (node (lf 9445818464107210014928) (lf 8781623031379431981064) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 11208417415) (lf 141304358953199) (lf 9076734911060837531662) (lf 11208417415)) (node (lf 1466531) (lf 1008889885857349648) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1130537657895387172) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 3178789) (lf 6789194535126662774806) (lf 96217938911371)) (node (lf 11745452171) (lf 1144019866924613648) (lf 11745452171) (lf 11745452171)) (node (lf 7047028745) (lf 131953610063926) (lf 7047028745) (lf 7047028745)) (node (lf 7449944167) (lf 1153059505665212472) (lf 7449944167) (lf 7449944167))) (node (node (lf 1237015) (lf 3178841) (lf 9076770951952484466724) (lf 1237015)) (node (lf 62125695688749) (lf 8855446045267516456984) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078722576) (lf 972862740790706184) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194343) (lf 5534689829625983565832) (lf 16175194343) (lf 16175194343))) (node (node (lf 119309428007049) (lf 109962102112272) (lf 9076861034940148318264) (lf 119309428007049)) (node (lf 93696104730988573316399126) (lf 9372026939125384740892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691760790363645214744) (lf 1130537656418992142) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13724904574675183108148) (lf 5534689831825006821388) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 9518673074317735018500) (lf 17114783975) (lf 9445525676248111906828) (lf 9518673074317735018500)) (node (lf 990895282651873428) (lf 783720904101576748) (lf 9445777919608686968920) (lf 990895282651873428)) (node (lf 1405158271937331224) (lf 7822284265248361283614) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272217) (lf 1130533258775068692) (lf 15101272217) (lf 15101272217))) (node (node (lf 900803497552822404) (lf 17248821441) (lf 9445408587055846572052) (lf 900803497552822404)) (node (lf 10847144912193109418018) (lf 864777994168942608) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 7822320302841473335342) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764496) (lf 1130537658029604902) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 44531361882121) (lf 3506479) (lf 9445705825730765193238) (lf 44531361882121)) (node (lf 97318390243469) (lf 5829873772398985314328) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448843) (lf 116561655005256) (lf 5436448843) (lf 5436448843)) (node (lf 1621357445551800392) (lf 1130534362850115672) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 100615582834823) (lf 3309929) (lf 8560262118987189125158) (lf 100615582834823)) (node (lf 16174686381) (lf 8855211860285916020764) (lf 16174686381) (lf 16174686381)) (node (lf 5973385237) (lf 747682759690207244) (lf 5973385237) (lf 5973385237)) (node (lf 70926084186217) (lf 6493992579054663139336) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 73733) (lf 16577667257) (lf 6125057700878335901710) (lf 73733)) (node (lf 2080612369) (lf 864791194952532022) (lf 2080612369) (lf 2080612369)) (node (lf 1515701) (lf 123155906297886) (lf 1515701) (lf 1515701)) (node (lf 1826971) (lf 1130522263792844822) (lf 1826971) (lf 1826971))) (node (node (lf 42334217707533) (lf 3211529) (lf 7969822183543728963604) (lf 42334217707533)) (node (lf 12416589991) (lf 1144008871808172048) (lf 12416589991) (lf 12416589991)) (node (lf 141300197744825) (lf 9371765743541136310324) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 1062946279485440048) (lf 1990885) (lf 1990885))) (node (node (lf 14161207443) (lf 3359035) (lf 9002758795676143108132) (lf 14161207443)) (node (lf 61026184060943) (lf 86871619387416) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712331) (lf 139652339056726) (lf 1712331) (lf 1712331)) (node (lf 62129722466349) (lf 1099008061853302892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13745439023113) (lf 3309941) (lf 8707800048277673082928) (lf 13745439023113)) (node (lf 33538930286629) (lf 8264961085922410414108) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104419557713788950) (lf 1130537656284774412) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507192107217) (lf 8560117987306438590472) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 1543577607) (lf 1153055660596461752) (lf 8560081961807954444302) (lf 1543577607)) (node (lf 6509764625) (lf 17046986878) (lf 6509764625) (lf 6509764625)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 14832804045) (lf 1130504672546062372) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453707908) (lf 3211543) (lf 6493992586751244533782) (lf 918828892453707908)) (node (lf 828759099600830600) (lf 918834384642424848) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1646727) (lf 7896107283534492270646) (lf 1646727) (lf 1646727)) (node (lf 7315693605) (lf 1130522266074546232) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516071190661) (lf 3293509) (lf 9076626836764408348708) (lf 99516071190661)) (node (lf 105015105872015) (lf 9371765728147973521432) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418185) (lf 1130485978969063432) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 5972893705) (lf 3473791) (lf 9445795912016963928112) (lf 5972893705)) (node (lf 9002857884217955877012) (lf 112160655638556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1130504671069667342) (lf 1777753) (lf 1777753)) (node (lf 9445818463007429755056) (lf 9076842994153359736840) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 40133315338247) (lf 9445881521099734106302) (lf 8781623034677966864398) (lf 40133315338247)) (node (lf 10773348927599370608674) (lf 711654505045000208) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953559221) (lf 139649520484396) (lf 12953559221) (lf 12953559221)) (node (lf 2089183) (lf 1153059504323035172) (lf 2089183) (lf 2089183))) (node (node (lf 10671480967) (lf 3309861) (lf 9445525681745670045718) (lf 10671480967)) (node (lf 1417261) (lf 1080973869248479248) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 8265060184905422045248) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927719) (lf 1130531063778312272) (lf 7449927719) (lf 7449927719))) (node (node (lf 47832447000599) (lf 3342681) (lf 9003056033251550101540) (lf 47832447000599)) (node (lf 35737416605713) (lf 139648178307096) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948553) (lf 1062934733338279944) (lf 16174948553) (lf 16174948553)) (node (lf 17114718443) (lf 7969660047360073564168) (lf 17114718443) (lf 17114718443))) (node (node (lf 972878684850667656) (lf 1335312) (lf 8560262142076933308496) (lf 972878684850667656)) (node (lf 135801968418967) (lf 8855211861385427648542) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441764553) (lf 698140415546802196) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443547861) (lf 7969660049559096819724) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335429) (lf 16577781943) (lf 8560226075896518934540) (lf 1335429)) (node (lf 2080563215) (lf 11544059948) (lf 9076870059731589120088) (lf 2080563215)) (node (lf 101717107974297) (lf 105563719991326) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 1130538756333289492) (lf 778323) (lf 778323))) (node (node (lf 9597722763) (lf 3187075) (lf 7674584206371291693076) (lf 9597722763)) (node (lf 12282355879) (lf 1008893184392282128) (lf 12282355879) (lf 12282355879)) (node (lf 12819292319) (lf 8265096203806836424750) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214430691536) (lf 1153059504457252902) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 3288473609) (lf 3260721) (lf 9445777883324803252246) (lf 3288473609)) (node (lf 130304007577741) (lf 7379400274593406222360) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145189) (lf 1153040262265569368) (lf 16175145189) (lf 16175145189))) (node (node (lf 118208171532435) (lf 3309933) (lf 8707908129171172032550) (lf 118208171532435)) (node (lf 1466419) (lf 7084333436405832597532) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 828739301008433164) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926084186161) (lf 7969741112153366380552) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 2483200005) (lf 16443580633) (lf 7969732108252646506510) (lf 2483200005)) (node (lf 4362330137) (lf 900825489529700416) (lf 4362330137) (lf 4362330137)) (node (lf 12953526425) (lf 7084333445201925619756) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1130533258909286422) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049483) (lf 3326217) (lf 9445561709443177447444) (lf 95118293049483)) (node (lf 15637880999) (lf 900815587817930768) (lf 15637880999) (lf 15637880999)) (node (lf 9445602264933595545776) (lf 7822338320538517733428) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 1130534360165761072) (lf 1892515) (lf 1892515))) (node (node (lf 29139004497941) (lf 3506491) (lf 7674638258362913259556) (lf 29139004497941)) (node (lf 61026049777679) (lf 6641611576436974796824) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958097) (lf 85221547401228) (lf 1958097) (lf 1958097)) (node (lf 132507057873069) (lf 1108015258960576620) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825410071) (lf 3252619) (lf 8560262124484747264048) (lf 3825410071)) (node (lf 64324987297813) (lf 7527136358968959959068) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 1153059502712422412) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303419363537) (lf 9445561702846107680776) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2617434119) (lf 2056435) (lf 9445525677347623534606) (lf 2617434119)) (node (lf 10625756948515482959888) (lf 783709901133381648) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 2056371) (lf 7822320301741961707564) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130522264732368932) (lf 8523620447) (lf 8523620447))) (node (node (lf 25840603766799) (lf 3375389) (lf 8560027923010472411158) (lf 25840603766799)) (node (lf 1044936280432230536) (lf 12214255632) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1761415) (lf 8265060179407863906358) (lf 1761415) (lf 1761415)) (node (lf 15906709733) (lf 1062950677531951160) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670533) (lf 3178833) (lf 8707800041680603316260) (lf 117108525670533)) (node (lf 8781505959783715651750) (lf 8855301930079440338968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 1130494775062216712) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573222) (lf 8707493781512778776584) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715094462613) (lf 89620398407696) (lf 7969930289725995352120) (lf 101715094462613)) (node (lf 34638441930791) (lf 116558702215196) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 1130522263255973902) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 9445795890026731372552) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 79791760533807327459983364) (lf 2105473) (lf 8781713106670514438158) (lf 79791760533807327459983364)) (node (lf 11611185285) (lf 819740897712504848) (lf 11611185285) (lf 11611185285)) (node (lf 12685058205) (lf 7379517380278345973806) (lf 12685058205) (lf 12685058205)) (node (lf 70925010280529) (lf 1130504672680280102) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9346855575561) (lf 3227943) (lf 8781478923887937257494) (lf 9346855575561)) (node (lf 59926672416805) (lf 13690830864) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638143177) (lf 8855392024062220468288) (lf 15638143177) (lf 15638143177)) (node (lf 1908967) (lf 1130534362313244752) (lf 1908967) (lf 1908967))) (node (node (lf 47832447049751) (lf 3318163) (lf 6789194543922755797030) (lf 47832447049751)) (node (lf 11215908654132681342992) (lf 7526983236581629083676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080987069898653896) (lf 1098963530357309448) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773452463) (lf 9076464691784659927048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253979) (lf 1008895936929988632) (lf 9076770976141740277840) (lf 253979)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 1130494775867523092) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 6493929530858903093260) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204363) (lf 16577896681) (lf 9445705820233207054348) (lf 1204363)) (node (lf 52228882882575) (lf 11678277678) (lf 8781713156148537688168) (lf 52228882882575)) (node (lf 12953526455) (lf 8855337962174994251806) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 747682760361295894) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3285391) (lf 9076536755975767752724) (lf 13624270987)) (node (lf 15503646887) (lf 783720896249823248) (lf 15503646887) (lf 15503646887)) (node (lf 17114325151) (lf 8855446057362144362542) (lf 17114325151) (lf 17114325151)) (node (lf 827427) (lf 1130504673351368752) (lf 827427) (lf 827427))) (node (node (lf 82209907429028706310520840) (lf 3359031) (lf 9445831926520331796502) (lf 82209907429028706310520840)) (node (lf 8707709976289488486564) (lf 9371648634557661675544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 131955086458956) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908937) (lf 1071984265065775208) (lf 1908937) (lf 1908937))) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 7969822198936891752496) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 95667980976156) (lf 12148170899) (lf 12148170899)) (node (lf 990910679573217428) (lf 972862741059141644) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129454063665) (lf 7969786148149640167432) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10000343173) (lf 17248886969) (lf 9076536752677232869390) (lf 10000343173)) (node (lf 6510092319) (lf 918844286085726280) (lf 6510092319) (lf 6510092319)) (node (lf 94905178124558540946620442) (lf 8855220876281263800364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1130537656955863062) (lf 6510321749) (lf 6510321749))) (node (node (lf 112710479093893) (lf 3244303) (lf 8560262109091584475156) (lf 112710479093893)) (node (lf 15637815461) (lf 1080959575597105168) (lf 15637815461) (lf 15637815461)) (node (lf 1153027620096901296) (lf 9371900851529957670964) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1089999768121016482) (lf 1130538758212337712) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 86321931657363) (lf 3408193) (lf 8781442902787499622436) (lf 86321931657363)) (node (lf 91277957943850287122169870) (lf 95667712540696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663119) (lf 138005219033115) (lf 1663119) (lf 1663119)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 48932092846103) (lf 3449251) (lf 9445705840024416354352) (lf 48932092846103)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384919) (lf 738675560569667598) (lf 14564384919) (lf 14564384919)) (node (lf 141303419347153) (lf 9076734907762302648328) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1122439) (lf 115457138711704186634747966) (lf 7969930266636251168782) (lf 1122439)) (node (lf 319523) (lf 900803493189845008) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 8855355984270085161004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 1130533259848810532) (lf 8523603999) (lf 8523603999))) (node (node (lf 9961448974183116652550) (lf 3440927) (lf 6494001593950499291158) (lf 9961448974183116652550)) (node (lf 7181033515) (lf 963875879145439248) (lf 7181033515) (lf 7181033515)) (node (lf 7047094345) (lf 116560447045686) (lf 7047094345) (lf 7047094345)) (node (lf 15906676901) (lf 1130537659237564472) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957885309074) (lf 3293521) (lf 9445669804630327558180) (lf 7822230220957885309074)) (node (lf 8781505959233624260750) (lf 109961363914776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 828747552714588168) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584176538450182190) (lf 7674485120582419595272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 119309428007063) (lf 95668450738192) (lf 8560262128882793775160) (lf 119309428007063)) (node (lf 65424633258023) (lf 8855446047466539712540) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 1130533258372415502) (lf 53332287332377) (lf 53332287332377)) (node (lf 9224480056519836713138) (lf 6051171644292049518604) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 9740205143287027277828) (lf 70926084087873) (lf 6493929535256949604372) (lf 9740205143287027277828)) (node (lf 15369281669) (lf 954848888546885648) (lf 15369281669) (lf 15369281669)) (node (lf 4362592303) (lf 8264961095818015064110) (lf 4362592303) (lf 4362592303)) (node (lf 106390194929471084095537232) (lf 1130522264866586662) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1140973577) (lf 3375405) (lf 8707800033984021921814) (lf 1140973577)) (node (lf 90671650296583557193433100) (lf 14227767312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 123158187999296) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023655) (lf 1130538760359821392) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546404981246148614) (lf 3162467) (lf 8707655927592038826022) (lf 84023517546404981246148614)) (node (lf 11216124835161333661712) (lf 86871887822876) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16309199059) (lf 1153006725885853704) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 6789077433839769534472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 783715955829489692) (lf 9076843033735778336848) (lf 1269899)) (node (lf 1515577) (lf 8264952079822667284510) (lf 1515577) (lf 1515577)) (node (lf 14564384921) (lf 1130504671472320532) (lf 14564384921) (lf 14564384921)) (node (lf 13798732086116386390102) (lf 7674584201973245181964) (lf 13798732086116386390102) (lf 13798732086116386390102)))))))
set_option maxRecDepth 524288 in
private def p41526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23421e6c3d108860f329d6c6490cc21a3a9d5c18d0cda17329d4c571274f198c34953a58d521ffc4c089c313654e8e337876910d94a6e24e929aa74332d40d3c46308ca311a0d1c1a70036068a9cfc12702b54e76305938a8aeb15d4305888b0d291d3632486010d1d1d2600f80b924a91ab63a686ad0e91240e4d48902a7372da41208be0a7330b7419f5397a72e2c741248b68a72f09041278be0a72b025c0625393888e1104333822896af03a40124b2d892e126c1524a09a7262d5c11d8b2c93e328244f9823b13e1282611a824d14114e4e11a824d18294e4624a83f2a71f1af4012538d824e06829c5c88f0d294e2611a824f185d4e1e06b8b22a3e747cc8f7877f23e1491e19f8853248d4e160e881c521594e0e49d8990a6eb0eec0ad4901a6ea2402138c25d00660bf41385381824e05829bfc09701e94df6334863aa6f7025c0645379824e4dde04b8024a6eb27144e5526183f6498431d4b67a6ea2d9c11e8b2ca6eb08d41278c2ca6e7098c9b8c70105494bfe15a835696374bfc1208b1b045e2cb29b7c43509794db69b6824d16d14db69b28b54a6d7094c1278b58a5f7093c4f949f7849a27da113c671044d2c6697d8b188d2f0e3425d46958d2e187c34a493993a610fc4a28938a6d30f944e68923937e248a58cd369163208bc5955369846a09045bd4b25a6d24dac129823d16494dae9b48b2b04762d529b4c235049e0934609536789364a729b2c24f049a33fa108c1f904214d8e21a84b4897f12fc129824f04922c529b0c6670d1d4d7e9af824d0476091c587535fa6be2c541178b24a6bf08d41208b74a6bb025c063535b83fe07e406349ab938626aa9acc26505c600929abc25f26ab0f6c1495353803a1afa9a8c34710d21dea3f4c7e9269f23b44d6c99f13594d36223845906394d2e13186fd0d7d4d261499347a49622b22dcc12f0b72161a9a2c05926114d0e03c88e991d24d064e188aea67f262c99ec9b712294cee385933985224cde925898692bf25dc4af49119382244299acedf07623852999cbd5184e08bc57e53318d7e215c3ec863a960f2f7c583822f18594cbe21f893d139224ba996c47f09594cae31386390a494ca612e8270a64f091c1208b56a64b016c04753238216046408b9006a64307040da81cd21014c7e529823114b94c765328a5b02ee294a98ac85726294c6e36384df098d4c662818524a62f198c34753158faa18ea989c3b10d9200dc13953118d8e138c386530f84be015c1ec8291261b1034985c8f31382249a984c2e1013a03d2983c12702b9033e339849f10e5032e0658013019d493e24b924ea60b07ec11353018cca4c02981c63f0bba19fa980c8551112124c43952ff963608d45be52fd84922c7297dc24f049208f458752f999fe34c443d8d32897f12fc58c824716a912fe120824d1775059628388590cde1dbc439844d0e55057e0af801502c912f625f84410979226e007889b1131147604d851d01914bde91e8978a5eb000495f52f38f124bc6373870ea5df1b2413852ed87ee17341ce857d02c5227e2de84d8912f249c4958897113e26c44c692eb900a1a7438652c380024b0a974c3a508bd4b9e27992e58dee1362971c39d07e94b869638928a5bf0bbc1ca52bb83f24aea96ec12703494b6e42a8874a5b3267c49552d78c9e18ea96ad2cb0e194b4e4c389af93822662451c8a3135d4b462978535259f171431d52cd9bc6378431d52cba58e2622964c977129d4b1e4e188e8a58b169c2f348f18b7e13c426c48a5914a23c2050c1ff01414b0e363870d258349dc26452bf8bce49fc26452bd933e25aa95dc63b0892084a95cc64b0a0615a429252b784ee009295ac539256714dc1ad52b190aa0a9437e870110e94abe13182a4a55b049c0cf52338c9a48ca955c479041d4aa60ab92a7828e0092952c14302a20092951c5391d414a8607982e106b5083e328820ea53f10cc238838d09694a7633881fb01e608a2943c1f9250d4a6e42a866f0ef221ca94cc2630e060a9294bc883110a33fa45dc9b711754a56308922ea50b07e49424995936e2652949c64d179d4a463258524a51f270c4a4528d80021b3439984c7132a26dc4a5528b938a24024b2c97d12c9229e4538962a51325944be8924a50f194c942c47304214a0e4a7897711dd4a0638f8500a4ff25244e18968a46b194c91a527d90aa21ba93dc0010d8e49e6263870d24ef25244e18988a4eb1c943a25273870e49b2938c9a70f4d49be1708356938f1ea44d3c9c71392268a454c8a9134d49b621984b4a47310a491c526b88a60d7a934c0bf0421499e132826708bd49961708322a4b7064c0f54c59a4b62bbc1b78c58a4a711f492948d9938a2362931c27508ea0c72930c12f044d497e49f891d938a247292ec57b0b59496e1b883751549496623b814b2461495e92b8243049a29ea92bca5f048e2c5a92ac211041a11dc0b0525387320f92928c42103dd493e0fd818b044d4936473924b938223ca4a1c9d3095a22ae4558942a48f491c43152498102063c0f75247939e24364d4890c920f27244835245824e0092921c1fb0451490613d82d4a47f2744471c97d11c548f64e489c6a477109c91cc46f096948de23a831e92ff1aa44c389c112fd48d60fc80c3246711e4108420f83f20534107523183f2083a917c08d03e1) (ReplayFast.packedGroup 6 0x508e12f9422a8c723cc4e08927283151863ac88fd12762682a2fc0fb011e00f47ff545d8cca1a4a9ffc21701c54d2617c8519016924be252837c8fc72724497843e8df324ac4cf88b2800b455437c804b00d601a402f8065224a434c7c8903504be1f8c421882d1072454c8ae915b037a0f8437885a90fa220144dc89bd133e24ec47c88b311aa0a540bf8181000a035c03b47e380d2017c03591251f22451c0258065206a434c0dd93ff26921bc48ae881f22b61a8c34c87e322a5516e38c86be8fc7017c3f18f90a7ff00bc415807b22ba22d49ff9354a69303fc9a4540b84be502aa27c11700f950464cf88d12763085c0c053778dae1c943d58746958f124411146f9a2aa1be47c88ac7059a1bdc27d84d90b4e451c9d893bb0b96454c8ae9377011e0ae401f9125212e505c378944ea6ef451c9d886f709f613640c981870dee13ec26c82b90596021c8929137282e04440828a3126ed4ec68a386f709f613642d390d328b6454c0df82b928ba4494047941700ae00fc84b94110d324ec2a2ed14721a6516c8a981bf0dee13ec26c85a705720b2c0439125226e505c869912500ae097c08881051ffe40d404b854722b20cb4377829111f2267c468817f0302048410a802526fe099c9c88a30a8b7451c37b84fb09b2169c44f915d28ae425c15c912500ae1bc49d8545783c65162a2ac71f011d4dde7ff937720692b1e37c8f9122aa0b348a386f709f6136415c9125282e51549dd85cb22a645743788ac728ae516601f808ea8af172c8ae91470b4e425ca27c1cb289d2b1e0ea8ac6a8ab0ae42d28acca8a71bc4a28d3550fa250c6402943111f9169640c83f88b43168431085a4a89f163c01c85e712d225b44e18977129226ec264869d10092b1e84b9147059644dc2528ad9097a20c48ad83cd076a2b1aa26c03f0386425aa25c1d122a550d6328820ca8470a441be8911922223caa08c0390b1e048c264817f128e4fde4e088cc8df3455437c93f72822511ca115411a7ee50448a3802f27ee045c89b944b0566449403d88b512ee23ec9aa94348d3f1a7c34c943787b20a4aa1ad43722b950a62818548a7ef50d4a2593f7228e210c41c915322b6073c017942900f5512e02882b322494d5612f9354a7ef50d438f87130566449412f8051288e1364a0b802f00f622bc45a89c312ee252447d82930de24574415881f22a64fdc8ad541787b60f64a0b915ca89300bc03d54478376074c86993bb22a551164a4858f138625a42f554438e461ccaa20c3c102bd1d5e42e8756844f089c9bf543f824605faa1ec04324894eee37b84f7277550ee35b8024a873170c31d489f8dea13dc44f5435822e44daa07c043018d50364e1894927f11be68aa940f0d3e1a64a1b915d0df24494a069423a28e504641c9434a81b01441ed8293123323cc4e088ad28191be6a0894372872454c0e9807d116e22d449d897712de26f449689190df14b160c981ee8df3457437c82b3226d1be637c82630d3a1a64a1183d3054a1c7c19484d9258a169c8ad85e90ffe20c48af84a710f20df2a1cc837286950de40f94358da2456aa19c8090d7d50c649d89bc929f270c4c086a88fc700bc2c693f90fc6228e451894ea85f27044d8542d8382425aa15c1b521a5509e00f80cca81f4554a079153284e451c41c915b056e4494028940d285322bc4e1894927ef00bc9fb52c589b216349625427a81e454c0e9807d116e24ec4b786f70e3e13642d385e70bd216348ad88310cf6457aa11d423081d5096254915ea8470acc2529136a843097c02893558de24d52a0fc7250e8d01f603e800100fd507601784c8a837075c96e5419894a103aa0bc5cb21a54d069a08948900f081c0b14803900e1a8c4015415805e4fe2a07c6f709ee13642df85bd21a64574027940d116e22d4456893b12ee27044de88fb119a503c892941384be1bc41f08292a81f1bdc27b84d90b7a45742df90d3281e0f74a08c2b7228d503ea078843228d503e37b84f709b216fc869804f0b7a45742d381bb0302503c40286ed22b2151c10b9034a81f1f4441b915aa81b00bc03c534984be06ec1ec934900f9502e1958290a813127c3399304a80f263c38653dba7b623f2a02c3d9076a500e98693c8860f0c4c183845ea8030f040b053ff92ee23ea9fec6c30e194fee1968290a7f31b449fbc58d09914fd615c82b122aa44dc3c492f3094a4cfc1be53f38be64fc62be85cc801706ac0ea90d302fa04140298217001603729f5c1ab0e0a1b1c27193111312263c4e18977129222d49f581d5212e4fbe01c93ed8b1e13229f5cf9105b200bc03d8343009a40d29f4c05d0246425c0f1808ea7cf0ad49f2c1b7228d4f8e027817f000a01ea9f0c6e90fa220142d385a922a601ac38184d909b64f6427c898f1f2225dc027802f116a4f7e0da807aa7bb0f849e453db9276264438453d989b64f5e363870ca7ab263c9e9c07b27a325dc45a53cf8dfe0fee02f84d887f30fe422583faa79b00f49bd417d80a6085c0be53cb80a6024c007531384ba4c4a9e4c25f27654f1e0d28015011d4f1612f83db05264cdc38753c384be0cac14880db278323dc9dfc9b7117d4ef635a93bb8b7e13629dcc0150022067a9dbc01103414ed612f8291268e01ea9d9c6eb00ae0a4a9d8c25f024606c41ec829302fe4ebe47c83d1933e)) (q (ReplayFast.packedGroup 6 0x1c149ec806b0e06140426c542d825618ea9ecc07f226e3e4400293d90b4e16f42df915d21a60d3c8a3946f12e224ec45b88d5285951be1f0946ea85b06d49f1434f87ba06ec4b8893b069d25c63748970a7b301fc89b8f9127b250b4028946f855e4492a16d3d91f220014a4490d3290650b48ae86e928f651baa46c25f066e0a42a3dc069000a506c1e983e9224a097ca468292a85b520ca4490d300d24f647c883ed285a51eaa41c005116e520c49d91251322524637593d6a91f1644264548d91fa24ec4c8870d0d8a20ec8ad54899f2252240da947aa9134f6400288b512ee23eca41912527ba20bc8ae5483a7b2514e03f82af226d4f667c88005228e514ca44915d0dd2520c0258051224a1c0c26c93d9131a4b0c4cf892b039a3e440289125009e434c025807f226e013481a834325320f4c131807d081e042c7ff937f012e065401280430952425c8af85912915520ea419146a91720cc8ad548980fe44dc7c8948300a2013c026912521a640d41a19370a907514c7c881cd28f751247c8545380fe44dc7c88005116e51ec49d804b00a2013c0268991224a434c81a8703068613649b89452a8f701fc89b8005116e22d449d8977132223eca41806928f64574374935527b24494a43c70309b151ee00286ff12de4f6437386eb22b251ec892548584be0a4aa41c8b512ee23ec45b893b132200148699437224a01ac381948309b2514ea29915ca86f097c3759436a9071bfc45b893b132201fc89b800500d613649ec86990dce1c448ac877d068a4a6440988270ef6457c392878f22ad52060858078a8f70d149b8542da83650b2a3cc0f700f14dc6033826307e24dc24b8c991137a4baa1a7c8b711aa4f8a03fc9711f220d3c03f947b21a6172c0e7800522ba1ba42779479127622dca275479800a2644a3c547f8d361c2aa3bc897283101fe4b880051f220d3c27783610e0a0b4c035947b21a60fa4a3b893b116e506c84b802b0392045c03f547d8056072403d5477a8ee0012a3dc00509de06f4a2788b7127651de4c8947722ba1ba4a3cc70d0e1e1b143ce915b106a457aa3bc991000a208c414915b22be1b143ce8710a8d74564a15d2f327f726344cf892b283125c6002870506c20b621a7c34f22a5258e12f93fa8b5716ac30e8963137e25c296ec6eb2815026e04d863a96db456c437c83322bd1ffe393863a869f3e4400283610e0a0b4c16c8841105e20ec211843922be45748ad879d0dd21b143e88709130e263c4e08977117a26c445a806b0e064a64194834f09b613642d385bf0ffe2014869885d009e45642a390350202038c06f816b000601d21a7c06b253200148ae86e90d8a457c3ce8709131e25dc45a834f10de16fca15486f9312270c4a480050d8a00bc2648591212e51ac02792dd21a50d3e002915f0f3a45741b087051ca601f40809035069e0d4c8ac886f0f9a21745b6546fa12e00ac0e0807aa8d700bc4c78977116a045c03c54538dd24f62a23c7250e854e0e45b93830e1550e69c188b6a2ab1e4c385400da68201ea002d155001a51bc8aa800d1086454c2728004a84b048c0d9817ea82f4d1c03a53bb8b8e50e2985c8fd0d5224ec4c249fb80d24eea2c9c5930c7526ce2a2863a92df01a42e584d8801b0034892896f22ba1bc48a391550dee001426d89b300be1364a0b85a704be27ec418915b0fa220144dc899f11f250924fdc00d224a25bc8ae86f1228e455437b800509b626cc02f84d9282e097c8af9447212e00fc4fd930b0526015c869945183aa023a4fdc9fb22a607448a35447a2be0034892896f22ba1bc44fd9153000a136c8aa86f71366017c26c9147282e097c0e5930b284b0a4c1478055206a151c8ac832d28d54c2e8a3800d224a455437b800509b626cc02f84d9282e23cc4e08927081e129ca35496f93f6454c00284db22aa207c8ad858d228e1bdc4d9805f09b2172c86981bf001a449402b882522be505c2d3825f12de1bbc8ac8547206a0b2c89b832b094e0a34985840ea74b456c8a39097079a16841da8ca892df06fc02b825f052623f449d896f0cf617924fdd147001a44948aa86f7000a136c4d9805f09b2505c2d3889f2776457486986f100ae20dca28915a936700348929147000a45547c889fb00d2434c1ec81bb274a45744d9805126aa23cc4e08927081e20f4a1253a59f224554002882b13652d3e254840e93f73e440069125228e455437b800509b613642d3941713f6456c4c0915d113e26ca4fdd155000a3e4441b89b389ca454a4c0c05128a500368aa82b9001a454c00284e51f211be6253840e801b455437b800509b601ac26c9147107a20dc2ff800d05723e42006d15500d6227c8ae93bb21a60f748af86f7000a136c26c85b50cd2169c1319447009e1be48ac915b22ba1f448aa86d11302003436b91568df34554035802f288e0acc2a39137206a129c08086f89303456c368915d0fa2457c8aa86f71ca6456443686ed10ba2d3c4fd93a50e421afc1d287de801b1bb43918805136626f44e1893b13022354354800d02fd1be603a86f9081d51d64bb892ca8e723dc4db88bf27fd51c60e383b52619264e4e18992a8df0b347c8546d8a0618eaa35c2cb226d51a636885910fcd4c361ed930d26a9519e06f9465938222f24cec9b71339510e17c86cd0a32510a488c91106f5) (q (ReplayFast.packedGroup 6 0xac489b803f000a451ca50915d21a60f74374870309b2525c2d3854722b24fa43c4834e864f0014466914700fe25cc8a994a122ba434c1ee86e9014a1c0c02e837909b613642da89a10b4e098c7289097024600e40bf88cf11aa270c49d8899137a201440186a70fa2003c8ad8091064e40d49e58fff007a00949ea8133042e0e8c591432780fe52848ae854722b221744374321864211141934ac78c4615221a7c34f0e112686052870300fe0174466837909b613644b985ff22a525ce466837909c60012468c13503d9233603f82b501490d3e7c8817e814b434c89280a5069e454c0dc90d3224a02944689035000a015c46686c709b61bac12f8973226e0cac9ec829092e701fc16380a492cf13249fc85892802456a468c057119a001426d86c70dd6234489b85472676456249bc61d087e24dc4b948cd869e454c03f8057000a1bac12f88cd12ce078484b812311a244dc4d0805704be0cac0be93af052126ee0028027054b138c152496780ae0014375825f11a244dc4b389a1a06a151c8ac8789065a0a4447e893b132226844ccc75912d71a6c3844967800a01fc02b805f0dd6097ca2f832b28e60a421a7c07f000a1baca50915d07c2234489b93c911fa24ec4c89497000a1c243ce834e91a30b1c03f40a5a1a6449402b800506f202942719152919b233403f40a5a1a644948a383d9000a4f2447989c1124e015c1bc84db00fe52841fc93e5081e02940f19097095250145b640a5a24a451c1ec8005279223e44cf88d111ea270c44c807f00ae017c12f870505a2259c81a9457011e296c84b8013004e00f40918fff02f6003c10a80a501ea0e04598496787b2001403f8057279223e44cf88d100be259c8ac86fb09b2169c9d8496787b2001403f86eb292e4f2447e893b13221c2402f878522be20cca2b915b280a425a1bcd3e722a6434c002914706f2449448ac25f0dd60f64a4c93b2919b169c2d493cf22b90de603f82b106f1230640c85cc912f20748ad43798e064f9c8a990d3228e06fc002807f00be44dc44b89bb09b2169c005915d0dd20f74a3b400b8e0601fc02f84d90b4e00148a3826322a606fc40c880b2532021c19488c122b21b9c3c492f328de261c4c5898d212e27044db899f117a23344cc891512d6002c3ac85e9094a4fd481a87210e4608f41bc811101e603ac35f915705de3ffc60f873b019123068a99147037e001403f8353206a2b1c40e915b0b1a179c4b4896b12ce270c4cf89c11292230446694a30016425a563d14722be129c56349bb912e023403f4971a856001244bc005228e4f9c8a990d3037e01fc59486e90b520f7444b8971081a24ec1d488d5284a05fc84b8121007e05842c485e712d625b44cf8977131a26ec9754b29a28e44dc38193e722a6434c0df807f00be457459484d910324a9c94c53fb8126037a953c07f000a297c047945f007e40d484b835328de1b9c8ac4b29a2ba001403f93e722a6451c89b90d3037e017c72894a5103a456ca53929901162ca4373915906a20d4c81a84cd0a8608ac082931c96530ca49f391530b1a0014363826321a606fc03f805f28de4c4484b8989130e26349fd89c31382267c4a488bd12d64fe426185e7000600d428681771ffe039481a80f301d64d749538b28a94f0014363870307a6204c9fd871125e61df43c9915922ae1c9414b877aa7f74f9c8a990d3037e4feaa52d147226e454c8af84a70d2a12f433d8b54a94700e41525493803e03129f3d0d327ce01fca50915d292e0014a49949b8dd24f649ee53e7800a01fca50915d0dd2525c869914728a64494a4d807f09f2017c38184d90b4e52848ae83dd000a1ba4a4b870d112e261c4e089b127c34f848ad807f294245741ee883322be129c9f3840ea94313e42de93ce926f25f449b549f87520582a49d4932249527610b809301b9526e1589136a92f1b1c002533984be4bcc1969338a92b140c294533b84be0cb43c4933aa66f4cdc3855493856a01faa3dc7250d7d51be01c931124ee0a92a29d35527b34cdc38653d584c62cb41114f91a7ee261a563c1671ca240d4082821715b22b1c548429f84c60a7c14b947a8e93194c3a4407f9f220014273807e869f21048af407f9f2201fc8928051000a01fc89286eb27b2454c7c88005039e4f5203fd45300fd0a9636393ec80ff51bc2d393d922a601fc89b8f91000a451c0e9834f00960144027804d224a434c81a82630e06172c1a1915d054a0f4c0ce8971127622dc03e810b26fe3ffa1a7d14727b2454c7c881d3000a51bc1a785cb29290d3e0028705069e01ac16a434fa8de00149ec9153228e3e44869834f22ba524c37f81d300fe44dca4b86e70dd64564892834510320a92a4bd3d50009524e00287052907098c16a546fa7b2454c03f91371f220014a41946f29264574374949700d20abca0d912507a6097c0288293293323f449d89912621525ea41807f226e3e44157912500a200147c893d922a6425c0e49493292b457437493d4a92751bca4183ed2926425c034941aa927520c9ec915300fe44dc7c8800510460abc8ad91250d8a1bac028870d287251f2a37c00521a651bc89286eb1f224f648a9804f037a4f5601793d5262122d64bb810b116a01f2a44d3150c7604bc2c35483800a1c14a3782d4869f16a41a7547ba6fe2cb4113546f800a) (ReplayFast.packedGroup 6 0x4b9416849bb820e047481849a1830a060c0ea81dd000a0b2c15889a12122408c84d80550d8e137c4ba8179213d268602d800513424584893903700aa1b1c26f897513734f3c8b349b181b2226a4d0c0050cf226e44d884dd134126e626c86e50a8926de0838acc936344a41ed817922e126a63c38337133126866688c05159a4c5c117864d175506060298180933f01549e1499180c24f1a4c2c6eb2789260e02893b4930307e492a497d8dd64cea4bdc6c322a925de375933892eb1baca29497383f64f524b8c051261925be13192b092db013496e496787b626024adc05128e125563c1944292a70144a05469f80ae1a7a4a4c12926e925163dc93509277097497749358ca649a2137c25d04dd09b612e826c84e70974139420583ea0812499c40124a508860fb8220852b097c14a428d84be0a32148c25f05210a3e12f828e90bf214c42f486590a62192430c85310c1218e42988629263138ca514125928a0492495c97d12f5247e4be8954916f24ec45b48a192ee228247ec97712d9230e4bb88c2918f26a4463489d937e2272464c9c5119123ce4e2895291e3272448f48e5933e26e246ac9b712b5234e4db88e49173270c45c489593822252354c9850d51233e4c186a88c3b25d430e443f926610fa465c935087d2326498843e824b232c092489d91920492007c89d001d225644a800e9143228400748cd8d721d1245fc1f9286922f63269360913317b49d6489780d24ef2439c263165909c6367827090e321549d1486f80d223c2436c1f92465200e3259292826707f409947df90ae1f7a176c26505d91cae42a886c874f2154438437990aa21ca105c1f9041508360fc820c842707e4109428584c20a12193c8590e5508ae13383a6844b07ec112422983f608aa111c1fb044505e637f896e819f215406740a580d64a6203fc6eb0a89002e0c18024800b029403f8005056a451c00584f92895002e03f800b056a451c38180a500b613642df944a800b001403f81790d8e13e48a984db224a1bac05281ab28de4c4484b898913862524114914706f200041938292845301fc27c915303a202920bcd12502f2451c00286eb04be02940d5807f0016016c1149153292e16fc26c93c70df60b1c1e99159100644da114c0050dd602940d5807f0452151c8ac84e3262251bc4c49097138625241638379226e000499c4229800a1bac05281ab00fe002c02d903500aa225a0bcc0a5035601fc005805b289a023a052c005014a002c0bc870312de4574374807f00b613642df915310de0014005870312de4574374807f00b613642df9153056a064c9f5929882f302940bc8228912f225c1e984e3262251bc4c382c7212e270489b92ad117a0caca2f821501c5225ea4b800510eb138c1494179801616fc8a98005224a1bac03f805b02f221be047803f212e1516271946e82f3002c2df9153000a138c0bc4229800a4494375825f014a01fc005805b09b21bec8ac822922a6525c0ee8545228e0b1c9e3913707a6200e196878927b60a3a2a2c07f001608a48a981dd014a016c26c86fb22b24f3c8ae8005224a1bac12f8e511ca60ffc1ed8803206a15149e3886f051e0ca4a2b808f212e004c01e80f51ffe125c10183f510ea110c1ce820b16262c7c1da885d16d921bea4b807f0016016c00288fd11e624ec4e08991124e1c24206878522be515c84b83b52915200e03f800b00b6015419b935511ee26dc45f808f002a00f40d08fff042a024c0724229800a44942718228869f108c0d14229814a01fc005805b000a1baca4b870d1312270c4a48179011e00fc4dd9096814b01fc005805b1ca2029489282630e060d3c01f812703aa0094266938d165a19c40748228869f01fc27c9153014a4494381834f000a136c84b858f294625244e189690bce169ca379153212e163c005807f000a1ba4373915d22b20ad49b883f10ef24e94353c7d310350de6005812700fe00fc00286c712cd029626d807f09f2454c0bc80050dd60d3c363800b00b6394472984cd014a00fc093938d034a125c1498055258640d42c480e9260e0584012847724cd0a4e375825f27b20a4a052c4db00fe13e48a980050dd602921a7c327224a002c03f83d3011a016c94c870304c613340d18b2d25390c9e03f84f922a6136c26680050dd60f4c03f800b00b605e40d28127014905e600286eb001601fc0ea80a5a8de425a005d0d3119a451c0db88cd228e01fc05290d3000a0c9c0299035056244dc2a391590dce1e24005817922a6525ca50915d0e12261c4c689c1133e26c449593e082f323348a390d3064e01fc0528053206a0ac489b854722b2002c00284e312e1002e86980a50e0601fc02e817909b200144669147056244dc1e983dd253245742de91530016138c953400b800a23348a390d3014a1c0c03f805d02f213641ee915d0b7a454c27188cd228e434c052870300fe01740bc84d907ba45742de82b1001644da0bcc179000a23348a3807f21a60c9c26d80a500a640d415891370a8e51aa0bcc00521a60c9c03f86c7119a451c27c915309b602941ee817922ba4bd404682b10b1a225ca524327919a451c03f897322a652848ae90d307ba0294381805d06f2136c26c85a7064e0ac489b834f206a060610b84a50302103ca3a88d2869f029403f88cd06f2136c02e897322a6)))) (q (q (ReplayFast.packedGroup 6 0x1d3459540dda24e42447f480dc96db0b1c89186c709b61c344c692bd25b2059c04684f9224e06fc668894922620c4c899810716d925260df83dd1291334689183d307f2103c2549133062719e42f5858d103a44ba090ccd1058e1b1c7278e4d0dd6014c046808b09b61c34149949b1312261c1e9914f251e492c57582911ffa0cdc8a684f902421bfc29e85430625334602984db168f0f6480049498b522d1a06ac2c713420354813902f207240cc3758085011a022c26d84f9206e15149889023131a049c96c81a507a64004961858902c20ea40e8840c81ab268400280d521ae43343758055058e386c70e808d0116136c27c90d519a21bfc800854526220f4c83e8989251e4364575853d0a863fd4189c6a70b3618ec10483130fb6252440d8867109d166e3ec881b0b0e219c2ca884e862708240ae815b0b36193c1e4831301951a9e00f812b025218ec10480c7018a193c189830702be0f2443586a694c719cc92149d58d861e4438540d593aa0b1c4d08085011a022c26d84f901aa448c84b8121a2961bac8b340d581aa04840e89160824304840e891268243015480083d3034a049c59340d5800a035408389bf22c2007c093812f2136163c531859f0c9e194406340d581aa041c0904fe99262163c4a6928f257a26242f5855f0e1d048684b80dda24e42442c78fe90b42298a06ac25f00aa1bac06e86c720020f4c0d281a3003e0484093812f0ce2426401c903b098e251c4a5924b112a235484a80d50521425672b8e5514c2140c31d85210aca1e448b1503b8a1a144c064831722c5037637580550d8e4004988854512ea0f4c4c48987034a068c9479465024e085484f810716da03748508003103a4fe484e49d5858e2684042808d000a13e44ea50018d8e0a4a7f4c54516da1bac3749133103a44c25b6c79b0cee159c919870e93ab275484b8b27964e42640e89094964f070c0e2914893ab2db44df89d50242049c0978b2721223fa484d8055012600d49534b2793aa00e481d91272002458402a8b26a077163c531859f0c9219e453349a1a77a2682801c6c50e192bae01a913693871e7c38749b78da213224d0d37515d640ec00289a1200626dc4dd89c3204d40ee57590391342400c0029027205e015c02f93cf22ba40fc81d8787130a0b1c81952b1a27216a48a14b2781264a9a575c005134226dc801805f22ba136437290d9164e0b1c5754c1b842e451a593c05f22ba136437290d9279e0fe499d8217164e306c0b78c0495d7017c047803d2562270e52f8aeb02de05b44e150d9a1ae433486c8055066e1e1c14888f7249626744c3947f0eb1400e80193b100094ef602e9486a75b4eb406f5147a28e038a9dac1b7042e4cec5294ad394b605b456953af86562c7a801c005134226dc80193aea2af04248ab500380be023ca2b803d16da400a9d7d3af00094d4610b8b2293872a444e18acca5df11cc91851598922088a60ec4952769270e24b8222936f45644d0800500be4f3c972948722ba30740f3933b136e409c819903f207240bc81d8057138526de4db8107152126de1fc92ef25ea4bac4db5167a12a452c2a29148a2a70e7c0994c1d934245648a9805f22ba521c97293cf000a2bec99d84391839456e2c79292a2b300144d093af03ce017c9e792e5290e0fe48ad916722b24cec26f93512296041c1ec8a8ca76b0d7c22983f2a54f4a9c89b53b38d32131a9d8d37522b5400e02f92e5290e400c8ac809304be01548b384df006a426c9a8812301ba4eb69df800ea2cf137c86b5153a75a40da86dc62b0d1d434646a894a99a3435c86890db219a1b1c02a8974983b0fe48a98cd100a630748b09167224e1b1c4ba4cd1a1aa436c866867907b6334260ec2170cf230729d7c05f25ca137426f9160a75b409c02f93cf290e40fc81783e10b52333c9d2c42507f11c464c3870f8e221a6438753a38cce08929bac05f25c94d8633982288a0b14140505351842e435a99dc67104494ce686883e1229d4bd610b90cca5df085c86852eb87b20f6c86d52dd8a2a131a960c01500b626fa958c10901fa3fea953c895128d268602d89a1002a021c4df529d821203f47fd82b11ff14a6693b915ea007137c8015293a2be1b1c01c92c09343016c972805b134249a60ee808ea4ab015496e52538dd60a42919c95f131d457e363870aa2bb1bec26c515b89be40e28acc4df225126864d0805b000a136437d8afb22a6076c047515780aa0cac14893c101c545563cf878d22d9454e81991492296041c33c84e915d9451e9e0828ca26f145498d5125909e1f4c42650d38d8a1c4284bc127137d40d638c882b106e1f7c35f4fff95b22bb47efc88f09793e4644884bc9ca7049c9c681a5092e39463339242983f220c34a4bab8c9a08325b6c10702263f7a596c09316530cdc58fc0df27820a4257dd3170cc62b1a4e4c88d097926864d09324938b19c424f924293871e1c4c249bf8342069424b89b98ce2490a4d0c3ff00b626844df49a9906212f24d0c9a103aa077402d800505960ac44e1903722c2449c02a89a926aa26e24d4d24b130e23dc4ce86eb09b21bec4d491649387001433c84d90dca1adc37d80250a121524314861f0cc6167c4e1909b2072163c0838afa938719e42748aed0a8a041c81149c18e4651824d0c3ff00b626844dfd487137b) (q (ReplayFast.packedGroup 6 0x4860909090a06f041c2904c0589ea40da43ad33b1809048616391e7024221d486382cb057a48848ba86eb26261b2496a4121a1424804090907900aa21d486382cb24421bac16382bd23ce45d498988e724960a4419b90cd8a6e489a850c2cb09be488243ac8752426427602f84f928ad21d601f88752236075484e509f8566488284ec05b0b9e048404784db09f613d41589221206e466243ac12120f2014c16582b1058e0af4910919923ce45d41ec86c910e940f63389304a073137483e41218596488409084df20f904861659221207a048481c907d8a724802090c1210596488281ec6eb2121048681e902105624664375812124022bac947898920f9048615882c7057a45d48cc91e700b213d436486eb011e048486392d5262504860ea8121223540f629c9201207a0ac415e919922ea1bac26f9094a137052c23b90998ca648c284ac03b0d921c2c4c4928f258e131c994850d05de4f32848c2b1233141f615e9175207f1b24386503d8f0e40ee2a39226a073010401f803d22ea431c8108aeb12e625443cf88a5239a4c4c16391e6a06f022c900921320f20c4c8e680550d8e1bac16391e72002151438683d9218e262488d81d5251e4b1c09382bd206745d4817c03b099209cc2c4949ea04f136c2789023a4021e1c8af49a187d22684052452d92420f92293c5270c4614b24a2c03912893ff61318703134226ec9574b6d86a62c9e37e92ae937700940ca80f493430a5c07981a292e74a645754597837e103a2c9c5970b2505ee09181b102f50dfe2c483a902bd03561bf80d5000a0ac44dd46a7883a12d21bfcb6d01aa0174381837f134213ec81c84f9206e136c0028679164e409c4b981b90cf2136c15a82b1206640c498e8a65094a0f4c2d486a7081d2c9e02e9037056a425c8118b270b3524b63cf8787227d23f61ce83c68d4f24b496c88fd131a17ac387858d0f361a9a071d2770e1d0386071800901c13fe609980248e0f26243834ff5865e1d62729c6d7288d30769b381a28e230ddc06f82ef012203222a1c6b30e850dfe4d08543183a1c4400280d5134213e41bf82b522910dfe3cf810909b61294387898b267a23541be837f0aca159c19782ef0a1a144c33e916522c645a43d686ac8a87150c38880050cf200140848e529fd314343564e5381aa268427d82b5011a452c0e884a514ce4e7452e4543800a1c442a189a099a3014c9ff45438f3e042426d8542983b13e427d91608e23268438880d509f20ac489c4b6d811a2682388c0d513421c440024b4f95d614544a64b47a4ee1c1a388c05d09b60ae415a82b1011a44d408381d10cf2299c3888e53276a433a595c49309752bf624884ba95a716740b049b9892226e2388d13b0e22424a4aec65325dd05f6091817c92af144c98d494da1a215924a2c58f0989219e47d82948f2b015ca1b474d87821672388c679038a166ea22893081bb1b1ca4d40d593421c7c4d0800501aa03742cd45e38c92167a2cdc4db207244a489d84f922c20cac084805505a202342cd90d70bc61bc48b8882922e61e8433b856712ae519492580e3051a08541e9816b2639178e08480552816455c9d788f500064a3c9fc916f0bc6208c8b845e387c2108c569459ba25240e489d832b02120b44042808d09f245842cd86ef0de245b48b883ed283620a4411909b22e616842c787a115fa1db455d459ba07244a489d82d122ae08541a740dd81aa0b444d0800501ba136c27c859b205e40dc02b86eb0d8e4c44a4d8293131a40fc95e8823105240f4820858d0bc5166e2cd80530dd60c4c89c86c72622526c149898d22864af441191410b1a20a48a285e38cee17ac0b785e281bb03544d080dd00091a9e3cf9143228220748a240dd85a20214046808b09b613e406e9027205e40dc37586c70a8a408c093941b07a6105414981610b124b0a06ec0dd0b37448489381090f3e150e387898b11aa148633c856681bb0c4c06e9138862749543cf924b0e21037637580550d8e4c442a28293130e0f4c9259255219e506c84940d59342001406a80dd22520b1c8a583d92072014c0b3808d09b613e48b081bf06261a6437286ef0de245b48b885430a4245cc33b86a711f2257414683290b3621ac4098229270e296a2cdc59b0ac2144c8b587250f621dea2cdc77d0f2a166a353d2d9169d14863dc8867103a45bc2c6852111f2253414684c30652144c2cdc77b0e4a45aa290d2d9257a103c2f584a30cea224a189d14b037e44a41ec903900a6521447a88f711f24a3c4ce92d9257a103c25491730626252452d9171103a45bc368858d0bd61554261431382ce452c0df9039062614843dc810714d11486894903922da0cdc3ac872322d61f0460e8b3c86270fe440e916f0da2163426185530bd5037606a82c71342136c06e902f2066048602b8b4681bb03540b382c71342023404584db000a04847228e4722462db437286e70dd244b489884f9224e14f42a181bf01ba14843878989131a4a3c96c92bd15d63fe41898cd122661a9c33b859b0bd618ec2c4820902b9148600289a109b60234163912316da13e489381bf01ba1b9c89686e50a8614f437491311c8e39140b3808b0efa1e6c3c891332256219c39289450ef608a41c0874d10364c7435787d9253a1d1c290863a8e9b08a400283f307460e740b0867925ea) (ReplayFast.packedGroup 6 0x435ea3388aca1ab00c47ea82b713f6479c0e99212a1a3523c915417d836a446a090c1c91086484a018c0310242017c01e817d23ce079c27c808e824304848104a9191aa1592090c17d23ce04848e682c1059a0ad48ba922123321b2417a90cd11ce23ac925933d24aa41e429c92010f3e0454548837aa07707749925033842e300a60dcb47098d298602a903283030164934417d806204848e6817d233206049108a610dde489c4fd8547223614dc83c805707b2480419581091835298681d8a60a19b00cc17a9328a07740ec36a9174a0770604162922094c30604910817d233240ec88d903711ea4b1c5308181244200c401d8273076620dc915503b830248844fd8030a07300e41d88272a06f015c1ec9484830304848e6817d233200c437584f903021b1c38489872496495481b907900ae151c88d922703ba16fc196828f07a6264281bc6eb24aa0a445489078a067024c07d93ae82fb00c427c82ab22ea05f41d890c700620174a2b417d857205f49104fff906e48820bec17d055645d2668c4a5082105f63638121239a00ec13992c703022624387870909be1b9c0be4c0586f64cfc3874aa98c3e1732530c2c522e92666a4c940a8e0f4b1c3834917931e1c3a468c57d26f9003e04982f50066014c12e81230406003a388c6290d1d172601d86d527da0ec40b4c951114a09ca048c4a503a2096a018c03100b6484c09091cd0122009c020803f007a45d486390210642163c17a81690e22488497285c50b920bd436a8f391e6a267c99484dd207223ac477920120f24cf4964852f0a6e03ec265863b244e2aa4286832f0c920dec3be85768e23138c4cf416989b6267a048c0312426024483c805b02424734388919902d2136c27d84f52442480436386eb0f3e1c2c4b9898920424a3c04b9095126245d48638261248905a6388919900b604848e6808f035607540ed90c723ce12944689221058a14e48ba92010a8e0ec408e9227065a1e341be8169122d234609091cd00b6023c0ed91e7094a41f42748679023a3ffa388c121239a1c4429c82b9240248842a3879f09d21f2c08e8aee8e23098c02d8121239a136c27d84f5244248043cf870f13124a3c4988aeb218e4de481040918062484c09091cd01a2024426d84fb09ea488490086c711a21e7c8cc870f13124a3c9638931218e075409382ab20650a7e2c481608123016c09091cd011e06ac0ea81db218e479c08284a5012248840c0829f23320aac8ba853d87624c4c1e8d2e108210a7e02a832b0dd6508a0c0c79f0f1205f68669200812304848e6805b011e076c8f384a5020a075486381ab1e723cd415c92e5058a46642e285c922ea015419583b1006e05f4a0586990dde09cc91388e711d614f4a32933d0c76037c0488093204102461bb82ef01be02443888653018905f647c8169a5b21042018c121239a446c0189021007a05a483c805300be05f491084fb05724b9404791990b4e06ac166832b23ce0f64146941111f105f60b49079242604848e6817d0dce489c29b92010f3e13a41e8870e82fb446c0b4907900a605f40c0829f23310f4609091cd0f3e262c46a90368303169c02f90790242473419588d10522457447b924b244e26744c38789133105f602f911b02d241e40298031204200f409091cd053e4664195829111f20f44468808f035605f40d58121239a07848f383d90301234626d8c04853f05a483c911b242604848e682b523ce4c444c3898d28ca4b6446883d3014a0ca40828cd082fb05f48634169a426446c018902102d245d409091cd053e479c15a82cd2332488402b86c914c225f481d4a6189d241f214fd11b02d245d409091cd14c2249c96c924b131a434414f92210572466402b828d15230cb481d429f87fe45d402c8121239a3cd438286c905a20a7c5b68a91244d434602c8121239a0f4c1ec919905722db491092270d922a463c486e70e11298646883d314c20f6491082b9233129861ff917500b204848e6870505a22db491387890dce40e484a48d18242165c8e6416985820aac16291e7233224549104031a236484c09091cd006241e40b488d105820aac16291e72332488402b943707b223e496c8597894a165a468c8d1014604848e6917506420bd481c8aa494b70104190499f8daa4ca494184c891a3048408891cc82d3484c09091cd0222023426d911b024247340b4919911a2479c16082cd22ea488401982f50d921bac49d92c713121c2c27a879f240123461ff81bf07b20fe452d4169814604844cf91cc8063028c88d92130242473404980fb006205a410a808d11a246644cfc2b50556479c8ba8321037e0bd452a48d1824247344cf86eb09f648820b4c031011a00c409091cd01f6024c88d8053014613ec27a92212402149c01a851515d627a45498a61128e05a444a40318242473407d80a32236484c018805f011e010401f91750642431c17a81b314a902ce52b8a5d06c62952018c121239a03ec068911b242600c486381e123ce129410b88d101662a42850c471096a42462268322816704848e6911b042e12940599175058a138c9104adf9272217a468c223044a4e8c248866d15b22b842eb8ade816703ec06880a304d20bd41908aa322b22a22018c121239a03ec049911b00a6048c01888d104060b048ba825d05ea003e05988bb001d))) (q (ReplayFast.packedGroup 6 0xb48a5479b8f360a9c8ba479b812a00c47ea879b229313b489bc53724013ff63be870e8f3700c47ea802d115e4b1c15791e701c248ac03580950a6e48049e8898f1ffa20cc387879b24593ff604a853727a2263c38280311faa484c0e9870f1ffa14048ae51278c76408e09585869ffb025429b920111664af4457928f0b4e17a42a9931a93771b2437387890e0e433212cc029009a51e204ac9bb244e025491086e704b24f444c793d684b33ff488d89bb04b24084913809524421b9c0188fd520460144085919900fa449c900878712e5449e38180311faa21bc8a45023937600c47ea8259204200a4a404ffd937600c47ea8259204200a402793df1376489c04a92210dce4f444c7902327a2263c04a9221244e449c3c48ffd2399449e4dd9227012a4bc49104ffd9ffa45d40188fd5009e26ec12c9021244e14e483c912b054e46627fec0311faa013c4dd82592042489c04a92210d9243547fe9200a1ab00a4373810f0f0e41f69c180789ffb00c47ea82592042042c0188fd5009e26ec12c9021005201e445694650a72527483c49bb80623f5404a89a189ce48822ddc5bb0b6a18ea12cc095244200c47ea84e7244e025491086e700623f547fe91750d92268412c8051233226ec15791cd0f121c2c4c793d1289d26ee01880951ffa479c16c80311faa09640269079012e01448cc8263009e446c025809524423ff48ba86c9244e1b9c1a180a5137614e40219201218e1e1c8af92cb207109664d0809524423ff48ba86c904b2489c37380311faa41f403d50278a1a131a4d0c09524423ff48ba86c9244e1b9c4d0902720fb4f44a0349a1835600c47ea804f00a2013488d919920f2073c0e6921323ce16fc4d0502784b200c47ea807900623f5489b811924013ff612c80311faa41f48638ffd20f20134813807b00f2071c08091e705764732813cffd20f2489c04a92210dce22b49e89127135e263c8e687890e161a6c7fa4ffd808a025c83e90c704b214e429f8ffd239a0c3c9bd93950ca6148a7fed227012a488429c92010f0e019437380311faa0d8408d87cb15de133486a9213204e263c9e8807900fa013c02881ab22363ff48cc50d58236072403e93d1131e4bca83ec0311faa0114130914d20f2019404b8025024e446c027825920fa01e445888d50256025491092271e723cd429c875d240208243c385650a1a4d7283ed0d520f9453612c9161229a47328b0c0311faa0134913809524421b9c3c4810100f24f444c7915ea29b00c47ea804d04b2449c8a5c0ff00f1449e0188fd5009a02549109227115a492c153919922470cdc92950d5806204647ea4963835e01ea12cc031005e3f5204ac0311faa09648e68117012905f636a93ec812b02540188fd50a7248040be8001009e014488d919913f6435490984eb00fa22bc94792c7136614e490080311faa27ec90984eb04c601948b189632042431c04b943c82fb489c12c91cd00623f540be90c70056449c03a88ad24961d6c8cc88af258e258c4d9c2ad22e9258e0188fd500561b541399039076e45820bec0950a7248040188fd512c600bc0be4963806213847ea417d84b2473491380950a7248043c6806500623f5403c88ad1162492c99e88d50eb6466413189632042025c021817d004a049c88d49638a2a15920bec167244e09648e6875b2332098c04a853924021e3403286f7012e010c0be92af004a0ab409583a3056e258c1fb8441089a0c7c2b2850d0199258e79c8f3504121d7629f89b28eb71bbc4b1417d84b2473491380950a7248043c6832906fa129425591e7107e48b204ac259239a489c0188fd520f202548f3817d24960ebc15b91988ea3159446a88b082fb02548f3875100623f5412c91cd02020134456807900ea00c47ea84e5242627ec0be475180623f5401682c322e902560188fd5005e00c47ea8259239a0404913832f009a2ca445788ad258e492c4d783af23320254350878b055a48b48ba883101c248aa1d7c6ef12a503861d9916a812b09648e692271e6e3ccc19780311faa04040268b29115e22b4458933d28ca038406f8095125e1e2c92592c70cbe122c3a888612816272c8cc82ad22ea1b5413983af07562322350c75b0d421d72594c0311faa01d40e981bb2245096691380311faa452c12c902105664664377914d22ce41e404980f71651459e0188fd50a721384900514da44e0acc8cc80311faa0964810914b22ce4804895914ca2df14348b6c6d5098d44ae377802901ee44aa8b3c2bf22ce45d28b5c6d304e5459e0188fd504b24084014914b021e01e48b2c8af251e458e36a92dca2c348ac41c91e6a2af09cc8a7d2e10819452e0188fd500a20acc8cc5149839e484a12cc2c923ce452491382b323321bbc0188fd500a20afc8ba825922960a4419b914d8a7241e28a5c0311faa00b447d93d100ea44de0188fd50a7203fc83c425980623f5490084e1244e0acc8cc86ef00623f5402882bf22ea00b416491e7240244b483c8097226e452403d88af115a22c4963924b11a62354a4290372236018407a821513f6484c08c867904b2159c25184010efa4b7c1365149806207347ea513780623f5419481cd130544c641c922aa25f046403c512d8dde0144081912b866e01e49a38290a2531394909512780623f540d781c92247446c86cc9fb2425) (q (ReplayFast.packedGroup 6 0x76490983d70992103c17d820104b6104633c879a87af21a40188fd520f20134017826b00f222b4925807723321a6436a86c7281645d491082bf23990bee03b919907aa0f5c2c5858910d200c47ea9079009a00bc135807911664b6445792c7024204d412f8f331e6e10441d48163008e010c8ba902126520bc417d8093087e227444d49a184e60f148ba48ffa3ce01dc8cc907922360fe411183d9042e2a321bfc86900623f5483c804d005e09ac03c88af258e4a3c09088ff008e45d436a84c906fe09ca47fc86900623f5483c804d005e09ac03c88b325b222bc963928f024201dc8cc88ff0752268488d8127260e1be42c4917509920f14368922a934306ec1ec840891ff21a40188fd520f20134017826b00f222b492588af251e048403b919902be4e7c2c4911b0d3e1322434c09500623f5427091368f6705c444d43358d9200b4375804d115e22b4963924b127609cc4b69253290a0e642348331066a0d2e3f188ff060509b601584e527d905ee43484a08243431c0188fd50242479c0e38077233200ac83c804d04da128c1a5837d2402040c03a88af115a4a3c925817b281647344d0922105aa2bac3d99020934300c47ea802b009a071c081807511664b6415f89a122e905ee83c80311faa013403b9199218e00ac09091e7038e0df4900810300ea05ec88d88af251e1a643758b29244105ee45693f7249622bc12f83d902460a344d8817a9e73139c9eb49a1876210423d9c8af258e4a3c0188fd500561ecc36086db134243423d9c04511664b6425180311faa071c14283a908210d2e3cd82ef04da128c86380311faa04848f381c700ee46640159079009a040c03a88b1267a0d2c1bbd1cd06560dda1a5c38d04db431c0188fd50242479c0e38077233200ac83c804d06961a641be9201020601d445788ad27a24b1c925898f28160a448e683291e720e5417787b304da45d279cc09500623f543be87b5244213b438747b380623f54863802b0242479c83c804d038e040c03a88af11720bbc18790210126145405a426d876209b21a5c34b0f3748041bec53701290d2e86380311faa04848f381c700ee46640159079009a02540818075115a22c49e8924b267a263c1a5877d06fa47343da92210dd613b4385437d8efa01dc8cc9079012a4954195922106fa1ecc253922c869700c47ea90c7005601dc8cc812123ce41e402681c7020601d4456924b115e4a3c1a592210f364734195828d07b2446c594c9fb242613ac9f6479b869648840188fd5218e00ac03b91990242479c83c804d038e040c03a88ad249622bc963835106520a341ec911b0f3613ac86c479b8242479c03b919900623f54863802b20f201340e3810300ea22b492588af258e0d2c910835106520a341ec911b251e27ec9f6921286a30e5415f82ef265245d21a5c0311faa431c0158077233204848f39079009a071c081807527a2263c37584ed0e19048609090c684d70d2c83c412180623f5483c80ff0242488413591cd00ee466437580311faa00ac83c804d229201e49e8898f0e1a1b2415d917484d701dc8cc80311faa00ac83c804d012a040492a88fb27a201d403c81af039213b488d921324021bec437412180623f5409080311faa0b0c8ba802b20f2013416491cd020209ac898434b806203fc7ea426b8da60edc03a88e904e501de8a59221069601dc8a5922100623f5483c879b239a0404026826b22ea00b459488af11624a3c96388d301c248ac1a8911b037645841d483b10daa431c4038fff02bd0d460188fd5039a0d4237cc6d5205d0d46135917520f2025437e879b239a452c91091610762431c093806700623f54016804d02022ca445792c701c248ac45992d900ee20c491686f907a64abc95681a506a226ce336924284d7452c156922080ef452c91080311faa41e43cd91cd0202013403b922b069600c47ea802f165222bc96380e1136501de0d5914b244241e43cd91cd1072479c156917522c200c47ea802f20f201343cd91cd020206ac8a592211e7201dc45792c7055a45d436a90cd04d640827ffc201042e129412a426ba296488413586d5136509ae1d480311faa00bc83c804d0f36473408081ab2296488479c80771162234c45792c7251e132426385890a1a3ffc90993ed218e010c156917526520bbc135942702c53ffe8a58ffe9e7300c47ea84e5106e484a403c0311faa00bc2c4859922521322135c79b239a00c47ea914b244209ac88d81ab20f20404100821704aa12941a5c2b723cd09ae0d5914b244200c47ea90790f36473408080950dfa013479c8f3500ce0adc8f3914d255e0ab41948351069645d40168075115e22c494792c7267a0384915916107520ec486381d9024e484c252837704d60bd481084e509921624403845f0faf1f5c115516180623f540168101009a01d445792c701c248ac45992d9106248b42538410a29b0f4c0188fd50f3647348a59221035641e4080804d005e01d445992d9056e479c0d59418900f010c40350d1a1a240e48ba50d18d821b84868514b812a14dc8a480311faa41e4026879b239a0404017807927a2263c4e192008b5719542bd85aaa293025401891491fa9427e36490cc922f4f4448b507da67a0dea394c6c920f90bb639482ec8f37427c04a907900623f543cd914900623f5402682a722ea) (ReplayFast.packedGroup 6 0x11bc21484b886070d9c16e872f01620c0aa0cc179290e0fd2a08d111042e41d2a03c753280b122c32f8862a8031cbc68553ff8cca1a429fac50901414fae0a5820aa7d3154c8b853e782561f663ec8586a7cb0fa403392aca7c30d9c91353df88de12e291fc17710ca48fc11053d9911251729eac42b09714f2e40983a6a78f214c68a53c5911a45329e1cfb701fe41729e0c64d27513cde32493a88c33192479b451b8a36186433f53bd88e612e29dac38709754ec6247838b09754e7e16e836706054e4633288830d214e0e3269382a70f140c291473d85424e4239bc73d0e6e1afa9c1c88b27514df63079375911615c434a46a7891a1a9a8b5c4371fbd30868b58c20934b3ccc2d648f3a2e21e9c30c88f313494d4613a839f078d4cfe13a83c6a63b1d4c43152f5853a0fca8b5d16b04762bc2978d28907c945ae8b58ceca5bf19344369231008602dc09f8024a5ab079434852cb8c9a48c295fc6630ae21a3a2c0c5810265479e32691e6a54f10cc94cc08103dd45ae8b5929915e14a760a583caa53308f4688528584ea0f22938c391248b2234919c437097945ae8b58af1045e2f22916c6610bf21a42915c5f9262d489e3a99170a443020416c52138b0e1e6a594c6af165145ae8b592018c9a223c8f3c60f239b198c34851678c9a459a8b5d16b16bd466644684baa2eb223c21584bca2e7124c44284baa2e349c4431516b846a2bc2479c8f30a35459e44893a8a2c3199c927511b90a61ff41cc911aa29b123420f84b8a297114c18f5149889a0c7a89bc159246144c67998864a25319842fb8690a23724e443250d98c9a4bba868c7fd10c1431e4478ffea0f30e643f14f378cc23cda817c4690c8a02c4810c13d04093ffe3018fd58c921a4279bc5ed0d213cce4b289d096db0b943a14b298d721d0a591c29706a926de32692849363193410849a1891a107425c48ff8daa4332469c1cb0b1e00e495f48cb89f64dd244ec0e10766453a43ac04d020201d2434c1c7207223a403e48078076038494193f88f6b18842ca94888f37010c0b181f9041218ea04ac061248900c604a8547006110fe34c8290882304a411543d780c62db21bec6c9005a22bc45692c7249624ec139925308d20b741524377805a04349a1909e86a3074c17dc10b00f90a96375805124a652141cc826b8906096e19f890d1195095e37586c90f3e1c2a12ac665074d003601781d3001a4fe20bdc02b28fa4d0415241218b2226da048d3d1131e01de375870c806321a40188fd520f20134017826b00f24f444c7807701224f5c910409180623f5483c804d10d200bc1358079012222bc947812080ef024443480311faa41e4026802f04d601e4457928f00ee46643759221024300c47ea802f108620e490993f92455024643480311faa41e4026802f04d601e4456924b115e4b1c03b9199012a095404883d3290a0a3434c86eb06520cac17d40918122096c09088ff248619c447f41218242096c0d581d9242609ac43480311faa41e4026802f00f222c446988af251e4fe491583d70242049c403889d02f622cc95e837d00d2480433c82570bd208542d381a8868f1bac98842fba39a48843da835084b7479c43480311faa41e4026802f04d601e4456924b00ee466488d83d9286e488412d91e700ee466488d83d900623f540dd809120f2088c9a84091a3ce00c47ea907900ee466404881cd068e0bec88d83d9042e4cec59142fb812200c47ea91e7039a0d1c090812710d241e4026802f04d601e445992bd00d206942d385bf05f6484a1a3c0311faa479c0e6809110d241e4026802f04d601e445992bd115a492c090807723320f4c1fc8497290a049c375922100d227ec0d092130b4e0bee20885e88123479c43480311faa41e4026802f04d601e4456924b00ee4664048911b07f20f64a1b922104b7085c0f784f710e902460d5825523ce21a40188fd520f20134017826b00f222c446988af251e048403b9199024e076490993f924560f5c44e8807082205ec12d825709520854916809107a64004418922082f70484100879b02c5024604a825b012212a48e6922d068e05ea12ad1e710d200c47ea9079009a00bc13580791162234c09084a3039a0bec23d848d09220ddc100825504b6085c88d843f11ff04841bfc12700d2067a1bbc0311faa0734251886920f20134017826b00f222cc96c88af251e048403b919906fe0ddc91593f92426076488d83d9081d0dde251886900623f5483c804d005e09ac03c88b1267a048403b9199113a23fc8ba80470dc20a14177838d06ed23fe44e886900623f5483c804d005e09ac03c88af251e0f5c26484c70c8a0484403837f039a22c446992c71e663cdc994827308d20eac47f825504b6196410b911b024e07640b192130086162c810851105e224da47fc2ef113a00c47ea802f10d241e4026826b00f222bc94783d7098e143409088070f3602c40b19427204122761eb886900623f5483c804d005e09ac03c88af258e04841d489a08f3700c47ea802f10d241e4026826b00f222bc94784c7258e0484023804322ea40840589328887f0764208921285f700c47ea91e7039a21a4135812111fe049c17d8a5f099e13344df42fb824209ac47f812702ce00c47ea91e7039a128c4349079009a00bc03c88b325b222c446988af251e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2437b85370a7221bc7958ddd1c6a024c197804d21ae2e32489ce0d122622bc94781211e5e20dc70681f90c4e18d4784859f128a163c28a8ef109e6315c0588bc4922704344aa8b8d1e1227ec71a4071988623fc47792c927a2239ca32807104b2458c4894071821a13840388ef10a6e14e47958ddd188b024c19780de988723fc47793d105f621d42708912971b013c0d7807492ab072417d887509d6244e6ee80d98a723bc205ac09301f602d2004c44708b20c8ca5c800912aa036217cc68b0975036606c82f912252cce0fc8b8d007e01042238455010e0b3459983c7026e310a06cc0270c72189c6a08041007e14aca578d8b188a368c06c8537297a20dc6c286270c6a367c2cf858f18b503666c28d8b088e189c22a86351b5a0f3c2d180d8988b24ec47792c912ae14dc6ce495580122554a5c80270a6e36743cc811b297a1b34270894d098d30e628c84e7098d22d645a88ee97d70ecc6234995894e31424aac2f9088e116419189138a3218e4313852b18c11cce26386cfa68201e206cc591076e3112004c0d929720024223845906460ca4367844f06b618e4313852b0e66244c6a08115256a358a489c0410222362a399c6cd004e07e417b932911d623bc4ca92c90e6636a46b98519007e2e34a5584ca8e671b3439187830e6614e4a5e46cf804e1b3c3c18c391a820104a578d8b0d9a0dec99488b9a58e244a367c6390c4e36a417c852b0a322a9a004c459089e03641ad83292972009c00494af17d61b3c99488eb267a22e41bd87830f32532a45cc459089e22e2004c459089e03641ab835b2972002445cc11b021a4ad46ce4009808e0ca4013800911721e0c76d895529894a361f493b89db71e0c03c88af11624a3c99e837b05f23614366826d0242131c6cf8dad297a52b441b8da291730ca46d482f9055a3c7c3c984e71809002600494cd1db601f445788b1251e22e499e928d269236a2946c04f0f064a341bd82f91b0a1b341368703098e367c43794bc9db7013c0fe81fb03563b6c94681a1009e4a3415494cf0b7e071c0e98e04a51b1e0c391928d1b11533e3c187231b324a3617c851925193b6e70881c705523b6aa66d4c518721384a65c5391de9531627085391b3930e63c1895585f225525f5d4af1b163984086878312ab0dec489899312a92e0e0fe81fb0356071c0d78e4d1c360fa40cf49978a72001206cc44708b20c8ca5c899701b252bc61c8d8b0d9e1e0c01381f903f64ca4475933d298e360c1978b8317d608bc1bd4c398c4e18e4a5c852b088e1164191899701b252bc61c827111d626544aa54bf865e03ec1bd4c3983fe07ec28c8c39065e03d46df40d9a95e39843678da904e223ac47788bb25920362a30c1f928c103666d480270c7207e431381fb0a56146461c8b8d17da131c26580d91ae600fca55c0871c2204e459940d98c7218bc3138635021a138405a8ef501b214e49664997a972111c22c83230c7207e431380470a56265c6d48e110a320be4a30c2031719265e31386390a5652e422384590646011c020802704f6518417c81f90a321b344aa8c39171a310c4cb832d2592131c265813d1bea352415684e71c1151863c187230082009c6a086cd28c2363c1568da309ce1b9ca55897b1b3a26249478956a8c30cb4377805128c20a42a5cd4c32972111c22c832303fa113c0ff94c5299a52fca5b8356a97f52bc0fe81ff2962532ca5f8f2b065a52dc74254cba96207f40ff8da9065a52dc6c754afa99652bc6d354cd8c72189c29554cb85ea0be472e54c9a9920cbc1958e88a99318e431786270c6a370c19692cca98f07fc0fd80f4a98b111c22c83230c72189c75794c51b2552e62238459064618e431394b91d5e364ca6194c58a56392417e94bea98707f40ff94baa97307f40ff94b92977098401254b9889e111c22c83232972151c1aa94bb0c72189ca6182f90a5652fe28c94bea987363c6c18d8b06560bdca5854c1a68e01e2a5fc1fd03fe284c01254bd8a2614646ce54bb83fa07fc012844708b20c8c1308e5d1b4e0bd431c86270a56284c28a85371de152e60fe81ff296f098c01247078e0e24eaa5ac93b29674b1c4c48708a96307f40ff8a0f004952be17b8d8aa95b07fc0fe86e704c60094a55c0270082011c6a08d8509ce1c2c4c793d12952071c1548d98a95321d429c8d8296eb094c5ba47358e6a1cec35f54a78dba16720cec66d103206742e654a584ca098c1aa54a38ca2027c04b863b08920842a4fc24b04a229420cdc197033600922f7c57d0bde167aa4ec3c528e1526e24b866d033a4c12a4cc66d031a0892a4bc66d031a4c12a47c6310c561732a2fc5f328bd50a62b59428a9172dd4a3fca7904662a3a5bac249047a2dd2a0fc7af283d16de2db863aa8f319842fb868ea8ef20cc8e754759026126433783a6a8e71ae43fa54718dc20a121aec8110cd60e9a1acc35d089a0d62a37c669030e17fc2e6546b829a22fa9f5c47727d5519e14b83f8a8bf05342cf545d832207baa29c665110612741bc544f8c9a4962a26c4931112508a7c8c3931f21512e2199442a88b1614099544387262722939c48f24e550f63078690a86f223c8945435891e11cca13c437284d50ae21b93bca84f223c25c542586c245aa91fc65f09161ff491f52d58c9a11cc91884931112199496a84b8a847) (q (ReplayFast.packedGroup 6 0x1b1c49884c927f2162462b8c3b1b31315e71e810d05f601e40d58c5700a207e474694411be9315e71e82fb037a06ac0fe81ff04c60aa462b80490049315e0fc81fb18ad38f60fc8d851b5a0f040af81ab03ae01ec0278d8898af4f940af83c11c7930161a88d411abe315c37286e70dd21bac6b98d7b1aaa0fac95783d705520ca46a28d5101f60bd484f8c0511de4b245324c57806a1b1c0fe81f90e1a15144c48d49251e4b1c26493f911fe16246bb8d510782011c0b143518d8e07f40fc83510e1a15144c4898f251e4b1c9e88c571a82352401a88ff09924fe46a885891aee011c77cc3c502c50d463738ef9115e26241a88c570e1e1e7c5964ef98dd607f40ff928f258e24c4532870f131e4f4462b8d411aaa352447f82631aa2011c0124c57805e074c03e82fb023652a46ce43519ae60d446d44a658dd61ba437386c70efa1e7c3ce8a651ae62cb629b8d6294cb00bca0a84c70a1a299479e85371df1299636e8a65288e3d02532c6dd0fa620747a28e9513071c949a544fd8012364c4c18ea909fa299474d8b2d1ab200a427781d305f622bc9e8928f131e1b1c9fc8347262252ac75c8e710dca1b9c75e86dd0fa6098ca3d8eb4965b260c5328b2d1717098413182d0965b2cb44c18ea909fa138c0074b2d83fa07fc045802494cb10e427e89831d5207f40fd8a65034207ec2718b0f899a3082532c4fd1c4629942e781fd0c4e18d40ff874d1bf2167c2c781b313ea00923a6c1fd03f2189c31a815d0e9a056a532ce2309fa260c7548d9314ca39c427186eb0d8e364c3868989131e4a3c9e88b0f1ab206f417d4a65856a3aa40138e230b9e1164317844f0c6a356427781bd165a3af42e685a9290e140495a8c5714c92cb617d88af251e4fe44118eb8961f00fc4988df889fb260c7548b2d1d4a364c27e8b0f09ce3562587c03f1bf2137c10192a31b8e021c0fc81fb16b6388c0d68217161d2d6e0fe81fb171513f64c18ea9165a1b1c0138ea51b2618e40fc86271fd2010401f84fd1c9237e4750852515d614544a888a504e64c4c74d81e716b604dc0458bc296b7022c5ad4fe993063aa459680271d4a364c6ac8fe928765202a55c6e90e1950ee9e8898f115e4a3c3638aeb1d421c3437385371d693fa60fe81fb00a2013c7388e230e0621bc2df81a907e23a8475e85150dd249ea596c1ff03fa3a940128fe91886364c1318e7110de14dc29c8e231d6a371c07c8057165913f60fd84fd18414e3e0fe81ff271d3fa600489831d5207fc0fe80250d621aec223845904c20c741318e710dd63a846c986390c4e149426f89730efa1d1a4c1c1fd03fe260c7f48024a1af074c03d4fe9801209842238459063a1aec36b871d0e893b6e1ed8a22988707f40ff943a97331acc3a54983804e002436b8459088e435c75289830f561c945cc8d59008200fc18e8e491bf21d1c36a858f0a1a132c4a888a5059a40e474d4b999306002436b87250f56435c29b806d1d4a364c750932b1fd23b6a4c1d0d71d4a364c5cc8d5909ca260c75085151fd237e40e48c4312893fa608784e5004e07ec0238e4922c6254445b82fb00f206ac0e981bd00a23a6c71193e51ce1260e86b8ea51732356427280270012364c22c84470f7a260c023831d1c921b54a5588af251e3fa426354ab9d4a30ee0e782fa9307435c7528b991ab2139475a80271b2637e402481c905f622bc947826d0d320ab47388983066e14e46e34b99a1ae3a946c98459088e189c31a8041007e0c746fc859f0b1e0ae475a845903f2113c7388357298e371c19b8c3b173202ac55d50d78dee009c00b800908aa18d486b80471c92097436a8c611d6a20dc4158843206a3ae475e8e9b0e421f4437680e10d5322943545349809e01e286bc00918c23b0276dc04904ee1d1a760ceb51bf2111c317844f0c4e115431a8837107a20ac4218eb90b463b041bc8ebd1d360f2c2c8885d076a32fa630c01708aa18d462dc72520692cb63778b2c98af07fc0fd80f701ea371a599c77f0e11244e4748074916b22d413840098012364c75794b90c72189c36685190a56244c17e8e490082011c6ac8df916663a9427281c904da310e4a88bc5916e0bea599c0411ab2009c59984c712a222dc0238df9008235640fe81fb05f606ac0d78e23171716fc0d04b3388b2113c22a84e709c23aa47508537113e27ec29c82c3055a4ad475a8ebd07fa371c74d8e71066e0f6c63c49138c4e18e429580091b263abc28c844708b20c8c63048bb822a14545534071954a2e2c0568c54801f07ec61040098012111c22c8323297201c46b78041007e3834a5786270c7214ac6d3800f0a6e3bc428a9460801f0024a5c80711ade010472e94af1b4e3cac47f891311d64cf40078f1b09be1e2477894bf016b14e46ee400f801252e40388d6f0082397422384590646369c47f88eb1176009ca57803f1c1a3cac489844f0c4e18d44658b331de214e495a8ddd001e0cbc05a859f098230ea007c5bf1c6a04440074b338c4e18e429585151665244e0fd89bb1e3613ec61040718012111c22c83232972369c01380711cba011c4898f1b09ce2f142a38f2b0f121b9c4b980d8978b00242238459064652e40138da700e2397402389131e36139c6ee8259115e4f44947898f15d63bc497989558a6e3caa489ce0d021a244c27084e51de2) (ReplayFast.packedGroup 6 0xd442878d6b1dda368c0ff81fd0b56098c0128027001218e43138525156e396439286df04ee1d2a55bc4e1156d143e2d5800908b2111c36b850f0e4a1eac156831d0e89143e2d582b7132a143c622883d282e359c26e8d62988b143c4ca862f0c7215249f286270a4a13f4223844f06f212dc6228d631ae6357c6bf84dd0a2a129c6b38cf3113e3d12622c44f0c5e0de462b8c45282e227c2708ec71e023bf4253885d15cd505e27284e11dd14f96a628d40a75f0c743564a6590320fda3a8c75114c93ff670281d31bf93fa62278455113e27ec1fb4f4590ba35ea4a9c6d708aa18d439286bf107220b43ef45ab92a6265431c84590c5e113c31381ff03f614942d5835701ea15227a0c4e11cf13cf602894170eb531162708ef48b57002436b845903fa111c0ff87250f5616ac3a34beb80fa2e340e48e1f13f639f255bc8ff2506458a4a9c99506a213f46d18d6b1dda3a045f58f1f00a20434014851509c201e445788ad251e492c263869912a62ada5f5c051021a00a43ad88fb27a2138403c499586a213f429b89951b463c7c6b58beb1e7a3a04028875b11ee4efc6224f3d9e3e07f40ff8263004a011c72c88ff11ce5194622cc451cd314e46ec4c45821a01346224beb89fa0d444ca8d6b0a6e14e46d18dd901263c7c197804d1c12043401481fd03fe2fac7408263004a012415480df1da64efc0e388b110e92fae049804d021a1bbc9d7415b83fa07e402383bd03ca056a4cac1ff03fa111c22c89950b5716ac18e499589fa265408b853708b2113c5f58e3d8a720d6a71cc4a509563b92683c447089e12d25f5cbeb088e113c9b14beb80121ef427e8abf957e2aac551836715c52aae1b1836b15552afe54f8abf06e22ad24cac5371ae6350427e8459089e26546aa83570dde531c5308d44932b13f429b80090dae1ef46a0874503fe07f435d802517d635cc15b8d4109fa0ab46a882f5106226525f5cd07056e0ab46af8d77088e11546a883c905ea2faa683cd770da235cc22c8447089e189c22a86351aaa0d5c19694c71a8a015471c8047058635242d183cb1a0e357a71ccd551aa24334926875a9a6f357c223844f1afe12dc3c584a71915341e2c88c3b876a31c24cacd5f088e113c6bf84b70f162652581d24d05212ade2a38dd8929b011ca4e45ab84c24ada287c71f001d0d4628785370ace0d42287c3510a1e159e27384df1ac5143e1a884e70a1e13f46a08d731aa21e2437386c92966427a287c35109fa116422784e71a8235cc3c485391a8a0d6c07d832f157e07fc0fe8261004a07e42b58a73157209dc0588a9e86a32adc4a684fd06a2143c2b385ab03fe07f41308025008e043422c844f0a724ad458188ad27a2492c9fb898f169e13c49798de1009a25b47448703290e21bc2d38c059bc2384471c896d024606bc744817f07a64aba5a7d2f31e192cb6026804f1baa21bc6dd4b0380520bec12c8079035637540278b5b1b752ade29b850e8acf143c27e894d06a216ac2b38fe91ca916ae6cf85678a6e2ada287cb2d09fa25341a8800903e6315c5a78d371b3e36743cf8e3d1b161b240168c3b115e22c49e8928f11aa263c38586e9180a16f42b38565099218fc28785ab16052d3e31c86271a0e149400486df165a511c31c86271a0e149427e894d18ae2cb41a887051cd21e7c5a785010a2a34225a7c4fd06a2253462b8d071cd21e7c5a74e699dd23bd43c48b4e9a0f13f44a683511a0e3d047f44d0789fa00143cf8d071ffa3982683c4fd000a0d4472a894d18ae3cf45e2c8af251e2baa596c94d001213f41a88b2d1cd21c1431c81fd03f2189c31a81ff1e8a3ba47f48e5504c200942928501008e2bac28a859f1c0a25445e18d0702722f127f4c3771376013478685471ba93d1600484fd06a225345968e690efa3d047f48f451cc200147fec6e712e53d16596800909fa25341a88e691fd21df462b8b4f80522d3c4c4898f251e4f447a28aeb05f62e340d58b5b1c512d3e9798b4f1de93fa63be8c57122e3cf27a2c1fd03fe0984012804715d6380279ec02905f6096403c81ab009e2d6c79e4f41a13e0ddc4dd88ef009a013c9e882fb03562d6c71c8f3d8a8e36ea734cc570efa367c71e8d8b005a30ec9e8898f1ff930ee61d80790356013c7344e3d83fa07fc13086df004a009c0238d851c7a30ec5c681ab1cd32d6c6c44e3d915e4f44947898f02424bcc8af8dad1b521ba437587251b62363c3e9934a98af046c0868d9c965b00243d7877d09fa25341a881fd03fe2cb46cf8f0d0dce26ec72a8261004a011c8af8e05131e4f440e082fa965b00243d78ab78a7213c427e8459088e113c22a835b165a2adca648703255e521c43785bd07ee0aa420d831d15b20d8c5524b2d820204346c1494d98ae38f45968d7309fa1e246a0894d1ac5315e5968d7309fa1e241a88d671a8218e43138e691ac6149462b4e6983f613c46104e3d83f615bc6104b2d80122cb43d68d4109fa18e431385371ac614943cf8c578a2a045457a4b2d9a8213f46bf8b2d0f3a25365758515022a253261dd4a914c930166d88e6906ee26ec0268f410a8e37a2532c07d05f6046c6ce435189fa00241a888af27a24a3c4c7870f14ca4c421a8cc0506a230ec94789890e1e4bcc3cf8c571b3a3bd412c85471ba1315e29b85391b5209646f04c3b805e))) (q (ReplayFast.packedGroup 6 0xbee02294c281fb028c07e8ddd05f623fc1bb8e8500c60a9c00448ff91fe0df62708d6e86ef0bec07e8ddd01460ddc78d8065057e00221bbc8ff1ade043c0148051178a01e217dc8ff1ade00a408780fd1a7607cc72e89951e3613b436482fb1d0a014486a807906ee0df217dc8ff1ade265478d84ed01fa3774051806300120abc76b81cd178a0bea4cace5d11fe35bc014810f09c22adc8b18eaf12a20acc45b8e8512e7014403c48ff81fa3774051805911fe00241a483431e563a144eb88958dde1e1c145c4df12e503f61458d6f0a9618e431380a30a5211640fe844703fe017c004851501fa22544ca802500820c9207ec28b1ade145407e84db09f613e478d8f0915d6252c46a86790ac526562a586390c4e028c294828b1ade017c00480fd03f226544ebc2cb1e35265626f8aa4912b28fc16584df1e350a2e051828b112a01ac0454895851600a427082a704b2459472e428b89c209649a3809301fa013474288951c6a00a412c88af115a4f4494780db131e0cac757828b27923c6c8b182bf1cb90a2e1ec828b07c23b5c018882d1e360aec81f8e5c912b3a14014804d132a096445788ad251e275c925948507a622524ebc69925b9265627684eb1e3627ec784489583fa07ec0348b0f035105c619b86ef163d036e12f946524960a3406d817111291ca627686eb0e5124461958ab891ff07fc0fd805901e912ae0fc81fb095607e40fd8a2091772a5c1168a8091733a8477a875b1cf113f64818940895712ac537823f150112ae1258231152d0dee31c862f0a910d4684f88b906f50be619689110eb5045600e84550c6a1bcc62d40b3811602cc0328d448167022c0348d4d1ab201ac6aa832b089e034422c8355014e07ec10b8a8a814f022c0538d93021603e46ac80591b8d029e08b8111020a350402c8d828117022c1a880a7011a111c0fc844f03f602cc25a935e8167022c1a880a7011a07e40fd843526bd022e1a880a7011a022c0fe81f903fe07ec01289db13b208b44eb40a78012116422380b3014e0c7413c82770e720984621938f0d7d029e1a881fd03fe26541a880a709fa111c0fc844f03f612ac08888bb05ea045401f80871be2080c5378a51047208dc0e28a8114f20be472a411589fa0bd447f8351022a029a47fc539014d045608881fb184211642278dbf11fe39542718e5905724ad4287811491ff07e40fd9457207637c470d8203042e29ba45dc1fd03f207fc0fd89dd151229c4012822d010e29523d7c03b0daa50ec47f44ab89fa1ebca638d83020a12aa3d7c0a708b2113c71e8537014d12ae0048351014e13f4223844f298e360c08a832f065636a46c787af056a12d455f411583fa07e40ff81fb14e62a2c4ef822d004a021c52b40b380120d4405384fd08b2111c0fc81fb022a010401f8087063a02cca0f84ab298e22ec6d48d83065e041452b8a73045a2a2a45dc1f903f6044445d82f51512286c52a48bb822207e47308dbf1be20cbc1018a728957029c004844708b20d4408a8041063a02cca0f844f1c7902ce053800911761ebc3df8455088e0d4408a8041007e1b741e78459063a021c27e81f9089e07ec25d8539256a02cc6c58d851b5a36a46c183b726be0cbc55840b383f207ec9af80b305ea39b47308dbf09560cbc55a4a21a9162b82059c1f903f64d7c0598a89143708b453848bb8012111c22c8351022a01049d7411583fa07fc08a86b1004904560fe81ff004a00241a880a709fa116422381f90c5e113c13082630d760c743a3941f0f7a1efc1bc8357298e5324a588a19144227fc50d80b11b4636a46da84e310ba367ca508db0814f0d440538263022a367431c86270a4a13f422c81fd088e07fc15a82ab063a3d1401280051d8e111c0fc8455007e38041e3946107622e140568aa0822b18e43138351014e098c29284fd08b207f422381f903fe4f9408a82b905560c7445d543ba506131a9f2c351014e098c0fd82b91b46137c9f2808b18414f960fe81ff004922ee012808b154a51ec45d4f459b3a0bd400245ab884a03ee0c98a64814f116422781ff03f6029c07d835701e903ee2a380a7888e11647a2831d01f613f4004943b014e53242d5850f153e427c47792c915d52a7e6ec832b1d01143e722832b1b7d029e07d84fd28760454227845906aa111c7a2831d001218e40fc862f153e1ac435d8a0f13fe0bd40538e451b7e01542a480df118623ec2878e4524aa396254fc0fb09fa50ec08a844f08b20d542238f45063a002431c86270a4a4f94a208a9f28f70bd426f8e58a88318e43179440a7cb03ec27e943b022a11642238f45063a0d4431c81fd03f2189c0ff852527ca0092a20d3770a9150ee22c84471e8a0c7407d84fd001218e431786271b1e360c2a4852528764ddc1898da2a87718e4313852526ee137c6d153e581162a965748a7b01622a927a2c3511e0307f40ff899584c2010401240fb9b3a13f462b8dd101f6265262bc459089e07fc0fd80f5188b151c1ab49959cf236741a884fd08b207f4223844f03fe0d546e8832b13be0094020831d000a0bd454f45ab8dae16aa3a8c78d0ac916ae392850f8f561d12262d34109890d4627e8351132a143c7768c451e3e1e346b585ab03fe07f41318025004e368c7768ab71cb2011c704851509c2315c1548ed3038e1d42622c4fd132a) (q (ReplayFast.packedGroup 6 0x3ae219ac00903f2046c0818dc70a8e3ad4373878722be262494792c7126e228c06541f384d200440f9811b0206095e62b8dc683e7036c1348043002200bc0f9807900fa014402781ab1bea387c5ad81c91cf907ce06d8269008a010c00b802f01464f444c7899504ae01440f94257a7a2263c457928f001239c42558df50f3e1c9437d812122be3a3437486dd1d221f4c35f41f38d9222bc9638273127611a49e8898f115a492c0f982570e52494c69c878705ba0cd415249959c923914363879f0dd61c2a134c02f01b60ddc4ca850d13ae09a44ff8079115e4a3c98d49ff83fa07fc0258051004a0984722426986ee01b413482d293af00240fc81ff023603144519283126d26561bb80db00da00240fc81ff12ef033418d82d2926f143428f931b1d41228e00482ef063624ec724479b85de033230ec50d075f1b1c26340db811601b403580db05a509662738ea882b71bbc3ad8291066e371a06dc08b00ca01ac034804b014e01b416b815b0a6e036c75a8e711b8e3aa46c984e72255036e06d82591bc237644bb8dc284b3096445693d12496263c255896d075e3c7a255ce8125e63a2206dc4e7095600bc6d18e311d022a7c04984e501b512ae2738dd882b701b4045806b05ae0194034804b014e1874255815b1bb213b46e8415b80da159c6d18e311d022a7c7768029012613ac06dc0db1e0a22b40ad8b8d1c1112ae032806900d6012c2558da31c6237647408a9f132912ae025806b00d201941be86390c5e12ac2a4437d9ba238a46ce8e7904b200a4049832b06f912ae00e80090e4a1b7c37d86bf00ca01a4035804b0f3e12ac6e18dbb1b061bac0148079115a4f44925898f27ba1c2c6f486c50fa63792255c06900d6096445788ad251e492c92a8aeb1b1d096603e82590955187604580651b8e3aa46c98ea109da2f1412c458b862e147c0654511914651a2255c1b51b110e6e0c981ec85e3163c6fc421f83f207ec5ba84aa843b147c9ad421b83f207ec4f5817b940a08bc50540d9a6be036207ec5250d59036698f8a50816b07f40ff86bb004902a635987448013002407e8ef113fe036472e803b0012136c07e8ef109e23c2405a80a9024b073c03d40a9816a05ec70680d91cba03f4778800909e63c6c2788f090daa00ec12e84db1a76117431c81fd03e607e4317863503f622bc94792c70992131c139893b0b1219142c583a908d21e6c6d382f1015e144405880a911360e6c29c8ddd14de0874092821b0c39087610e821f126d02d607e80b51de105ee07e8ef1001213cc78d84f11e12136c0bd80b5809a02d206cc00909b603f477889d70082011c6b78e0d09e213cc7848f1b039224c406c8a0f92a222dc03e40d993ae01046b780451b4e03dc06c8ddc93af002407e8ef113ae13cc78d49d7801203f477889d713ff13d46b749d78d8e098400484db01fa3bc40fe81f903fe00bc27880251e12012c034817b1c6a38340de807b115e4a3c26494150b123be4797499580520964049837d81b622b2004c1fb18420024008837d1ade139c01784e51e363c241bb80691d0a38d44ca8e5d108620dc76b8f2f03760f6444e4995801201a471a801106ee3a140328ddd00960afc757895510863b5a4aac32b03760f6443a934705190df602f800882e30b2c18f4009888e07e422a81711e360df46d3800912aa03646ee800f09ce35bc01f8041058e383472e8ed7078e080c07c83b114e9036607e80d892ab03f4778853906fa369c0b88f1b01fa3bc422c81fd088e07fc00784e71ade14dc0128f01064a37741318e8508b207e42278f2b06be0cdc4ef89ff0156283a1bec1711e3607ec1be803d1ade139c610437d82e23c6c07e8ef10a6e3cac37386c703fa07e40ff80c506ee009429c82ef1d0a09846ee8e5d00aa0cdc01d89d685f7116422381f903fe031c0658045063d05c64ca80fd1de205c4017837d1d5e288470682fb1cba1b544aa8e85056e3b5c0e3903911de4f4443a80b492ab05c41be8a211c1a0bec72e8eaf01fa3bc40288a8b1542251c925875b12a92a8636a802f04da3c2407e8ef10a7227ec6ee8e3502022e32545c6d5005e22bc94792c704da09cc78483b7106e3cba538c261008a0092510c37d08b207f422381ff00862884a5d831e944307e40ff80c486fb03f4778802f03f60acc15f82c91d0a397476b80510daa0df447388ef24964b249aa8f3514e20e341c0937f1bba2884706804326b615a407f84aa94e31b540fc81ff018a010c7068a2184da227c784437d8daa07e40ff932920720bbc7068043018905c607e8ef11b4e002429c85371bba3cac049837d1ade03dc02682b302e23a124cacd6f06fb116422381f903fe0b14165808b063e00f4062437783fa07fc131806b004903f62a586270c72148c4ca8ddd06ee397407e8da706fa4d6c177803d1ade040c270804d14371b5401d93432651275e5819328932b03f46d3854b132a3abc1be81ff03f601941c080f4932b0ddc07e8da70a9611642238361063e0df631c81f90c4e148c065437781fa369c0fe81ff04c20114012804b06ee265474280fd1b4e01142a5863903f2189c0ff805f00ca01a46b78ddd1c6a040c291802f019a0c3c757832b062601e478d88ad24960a4414686f107b23cd44168ed686ef0df402f8376932b01ac1bb48ff837601f21bbc0fd1b4e) (ReplayFast.packedGroup 6 0x45475a815b066e23dc9df8257014e4fec6c9425786ee01b40fc81ff09c23a8428f80cd10860c6c16741f382fa01946e3806f06ee39c402880db001207cc75281151d6a44ac6c9802f225a087475041f382fa01a471181bd089e01bc1bb845900ca0d5400e8e7100a2036c37b80090dae18bc017807b115e22b4947924b27f2056c75c8eb50e4a1eac3bd86bf0fa620c41d3417d80de0ddc738805101b600240fe81f903fe022c01280b5005e098472486d502fa12ac0f98ea504ae096471181bd00f622bc94792c722da4ca4134c50d0f350966130806d059e3a94750862f0c4e18d412c81d70b3e0bc434786791489096675281fd0c4e07ec0d0874d0bde37e417881c913e9095e06d806f0012022c05a817d001d07ce738844f08aa227c4fd84f71d7a0ff471183e1146105f636b84e11d421ef428f874280df036c008808b008601bc0be84e109ca27fc7608ea482fb0044045804300de37e40228e49004e036c0f982b71d3617240be8ea5009e27ec71141f380de004401380db00da00240bf8e711d42030475a912d04ad05f639481c727a623ba060c0110182022a037c0110116036c03680090c7218bc37b806f050e05fc0be8c6118ae15220bec051008a010c0138009282e05f46f88e01023601e450d88af115a0bbc947924b22da1d6c28693771c2105f6a0b8051008a009c00481f3115e22b4947924b0eb605f408d825904da131c72a8f0d0a1a286c177937684b3011400486d5018239820bec00502fa3ba20f9c07928fa046c77440c18dae1c943d5874301821d12037c0db00de07cc279800e83e707cc03780db0022022c022804304b20cd408d82b704d10cd606d80110116011403781f304b2009c19a82b710d2072403e88af251e4b1c253817d1c99129e008808b0086011413486350c4e167c01387290b1e04847328831088e18bc2278627096e1a3473684a70cee33d2434ce551d9a1b5443447298daa40e2290c52114b204e453a4521827a04ec528433581b60044045806f03e6010c12c8e05066a0adc6fe43358022022c02280431be21b54700802701b600240e9807d115e22c494792c711aa45b4994850d05de4ddc708878d0a4109a670080051d8e1724774425989ee003a0f9c06f01b6004404580450086009c03681fb1bea391436a817f1cf2046c5f588af251e4fb473e84f7184105fe008808b008a07f4317863503f64b9c1678439105a108c421819f0b9901be06d801101160114021806d09ca01bc0bf8e7d03bf210c167417f89ca036c00884db25ca022c0228043004e1164223844f08aa05fc29b8539256a029415b8819078e3fa41fb8dd51caa38147868ecd03260cbc1d881c7166d05fe27094171c0200144fd88430daa38a47638b8d11d240e2037c4e509c2136c9728009020205fc0378e0082ff1ef429c851f0aee17dc6ea406f80de01cc27084db25ca169ca0b8005113e27ec36a8efd1c52048c4218ec720720f7447393f702fd036e0ef84e703be036c004825900da07e40ff84e11dda147c0f9837712ed07ce2728f0509c23bb401784db08b2113c00880430e5214dc7048f1f0a7237641ad804d03e601d479e88ad1d024fdc3819487014a21bc2d383d3287e38c20f9c1ab035e2d6c71841df83e6077c740805101b63aa4017800903f207fc451801100ca09a419a8dd900f2396445788ad06364a3c92580cd281614349d948a383e6036c0fe81ff114629c472c48a381b6077c0f98e811d520144017872900f222bc94781f9143645b430ec2ef0a1a032a0efc1f301b63aa40fd8377008601147048e590daa1ca4434861d1da6013c718928d0356077c03e8f05115e4a3c1364729823604047348eec8c3b07cc06d8377008a396436a80431c1200bc03c8869115e3b4c947812127da3c8c41d8f04866b1b54017800903f207fc1348079143622bc177928f204e0332134c11b043a3bb20f9c02f03e6036c004833504d200440258065043a3a8430e8e7884d30cd40f982690a6e39e402889ff0a6e151c30ecdd1020253044b64269866a1b1c0f980db00da09a475084ab008a0b4a255c21d001109a662b94c904d20134255810100f112ae45693d12496263c92984aa84d3370c134805112f90cd60f980db06ee010c394861d02020cd470085391b711876750853901fe371a19ac93706ee0114381806b0d8e07e4080826913ae1b9c3c48989131e4a4c94792c727a2163c451861d00f6032c19a82ef0a7224ec00249378a8e14dc750893182023742394c0db06ee011402186c703e624dc3948df91c024bcc29b8e108e530ddc06d8043008a1b1c49b81f303f21ca445788ad251e4b1c92593f70c3a132449889950a6e001449d82ef019527fe29b8ea0932b01ac1bb80450d8e228c021806d08b207e4227899506b6029416c842107d227fc7248ea11d4a09cc278813d162d27fe381833500d64bcc5a78ef5180a13c42d3948693af265413492f31b8d2656068826925e64a8a394c1c100f90cd60268b2d1ba109a631c862f0c4e18d4a6592cc83e7036c0178269008601140f983350e521e7c363870f126f00440fd8989131e4a3c96393d1099201e403e804f0356228c6f7928d16b63ff2451cb83027609ca394c2690d8e036c0228e49005e0cd40218df910d23a6c2a5806d03f630840e0850100fa22bc94781211076)))) (q (q (ReplayFast.packedGroup 6 0x8b411c8a8081670edc13940a7a66e0a42042c3d9052501be03081a8801f002431c845903fa18bc22781ff00de003c0428d591ace036c6a280b51ac6045426e80a71aaa0d5419580b30182286401281f30a9103060378085022a002406d80a71ab235146aa832b016a02cc6b18109099e113c22c835503fa07fc10f40b38c7218bc0608548814f003c03780851ace02d46b18115016613740534115801e01bc0428d67016a358c6b584e91ab2036c6a2811506ee0c4c6aa41159ace358c6b584e91ab21e7c05986270c6a004402185011a92167c18982690b1e355468692930dd21b9c6bd8d730eda0fac9b940b581b6116422792b301b6003c0378085001202d408a87bd055a14dc15b80b31a8a35646b9832f1a6e357c6b384470c4e115431a8377008620c46a4859f078e35dc2c78c3a822b02d40378085001e359c6ac80b31ad614dc6b987890dce0ddc0218d4909c6456a05ac06f010a00240078d67022a036c6a28d5500aa3554059851f1ab214dc6b98169016a35aa0b4c6c709c625f205ac6d70f7a05fc05a8742822b021403780b30012004410e40db80ca315c29c8259010a01bc6b9800f1ace356405981f91ac61e341bb8027008601146a48d5109ba163c36a899f09920454177894b251e35dc06588d51312143497985611ad619dc4188d7e814f0ddc15682b7008635446af85c91a91021612b81fd03fe0214a5b808518ae02140458257001205f405384db26b605a40ff81f9018a0bbc286821d08b207f4227835501b6086c287821f93be009210dc0a709b6095c042821b0115036e0ad80da810b0214053c0a700be022a053c257014e017c621421b83fe07e406282ef26b614340ad40a78012095c0be80a700be023c1bb843905a1056e36a815a814f095c9ad800903fe07e40628739014e087412b82b90c7211640fe862f089e07fc02f84d9004a315c1aa85490ef620441d38883110a087c10d400f801e095c02f84f9188613642ff808e801f01bc00481f90166356400784db09e213dc6b18d6b0f3e1b1c1788377004e010c0228d491aa204546bb86dd066a2624979870b1ae61ba4392934b0fa635ea19ad28f258e4c6c30e80cc85e313dc6b586c71ab213c46b1879f09b63554375831322be35144c3924b0a8e01946aa86eb09b635640fe81fb1ae625f41968057051e13346a683d30351077e1fb80a4801f003c03780b3001235640fc81df1ad6159c28f821d0196009c02282ef0a6e14e46a8893b1ae635144758789065e041483e41df81660bc41bb817d03bd0bc605980110086011497282f10f7a147c2fb857685e3227c6bd8d511a9227ec6a6844708aa358c4218d5f1fd20f1c0d883dd07622b0c5a0855b0bf232aa134c0b3008a0b6212bc011007a022a0bec1f903fe0c6c062415b8076056a0b4ce49007605f208ac121076e05a206dc005021236fa066c03b0daa4ca2053c1f903fe031439f80c680df01bc06d80090c721164317844f06ee0334045806506aa07cc2a4806f06ee03340458065022a002406d844f08b20d540f994c900d2095c3178455014e387c74484e51cfa20ac41e884325b60ff47488e951cea0f7442e8c84814f036c08a825700de0ddc06680a7011601a40328009089e11641aa81f3005e1ef413494c900960bc419a82c3086a4d3455f433589ca38b44aa8ecc85e3029c223844f107a210c25b8e39156909a66e18de11b76139479e81bb1baa210c6e640cd80de0ddc12b8115001209a40668051009a3d0429c8dc284d30ddc08d8101043a37440328c56819b095c037837701b601b40fe81ff019a14e40329417004a09840ef40cd84ae0024037837701b61bdc22c862f089e0d5406687250f5614dc0f9877b282e20f444f83a6819b18e4317854904ae0024037837701b6045403681f903fe147c06682ef06360b3c421883f09ca39f478682f91e1a1e2c78b425781b607ec12b84f31841095e037837706fa315c037837704ae01440268dc284af01bc1bb811504ae07fc0fe837d004a098405a82f101b6002419a87ab04c201bc1bb8115005e01e445788ad251e492c13484a70a1a45b4263850f087d129e06d800906f71b5c3a1426983f207fc722837b04d2286a1bec2f101b600240378377022a11640fc844f03fe012c032825706aa07cca64833506360334286802f00f222bc456928f249626bc26388b906fa1a6441882911d2a3a2434d87a10eb10df601784c70d321b441488e8c83e7007437b86d703e50cd612b837d066a246445c437d83f207fc730802d143601e417788af019a4a3c8b7433583f207fc3c6833505de0334286837b0eb62a4447b437b9c8a00b4367916c866b0be450d8e4485e301bc08a808b014e0bc4995804b01b6116422786f706ee01a40328355005e01e4457837b066a363c6c48d8312aa366219ac455089e0fcc0fd83351c3e370c28a809313d22a4c3d98ace866b129c19a837d1b750dee045801d0012254c1bd44a79b9a0df628a8910866b113c22a83ff07b20fcc28a8ace85e3012c1bb806900ca0df20f9c7250f561dec0f986be84b307fc0fd835300c603d212bc11b126107ce317844f08aa18d440483a710621f7a0bec00903f207fc06380c50a1a0bbc18d8e490daa056e2639283265104560f9811509ca3a9208ac1f302fa01946e3806f06ee39c402880db0012) (q (ReplayFast.packedGroup 6 0x3b5e2438e290ffa05bc9b44ed387ba441a766c49b01e65292763d455059d3b0600f8015018d3af600f80c69c53196c71447cf8f9e14ec3e44eb98802339275acb4706da33f2757c03d018d3aa6355877a9d4b12449364ea1871a124423893629d3705bc1a04e958be24fc2748c7fd126510ee168843b05ad0d26067834913893a3624793b49d131bdc35f4e85872621dc9b74e818e3e0b5a73ec885074d0d361a48394813b0d3404e4e79a6ce328273ac4830ea6196c88d443b808251c21a0c4870ffa4da434d433d868210ec19e4e71832619a49f94e698db21fd2732c6f510350e0e2478383096d1dde3f786be88134b64204430188ca0c023b8c7710eed367672c8d9d0191398626685769cbb00440ae4e59803200440644d3784f634da72ad2ad2461393628f86ac9c8b4be444991a89c7b1b743a24e3980ce0d6271ac2e727e91e8e45487a28a0f141c4684e318cd64b6a716c6df0e8938a63fe88649abf06640ca802485db010c02283cc813b02741764d3b8b0a18ea4d2c47702aa34ea3a4c6711abd1916057872f0c8a23ca2d6c7d708ee07e4329909b0f661d242d689fe8bab196c3fe869b0baa15ec0b789a49c4712649e54e1f892e0fd26b1c6711ac5386e23b8155079a01141054e1180d206926c1c4971b05205e1ce88169c1b0b4416c805d255d382638c82d486771224483833a9a73053c69c43e3890648f447883e30fc50f9e24983e69c0b2214a114e018c221c6c4274dfd89121d4c19f4df98922490a6fac671249d37c624892389bdf31ac0558be0910f37a465043e7910e0f9a6f4c0d7185d37961708381063d23ce2ab836d09121d4c479418983124cea39ec18f0e79378624884b89bbb1bf43bd462b8c56376605b80a09bab2cb499d4dd18b06202c3f68b1e962f1cdc58b86be9b9b1ff40b78f8a9b8f033c4148a709b870e741f94dbf8ce236ee9828061248536e623a8155017a082a1eac05b033d0cc61ea83309b6b00f40474db193961a6a6d6c01301e92b7e2c3863a86f319bc1be82f106f10cc624183db06622b7a6a6c671260a3534921428188ea0a040aa83c69b53479488781bb1f95369e2ff81ee9b47016c0d24da1807a0c726cfc49309710a0e14183ea9b3b00540d24d99871a48ea6c9c38d0979363e8dd91b70efe46e26c5c4db0e19362616c82d11b0b01749b94b2780ba2c9a6c1c19925e935fe40984ce9aef196c4bb4d73817a0c726b7c5d524b9218643081a492df19cc24f896e90c30e7c09383c68c37186c4304d6388960e7c6afcb2d24850f8e1f1885e9aab19a43cd4c858c2232126a8c72f1a3935360c18b2c9a931fc413e83cc9a8b292c06784cf0ede087a174c2e9162d3506283876f064d34ee13d83c69a7309ec1e64769889a0c921f3c76907cd34de0a783c6993f016403081ea990b1c7c4274c7f84ce2c0a630c18d0775316e42c82e508bd0f7e334942886770f7c19d400b8312002a62bc2830fe20f3261dc5d324b9301638e87c696af060c2c04b2d81de2d5a21ec165043d0f9e337837887c710f419983e286730ce421e83e681db03b45964beb8502053c1e64bc5a31a441c1ec91dc971b09d416a49039206236a5c2cc7f01ae30225c1d37f00224dea5adc673249d2d3e0a281550049298e2c8929292df25bc0318a62968f0da41ba8c9e966f114c22283c8965b039c0124b23a60a49840d24b1f87421f7a288c51100712c5e283832696070e7c01245ad828a00922bcc5790b592ae691882110086032255bc2112462010c9bd4aab9102129a550c06712dd2a7e00f81a4952349341394a8b8cde1caa538c673093e4b6a3bbc7770d7d1b3e32886ce948b1844046850094431dac1c287c8902f125c22f47d788ee1f5a318c6310a45054e0a985a085471afc40682a307e9203640688170d7d1d8e3b187670d7d27fe23b923093eb19a42a449e989124f823dac6310f692666375899893bf01548a3450f90f6143a0b4c4ef02d12556028895493af07e4a51499f80a2435a2cdc4e30b35265627190008e93004c3a4497789124c722f7c6550bdd02d611a80b492db1b14a5540b38da602ca4a9c369155524de2c2946e926b15f4a2f493184a6527a48cc47725392446028912291d700ec4cf48b980aa502a39fc3810e7d1a6e243869a8c9f198c327461d8cc618721bec66f06f9228e01d916c82fb01140be486980d22d6a090c4e5282900e601c81208faf194489b47d3892239423dec32f0e461d623d9c1f912691e86239820e877719c431c421b8dbe086a0f9c3bb03e51e6e03594868e9b1244a4b473f893a1ddc14d926e8df3199c30286908d9f48c4108809725511a6e32d90d08cef199424c83a68c9f140c2b485488c73126c07982288c5f1bfc2e184d8882f11e496f418b892e0e740c5841710260fda313cda11b3e18ea30ec64b0ad21a321efd23d10c6217c30d83df0fc517be2e8925c8acf1254591450f89021d4c1b59170899f19cc24f83a68957062c24b83f2894f1da4067443fa48630821f5c47522964a121bec775101e1caa1bbc81110910cd6408872a8627018c9b9425984b21522178c76f0d7d09a62b5949484b301949bf421f901e50ca10ec49f26c1086e022831b050907ce09487d682ff014492941698d8e2d1ca0a4115a51e4b1c37c40db8c9e140c46840c180b6049c0ea81a4816b) (ReplayFast.packedGroup 6 0x46a4485905701f203fc0838b851416403c3378fa9236a020404680871b0a15dc8c186530a0602e41ec863b004a04bc877409f9022204c4358b25087230b4650888719ca34ac241809f209212a460981770cba40a411088e1121a03d4189c71f02f103d6827880f0f0a4e64635409f90222024409886b164a10e442a831300de19bc04f81ef10560b5a04fd02103f20204046937f01ea3084a35809f0aba161c31d86530aee45e487483d92339287603392ae92170274189806f19ca460c1ec90ee901f203c4098b8b209e38343c2878f04f2414c8288725043d21ae239917287df1a5c94d83ee887b08ec61743ef92160fbc04e8887087a02746168b2508720e5419f923510d62874426871f059630842bb855d23f213947e04a1d813a30b459285ff0c22339461085770aba4774834920700de3b4a435c43d013a30b45928439072a0cfc91a8ce510d61c7c1598c210aee157450e90671a8a416250ec6970cde151c395486b872a0cfc672843d013a30b45928439246a21344238611184215dc2ae886b20ce416483083db09ce41141588f5e90d70274616833f246a2c9423c86970cde1cac1d3876f07ae113450e8743224612a467f443d813a221c34b8811013a30b45928439072a0cfc91a886b1c1210f4610857719ca1574834831300de2f12435c4390e3e0b2c4158c210aee07bc2ae806f20be13947af443d872a0cfc34b8811013a30b45928439255648d47048c210aee157421e886b20b212a467a84c119dd21ae42a847903f221ac9338809087237bc1bc814b1a9110f621e8d729c1310e40468611245e07bc09f8069035135ce61085770aba41943c29060887b204421c8313087a35cc16a4c2d99fa08ec6164a1d84f21b7416a832501024dfa505ca0b01ae28726f7c85510d6499c404902107ae10f41bc86150e32117c9a282d4887b098413c8311087935ce04693ce80df40840374d4587b641121f7c33f0d2e04b623984931e69027634b8855067e19cc067812d138a35cc1eb849f260a07e46f7809d27d611dc3ed809724ce002a04ecdef067e04b434b8d730ce6033c4e283d7093e4c1426781f907de027423c8f010e32351434b409d938a127c067885524ce117c704809c9bdf0cfc0968afd26d935ce6bf8696940b09dc6b943498ca2167a096ca050d2e127c339833f03f221546f78349138a4c1423c812d24ce2cb4808c0bd0292082a6f7c697093e19cc19f88551bde36ec982812d1dfb127c6bf835d034904b623c81f9025a049c183820a9bdf28141a4869687df0fbc6f74a058d2e0cfc2398de108560fb626784731bc2127c339930507da36ec4e280cf03f221546f7845f013a0c1c105835d28350cfe77e8a05128612fc34b8e09067d3d4e9918f5302223e72704c49f1a9a09dc7044f51a022044c08c8f50a02340440858faaa247476c3c791d89c13133c40484390ce6493c06789c507ae127c6a68e0906f128165028247147138260438e089dfb0cfc34b84931df9408600f801b01e93c0621c843b05ae213c642808720750d261a483949bdf04b430a490ba8ea1a5a19fc33f12132f841238cfe8fb710b413d8087059d18563ed822a867f4e6c34b84932846330c34b8493273634c45f08c6b1bde0dcc1178c2f099e033c33989c50fee1d3c927930501a233940b382ff19420d2491942ff873211ac0fa82dd09060cfc12d89091216185446c928b1246081417f83b107c93ae6043827f05a91a5e34b8d329c8b03c41ac464788d6191c8104d518866364a471c1f503ee2dea34bc69711c633fc126843916d1238e34b8cff047630bc9b3869719fe08ec617824717c234c41ba88e325f232843a98d5119fe08ec6178671249e091c5f092351a3a155c23c8a4b1c8a3ae47808cc29c8b47ac8ee85770a7602349e14d5199421d4c67f92f9072a39148e886711d52493c8e78ce51aa2100484d8cc2a1a31b743fa4f01829636e413a8d63078d39e6329814921a1250e4a1824704762dea4a1cbbb045e304a487c9430d35238e9b6869791c6243c34b8437226d1a5e23884910d2d243e6c988e3a24610dc73c91231a6212f41b08c6b185e08bc245865f17c211cc4d084b919ca123c650875305ba035c19f923f121e243469588e3139e088443281670fee3c025facbf5045e2e6a73cd123086e451c891849128461d3469884b908c211cc6358cc317c2339469581f51cf239d616e8e74a28f37d4891d123226d0d060bb8340a26f2da411a8c2ea257109c9ef51239e7a4e6a88dc19100b207ba86bc491207938a62438e28a1ab11c48a643b988c60ee26a8cd5118d5434605f820ca0fb4d9c617461b84be4c2c14743e3a47a214c30d83e2a0f3202c40a8736a07f39646da4189965a062401250398b0a04cc22b863aa04f1bfc998500188b65222464c2dd08d2232257ec47315f93ff61c9936e9fd339844fa4f458026007c0b04f41817a084a754d2750e4a3aa279ec47309223cd621a84b89e5f3474635872f1a613cae33881f924ce194c3d9850324c21d22791c53b29293c7e21183f49d6b2d1c75a8c889e3709e41684f0d863a1c9436f87429e13008400e80f49d2b204474a4f018bfe213416581ee9dfb11c434b4ef988060f9277ac471071a45ca778c48320f13bb63ee858504550e961d283f48f931db43e44ac78c3e2b1a774c4f5011d))) (q (ReplayFast.packedGroup 6 0x14d416282cb0572466c8ca9133230600ec1d980e102f223b487292d9037e334229ac4db062620b441588250a6a456c8a58fca8a6b2094415840f0a6a0acc8ca84e51f3114d6412881f0626103c41588a50a7214d44948fdb1f523e4c01d83b3124e038229ac02f09ca23ac90d9195237e21d415688af22d24b1c070440f89b605e4412882b103e0c4c41690cb1dca139426d85c30a6a0b1415f88a522b63e347d4853907b2015c7b2832b051a23e496c840f094a3ea22e1c8251056207c189871d21963b942728287240a447c7ed853907b2015c0df82cb119641ec8e9853710320cac1ac828d190223e496c8ab306ea103a29ac8251056207c18990cb1dca163436884e50a6a00ec1d980e10d3e239c47691071f1a492c4d6853905961f9c81690ef0d4622e229ac8251056207c189871d21960a1c73790dd1cda00147c983d90a7214d416588cb2082451429b88190b860cac297835918f618ec06d86491fd13b9614384db243647e482e8fcb005e452c0bc8539221e23ac1ec8ee522a3227415f9168a0bb0b141659169237e00ec0bc80e111ce492c88783d900ae2274146853906564172865c4db0a96229416282cb057205e486584dd243645a48df910f00760f6402b80e111ce492c3ad828d24320cac2a39072a19713748ca4929858a0ab47cc469f837e1a7a493c8ed25b2334234fc3d9081a249c494924b0d3d24a649489271356492c8c850c388aa113c1f9505da0e606fc8164f79a0ba3f2c0e58f78a0bb074c0e390c299531644654501387620ecc8654ee589ca00bc8ca91bf12aa443a475c4e520e522964528fcb09ba3f02452c4e509c247e22e3c059011d0c4e4168825114a3edc47591a9022e2094416882b23ca207c8f688a51f6e04844a888b7005e171c03c804f062643e2475c825105a20ac8f2881f23da22947db812112a222dc01785c7056646140288124914b209441688a5059646a2452c825105a171c40f91ed105647948b687191dca47a4162915100764fe44a389512496229438f871d057223ac8c282ef24ea47ac3ad805702f24632772c825105a3b94412881f105a20ac8f2916d0b8e23ac17b8ee5858a45422e3c82d103e20948f686d1105647948b68ee51dce136c27284dd1f6e477429c81791196417487c85370b86171c029852f23d618ec16591a9058a0ae48a8918500761d6c47a928f258e132c86680cd0166143480982ef216e0824065518da23e43e48c690dca3231f9c3519036a31b00ec0705173a69e09ca8b7cfad03723dfa8b6c58d23d9342643e8d3495eb09245be455b8ab62bbc2a68af48ab7156c2aa8d08a2cb378461051638ab2157c5744e5d803639728adc4e51f6e06fc0bc8f8ca29706ec0bc910e842719341094e01886e2234700514780260044044890aa26f183c9c547ffa94e1d0c42c87fe9d370e6474d51238ada4c5a874c38d08e21a9a834c49b0ce62714982818301d9419e1b884ac990b1004256493990a60b7449c8976890b10e46424221890a088269cc42d1a7138d62398de096af050c5ab46f98c921be2059c03701651dce0758e3485d31dcc174445988b2003c3968447064540d63899034a0c301a4a0c4c7f88ee2d3c63f83ce85071b6414150478b7e4112595c4df1f852a7e54f904720de0cb48264a9f96562a7c8bd505f8dfe206a75ac6111d69416632b86591539415e250845ea0ab18b431b8548a08b01a426c50438032004406250298e061afa807ccf90ba233ea7fccc2b0ba230a24fac9f509b10bae17583269f374b4c3844b178d7e0b9458b4f5f889611041e44f53803e00540644f0984c23c2205ac6750169205e0fd88168a4f0c3c2934f0984ca0c7a780c17910953b4e84d8b889d6b17fc26c42ed85da4dea691c2f705ea4062679cbc119e602b45734a5394a62d8c2ec8d2294a7177c2e88b6494a3029416a40b5963202d433a8b1914a6091453740b5816a08cc5284e099ea64c8c089811d1e9d37be23b8c7f07960f241308b4e9b5b0984a414d4984c235226cfc0ad16e12e663558b989b0b190457b4a7b94f62b641248bb494f7094c1258a7a9ae719bc538849f02f24c12321c6430c7e2f5a6a4c263059d351628c8c5481170bec0454d1783c2076c7fc4cef815e02ac5bb4c2d829e050459649318cea24c425f8a79048a29725e2c4d90d6a161a5c4cb7528fe092c11f8a6e970b02b45c44b03a4ce2c0c22f4b2b865e0cac8c84a9f866e46ea50ec6410c7e345a505c675164a282c11c8251151d282e529823f14b924d64808f9f038e429a480d19f1f36072485147eb80322a7a32ec01b0022058a110c65d02ee08823bbc7eb0eed0eae9cf890112ed0c0623f865f10f6214c1b8846305ba25dc4e589d3251623244558301075612b23d1c7a3139d242e30492a503e10fb61f68afc91c3027458446978dba51cc3a1433f8732232204ec09d06c20cfc34b929b1d6a11cc5954887892644aa435c6511269203e2398d9e87df3c2435f40f580b236b4047409d8d2e4a6c04e409f8dc21fd204ec697013e19bc1d384410e56388c1be809d067e0fbc4358b25087230b44438ce501ea412482a83db07ba410c50e902881eb10e41eb853b01ea1c7c610855d236645e41ed919c81eb10e442682d703c602049bf820a813f027434b833f07de21ac592843903f221544098811013e) (q (ReplayFast.packedGroup 6 0xa3a060c2bd058a3aac1558e8305820a240608e831daa38cc1ec845708a20fcc22d861b0a8e0d5c2f3461b9d063b5471983d908ae11441f9845b125d0a2616282ab1d060b0476a806f09b60af422d845108ae05e479383f507b60a2430d892f86aa179e7558ed5089211442f3461b85120b141558e8305823b5403784db02f23c9c1ed845708a20fd415e8eab08b611242a383570bcf12d4268c4a518e90a2615e82c51d560aac74180c1865a0302037c2c1057a0aac162845108ae186c925806f1daa3a0c75582891c661344a5084f91e4e0fd4702904689a301bc162861b24960b0476a82ab1d060af475582891c66215c42a84d11bb60cac02a88b9051a4d5437283d316923c9a268c2c505560af4160806f1d56186c9258ed51d06216422d863708ba18b4228862504c2151c1ab8f210a721bbc196828f09a20f6c8138f2689a33c847838eab0c4a18cc36f86e11e3a3c942ce858d0f061f2c64c428980ae0f643ad828d018339b4790406f8c36492c16082bd0556323c6688989251e01bc06086eb24aa0a242f38057206e1d6c26845e79c4e36f471785e71c82216431b845d0c5a189413090270dbe1b8471b8e3f0d9614e47154289a4aa1bac1448e271b7a528472085e787b60a3c19685471c750a26375903727ba528477140c180de0aac71082c11cee115c22883f3057a186c6478cd1131a4af4a17862d0c66030437f8e93051239fc2e685a907ba25240468cce851318b422884f911d50306144805f10b2215c13086bf0dc23a3c0608e9307ba1f4440285a70b52136427c8e7e8183215c42a881b29420302144c85910ae215413086e50dd21afc74986e11036528474780c18b4e39fc2c681bf0bcd01be15582bd0582186c6478cd113124a3c03786e50dd624ba037c2ab057a0b0430d8c8f2496215c42a806f01824954a4283d30512311637f8b498b96206a144c61b24961d6c160828909a3373c2a38edc8513186c925875b26aa37ac2a38f4281830aac16082bd0c36323c6688989251e0104228845705120fd449780c11bee016c2a28e7f09f249a2060c05b01820754268808e925f115c22882ab05820a241fa804110b2215c312863304c21afc370827d1d1e00e46fb80c103aa049c2df8ad28513216431b845d0c5a189413094a102f2409c73f84f50dbe1b8473d8e870d963a3a037c2c505560af4160861b191e33444c4928f2496216431b885708ba18b4312885504c2000403786ff2942172c0bc9027103613d436f86e104f20f4c1448e7f27f23a3a144d255051e0ca419682891bae4fe46f34289889211442a387cb1dee12d408e8abe80df115c22882ab05820fd415e861b191e01bc4978ee50a8e14e4622828916913116228845b06ae14e422b83f51dca31145a4ce7f1cee39ec224862d08a218945a44c459dca14e46228ecf1d9218b4312868f0cf2047455e4c459dca112431684510c4a0f6c78a8eff169312d43478679094a0474570492f80de0aac15e82c10c36323c668898b267a492c5a4892f24aa37ac1ed8dce925f18b42288e771b8a24bc73d84f5087d24be3cf8109125d2d261448c4480df115c22882ab05820fd415e861b191e492c42c845b10ae098403783551692311492a832d1bc61bec35f86df0a6e49ec6ef85131ba5311642c885704c237141978e8b0df61afc36f853724f63a1c2898e7a96930a3c63b8dc509ea39ec0848ab280df115c22882ab05820fd415e861b2496116c037828f1cee31145a48c7680df0ca422b845105560b041fa8ee5058a010442c885704c2372473b806f16933b9473f862d0c4a023427a8e7b0d1e19e40e88b489b930aac15e82c10c36323c196845708a20fd47728dc9099a151c0608f0f0a8a384a6e4c2c505560b04194845708a20fd4772804110b2215c130806f90961b8435f84d5132235340374c8fa496114422b8e731d3e1bac3ca8e25292226249478c8f07ea3afc9aa80551b9239f4772c4f90b7e07744c84e7d9d4e0004020854525864fe46fd85891d760f140ea9380991f492c74f949113124a3c3ca8e2510b218dc22e862d0c4a0984a508ea702f2409c27a86df0dc23a8c75986cb1d75186e15e82ab058a261c30d8eab292239ca4a3ceb70f0e3a8a30dc987128e0aac668861a9673216442b82610d7e1b8401c8f248d971b2c2c685130985186e16282ab1d060af442c845b0c6e117431684510c4a18cc130861b1e4e409ca5086c10dbe1b8413c8f070b3a3c74792858d27f2130c01a850d0a26369477793cd09ea0d546ed832b191d186e16282ab057a0b047418ed510b2215c228845704c21fdc37883db07ea381435f86c10dbe1b8478e8f2500721f44705861b1e422ce4736c32b0a8e376a59cce8307b61bc402f845b08a20a3c47c88e5100a169c8ae80c10a8e023427c8e3306aa2ce40df8f068c370cb4391861a9c0b3a0c1ed845b08a21bec1ab8f21065a31dc268808d09f231f459c8f070b52072c71980c11c15334642c885704c2334435f86e527ad334636f86e119021bac7438e8f0f26434a640c97b20063cc263dc2f7265126b6585872f15ed24a6239820a8fcf163436887e68a230ed428840a78dd6029a493c471072212ea475d3051841229624f8e0490eb124c73e469f8cce124498245c38a064b5a29ac02f0d9a1322207c313103e20ac41284db081e) (ReplayFast.packedGroup 6 0x23ec94793d1007214d403d8e0b0b1225d60d593808db7098436d4911805201bc1308d6d0db71b6c1a3c85910ae3a22014c4d1005601bc38282d70052355c37586c7068e000402a8d4712221c2464789638a8e35d2488c6eb13124a3c03789110df635d464789630a7235924b1c06f05164c6c6a1850d12930114187937a9223216442b82610d7e1b7c29c8d7112ae35921a3c06f0dd6215c42a8347130e492c9aa94851afa0f4c622434780de01a436386eb068e35a42df89111afa25d438484db191e45746ba49119b1605e2014c06f0e0a0b5c36384e700524a3c4c4870f0e1a01dc3be86e718ee3a2c74385370f2239ea014c02b09a200a44a484e70d8e50742c4891127a2263c38680770d463a3c4b185111bed244601584d100522524273898512222d2474780391bed2d2627386c710ae2154028829313820f4c36185c120bd261636384e7283a162401584d1005225244b18051039a27024b1c127008e216431b845d0c5a18941308e8f1d2604840bc90271cfe184413e81609293139c363845108ae1fdc37483f50e1a26244c3928f249650847478069024200e473f8df70b7e049c0ec81a48053139c363802f10b2215c37089490dd21c344c48987131e4a3c92593d1283a131ca1085890a1a1fd413d8275078a1d2c6fb8e87038e00a403d8d91009a4dec6e249498dc2139c36388590c6e215c22e862d0c4a098435f90270dca1c344c4898f251e4f44a0e89110b120f143fa49119d26385c02881c713811b0e0e981c71c0d134642c885704c2134476a86db1d11134673b8261005601bc6b0805109a23b8c378870509ce0b5c36186fb1dba24448af877d0efe31dc76c491189ce00bc0288987131e492c9e8891100f2373c08c85391d911b0e36386f100de3584017805104be216442b885504c21afc36f86e11db23b7c79c87d11312261c4a7928f24961c8c4ab82911dba3b2419487bb0ef5134642c863710ae1174316862510aa05e42e586ff204e136c40d86c10e320f4c1498ed4805701bc42b845110aa115c1f984d1057e25246b08e771daa389c02886eb00563b8c27393d7131e4f444e086ff037a206c2de8ece805701bc4a48d611cee014471384d1057e3b549ee88fb24964f444c386c309ce25b476f894d1bfe00ac4b146c389a20afc4a48ed51cee389c9ee88f5251e01bc6b08311061e3b646cd802980521b0c61c494989a20afc4a48c75130a3a0c7198051284206ec47a88fb27a200bc03d807509c23bbc4b883a919a62d24378825f28e20a1479286c10dbe1f4478e894f0e4636f629b8f2099a701146d280f7169714e46ed4b49857e3a0c028830f1b4a00a403a80f7021e376c29c8eee930b13444a48c7508ae11441f9898519a631dc5a48e870d861dfc5a54b4999a631dc3748c7500a2508447d924b27a2261c2f38b491c6d334e63a877d19a6139c3874cd3930e263c92593d128423884668c04f169306ec4e0498592921ba42688c750fee0afc22b845107e633445a4838f130a3884745804f03761eec3dc87b11cf63a1c27686c30e16211c4c7894d27a237dc015807a930b334402884e713092d266688c7716961b0c71b8b491d0d2d2e27386e90e122d2c02889749697263c9e8898727ee38841ee81bb19a64f8c5a585a90c2239fa668c6e90efa31dc6688e871c421b0c02781bb09ce1c34599cb33131d33463be8c770dd201449aa924b130e2d2471b84e727f931de42c8c76969306ec0288b4926a931d615f806f1ada355c6a78c7519a2323c37d8d7499a34f7492589870dd61b1c3844c8f90b21df43bf8d7118ef0c447164c75a7ba492c4c386eb00de216442b82610d8e037438484df1aca1afc36f8d710efe266629b8d749293134415f845708a20fcc037885710aa25246b68d571a9e35f437587950dfe492c40d89870b7a4c446b4494990b218dc42b845d0c5a189442a826112923a0c7108e93009e06ec37f902710361b842de8e8f138239fc4cc88ae929301444a486ff1e4e39043ca81bb169323ec599d3d11383139ca24494980a2216442b885504c21afc36086e1129227045a4881b0b7a2cca5a4c0851c812cce3758051010a1c3471f8e2f133226224e0c94910ae21547198f271e4a06ec40d802f00f616f44578f0713334a3c090494990ae21542738f27103613942de8f06925f16f440d45e78d862cca268c06f05ae1c4c130806f05ae1b6c42c88570d7d0a261ed83e11c4d03061ec8e4080df216431b845d0c5a189413082ab057a0b0403780c105121344a5090270dbe186c29b85390bce373c74f8e771d9e01544cc461b89c6137c77545e789c639fc7538e2f1e1e3c2c37587950f120cb44e044d185560b0414480c100de136c15e862d0c66017c2f385cd22ba115c22883f3089218b425a930509a214e42718e7f1d4e3b3c78a8e2f1bae12941ed903289a3112422884b508b611441ab845707e6186c2748e7f1d4e3b3c78a84d11e1d186e7158ea31cf63b243ca83d9036e518a2f3c05f051201bc26d82c1057a01043168451011e4c14228805f089212d431284db28ae48c43078b8912862a5c570823115010a2603784db008240ec03784db02f2030416082bd05560b1442c885704c2212c37086bf0dca1bec2718ea71e1e1e2414444d187b60cb426842899cfe3a9c7678f151e1e0f6c19686c727b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98413d828505761b0413f802b051a1e443858989251e0b0a146ceab1c66046c0178513009e1cca015c06b0a960be41d7802b051a3b5476f8dff0f22298a146c3f102361e64242896112be22dc4c7807d12f60a321f8cebf1d760fc46fd44858a2615921f8c7d10a210ebe2a583ae85f3049c01282f9075f140478042f98c5a11442df81d9271a03a492142c3805e255a14fc98f27a2073403e4285850a09ec003802905520a9c16186df04fe09f476c8eb31e62320408d8989131e4a3c9e8829f007223fc03e85891c1e25d471b42c38052098415dc85910ae40a2142c029055a216442b82611e3a1c0c17c427b800e00a415382ad10b2215c13086e504f60a1417c8f1c850b00a415682a70552001c372826104f60a1442c88570dd20aec08d82c305f31b7c35f42c39db200c4798870f1312263c94793d1024223fc785802b1c6d0aee01482a710b218dc22e862d0c4a098415d428580520a9c42c863708ba18b43128261050a1e7c37482bb9d7e3acc36f9026850b00a415382ad10ae3aac78e878d0dbe260c790427b84f61e643c88eaa84f71a640178513098e252c94788d513121c3c755811b0ac9001e01482a9054e0ab403788590c6e215c31282611ada35846ad870300d61afc36086df0dc209e413f8d711af21e4c3878989130e264c4d589af000e09ec6ba85371aca148c28987310892114435287e51a3e3ad48cc8b61080e33c213dcd5b1ada35c43c986370c4a1d3c373872304f635943e585230a26347a13dc5391fea351a003cd611af2356c3c9870f131a4b644c4928f00d61c0c6b486cb0b1a4fe46b284c3000e00d42868d430a6e35d43738d5b0e9e1c8c4a787d11afa09ec957937107a6165c6a7427b88b611449bd835a80571704015410d8a1a1d4204fc02f1312263c94793d1075e01e4286810d0202366c9bd8dce8057215c42a870107e2206a014c06f00520aec015827b1ce6355c273802f013e39fc41d8e8f105e3a4c4b68989131e4a3c9e8829f007216246fb8285008e0ef40f284f102c239ec093811b2692388204fc4e710b218dc22e862d0c4a098404f8e93204e1b7c3708e871d1e1e4c0718120813f139c363802f10ae1ba4a558545131237dc94783bd053e4fe42c4809f1d1d0a163168451024200e473f8df7008e0ef40f28161024e23aa13dc28500de00a415d8d5b00560be44c3924b24aa351c2a3806f00561bac14280290576356c17c8987249649546a3848507a6215c42a8d750eb6015c6a7827b188a35f213dc28500de35d42f880290576356c17c898724961d6c000802b0a6a134416187f704f621122f8c06f00520aec1428d5b05f2261c925875b0002134429a8d6913124a3c41a93f91af114d6268828500de00a415d8d5b00560be44c3924b24aa351c03286eb090a0f4c4c4928f107620bc6bc8d7d27ba353c2df941b0072352a268c28500de00a415d8d5b00560be44c3924b24aa351c4d784db0a8e35d43c4832d0eb6015c6a781791afa138c6b488411b0221743504485851e0cb44b143bf9aca13a46b442f980de00a415d82851ab600ac37586c70e1a1c2426f87891332359214fc6c709ce5072142c02b09ce00a415d802b053e52444c793d1005e0a1214fc6eb00a200bc363827b1d761c343638989131e4a3c9e8941d007227042c48dfb0356011c1de8161024e06d4712427b8d8e215c1df86e10fea1624264927700ed09b6385943912e500ae01482c31d0601bc0158e3304da35b402884e109ca3bbc7838841105e20ec7948f271e4a0f8437887d1290a23e4472880110ba36f2136c2c300de35b402882bb1d56216442b8261022e00bc03c88af115a4a3c925875b1e421bec35f86c10dbe131c78e85130a6e3bba015c029084610bc21c82c31d0601bc6b682bb1d5600bc015826d04f60a1608b897284f701bc6b6805110b2215c13088af115a4a3c925875b1e421bec35f8b390d8209fc705941d024e0a7a136c4e109ca3bbc78385bf10de38443558015050900ae037802905760b0c6b6802f1d060144755885910ae098417782790d7e1bec790875b11f64f4408b82f912e61e2c2728f2910823c1a014c06f08a2115c01584d10052244436d82d71d0609b41fa826d1e4e0f6c42c863710ae189442a826104f60e3c13c8311061e0e0435f8f1d0a56369437d851918f23c8466e875319b109ee01780691e4e508447d93d100a2215c29a8e0b038e256c242807b1e4a005413d827f09ca1fd478386090be2069229ac127129a212c2df81d91c2112160e3895b12e23c941d49470851b071c705426d851a00bc303848510423c1c4cf88af251e1a8c78e86cd0a6a09b44a68e0a8d472164188874b129a14344a28e0a890b181c017828d10b218dc224862508ae09842428f1d062231dc3d8874b0f863c847778525225a011410d8ddb079601849bc460789b605e2242cf250da200bc146844908a2115c29a8607079612140908f0703b2209c794912b039a12a45ac448580a21212303c72d1e4a18dc3128633050a011c0228e0b0b46369429583b50b22146465b4535805e01441878da50a32131c242c951116e073403d428d80de1aac36f86e104fe09f478e8f2500a2216442b885502f2172c26d881b07a614d4a42828d0d461bbc19485111e42382c3bd87bb0f72049c28084850c0e058229ac02f11ea) (q (ReplayFast.packedGroup 6 0x1e6c381845108ae29940bc9047109905ce069826305761c0c0258ee7000e39bc1438d81005a114422b86d91e96038447792c902423c6444f904707ed034e228845707ea05e41f9404b88a2115c02580d300d20fca069c29d009701ac025801d1dce216431b845d0c5a189474b80d31e9a01a401490271c863c6438c83d9132a3ca2069c0691dce001c73782871b0200b474b804b26aa23ec9e883db1c8606ec03a84d71c863a5c02580071cde00b412e845b0c5a11440328ded0452040c78185371e8e0d7c19b8bf318fa05cc06988a0850f017c773845108ae0a1c2038599096e20ac15c83f48b33001c73783b3106e3d2a25bc407050e001c773844908ae20dc1e4882b1e9a216422b8633057240d476d8e96880f0a1ca508f29050e3b9c640844908a212dc22b8f4d108e201420383f70e06411a203c6e9000e39bc761845b10ae11245178e19007e078c2cc89bd07521fd40b086dd024e3cec18f8e4305ee0f746248407166126f60038e6f00761b24761845b08a226f41394a2f800e39bc3648ec308b6114498989bda58e26240528709256a1e7c7814805800e32041684287850e3a5c4de884d04c6201415d49bd850e3a5c4de840f050e3a5c4de8f1909c63ca24dec4510c5a23ac13182bb02f22134402c6d910910a3e316845111d50a1e640828f1c863b9c1ec845108ae0a1c1f9885910ae201437f89bd081e1c6451886be937b0a1c45cc00705a1201614380070c5a18cc2e689bc851f0a1c7738c811d86112422884b708ae0a3c47c88e502f23d341fa86f107b6213442c885725ca1bdc2d388050fa23d2c36c86bf094a28ba147c1791e9a1bc414788b91e8e151c6f64c8199020b2c7948cd309c63c62669c05f05963ca41588e971dce001c737845108ae515c70c931311ce492c3ca8e4303ba40ec00a94a10b7e0fd40d24c819902334c1658f2899a73b9c0038e6f0d921bac3868989130e4b1c92593130f2a38647218cb7807e016ca284c8f931201da640c2b11d2d31de4158f4c8a573cec0038e6f08b618dc22486251b6e0c9429582fd1a893116326866301d231142288449260a1ecc04a9230988b15a4281864d03f2198c31d8c45017e2cb463ac12b24c211049184c458c9a149261cc57d0bda1672191c323063e025c95b4b4988a611141e3435185ea0d4259cd3211ed606b47bf44c5805e131403c4b33802a4eda28ccb330a32144c80a4b33a3e2145480d4b1982964cfa54bc55914c71ebc4bb49d58cca1caa4d5c6250c5a1a4a4ccc36d0912489a4c9c471071a3a92209c41325c5261632b8976930711c4939497b8922249a4bac387116d24e6244893892e74a3c45147cd8e3a1f32353c4730d4d258e17e82f5235d258639789e892bf001c72b858d1ccd2546003800505ee3a8a47fc45b11fd25164458692925f24ac98149178d8e00ec60d49118e86379247fc007063d22ee2399272916f11cc25a4875838e4212437c42328cd1fce24987f28ab7156c2a991628fe72214a1547e7893e0d720a9c7f30c12054a1e5c46f07951f9624f949687970e7420983ca8f770e74209848d07e51ec624893d483cb0f3c0f283c88f5f4bdc33f47918c9615a498b475b890a30823a8c0f901fe3d5a399cf6302163f92398c7f5109d1c0624889b2869305341a446df8cce1b6e32686908d97187c91845e78dce179a361c0e125c2102a351c66f10e91a86331863a8d33493407045c18fa21702303c3750f51132e2c884ca8be313b4363802f098e4d042cb428f87b60cb414745c18da600ec8b987e68b2f013408184ed00f1144602785108a6b1b243854511805a06ec03d44d183b6368a261c473276112163338690822f121408b81051ec1121682680ff1f3d0fc623986ce875f072c20642f98a2a1eba161c6090b410a9e324868e853f00ec264428d8d1e224a136c6eb02361e7c13642858d964a3c4c489d484f74fe493b931084f33c942c68d0e83bf08f453540e390b221541a28ddc813f2174018406f963202d445d8a668073282c5928a6715c208dc54b402b842e2a642ff8b668053215c42a86ff125d001e22d845108ae01bc01482ad054e0aa400384db0e061e6c01c8d6d09c21394777802b1e0d00e626d879b0e06116c228845709ce138c26f8d691aca00ae95a90470b7a077a003c02b000e00a415482a7055a098438182bb0dbe1b8401c80e304f2027c08b8e9f1c4a013c0dd8b330e1d038e13c80e3013f09ec759809f1d4509ee08087931de614e46ef4279822e3aaa071c02f022e3aec751886f0e1e3a9ca0689888073098401482bb0dbe00ac00382a9054e0ab401c8eab1d3e3acc751827b013f1dfc29b8eb68073098401482bb04fa09fc13c86e10dbe01ac381802b000e0aa4156806f0072038c1468285013d0a3601482ad0552001c015826105761b7c370806f0e0601ac13f827d0072038c017862d08a23c94719804f00f222bc94781211e0e13c4475409f84f6389c027809f25e614dc76e427b853e1c3a071ceef1d923bcc7158793122e23fa01cc0e31dde3bec77982f90f26380c38792770071038e312863310de167413d80e3050b1e4c3c485371e5909ee0178ed51e4a3c1c13d8a0f27f1038e01782851dbe3b3c07193f8850b09ec48b807c84f706ac9c086c280570984014802b0dc20aea015c00700520aa415382ad00de) (ReplayFast.packedGroup 6 0x144c75986dd1d7605a4146c8411d4d0a1e1578eab1d4609e627682b51ab508a6316862510aa12cc08dc8410519043684f86eb296503760358703050d021603c800710ae021406e8e5b1dde043417782291ada138408d8a1b009a01446ed8e830a8e098c3818f210e6e1e34577422988b60d842248007063a0bbc72d86d500764ca447792c902b6079c0f08f071c1613749f7415b807a045602f808e821b01e406e8eef010a0d84015862d08a2215408684e109ba35b4783805f03ce04540ad90550452411c98280f4845318dc31286b717320d0c292415b8f5a3aa208ac45b08a2056c1ad94a50f5a0454196415b88b611442a392fe821b01e406e80071cb63bbc042802b10b21894319810d1e0e08a4790878d053e09e43a5850d02b6228c4a588d5106a3c942ce858d0f1a2234675836f0ac909e603c8f070c4a18cc36e94a704f10a7e78388590c4a18cc3a28e3d294e3c942c68d0c84533bbc0868f07000e396c17c8da506c2216442a87ad24ea3aa43568e3d0d62143479281150b1a35b408d82d3098a0d4c0268dda821b2154610810d0efa1e3479093671d510436228862d11d604740038e5b053e3c84114810d0a1a25cc4ac429f8f5a2bba086c10d04532e6482340dd810a0d84015800710b20a7c002803b04523bdc373878906a2037448b850d0e961b7477d827b06890d46003800500760d8422d844905de0c7449d92c713124bcc30d84e71aca00f402f81e7011d08a6003800510b21eb41148d6509ce0d4417786ad1c7a143477d88a3251e26244b688291dfd0d4627387ad000e001401d885902b624ec28688ef0e864b2436e8efb02420d164208eea84530cb42288229022a151ca52432d800e116c31b84490c4a0d1214fc08506c200ac003845b0c6e1124312879f09be0a7c19687ad148604541a2c525275d045602f845b08a208a408a8343807a115c31980971a2e023a196c4df06860cb41a28f0f0c5a1894347811d0cf22bb21a1c3430dce137c363879f000e0a2c6c68835068a257c96182b512fa391a1a2c03d0c5a114421f818111d50d0e37384df0f3e216417c89170a6a14344c492c7019a0bbc3a586dd0686425482a4343807618dc31686250c6636bc13d88410c4d0cb60038e6305f236aa14fc02b010a137c3cf829f065a35d43d68d12865b001c6a9803b10b21b9c97989171312143496380cd05de1d2c36e8d7904f621046b4429f8236137c578429d80860252143c423255d0a161b0826d800e0b4a114c85910aa1bec3bd4115856a0d5206ec8410c35021631286370a460d8403c802b000e021436681150dc60374114879304da00144a8803b296909b6114800709be034c73382851082395a114c00708b60d84224831f10b2215c72d8eef05ee144c3cc8c5f14261f2c0b9c6fb0d7d037631286370a46001c22d836108920c7c42c88570dca1afc06e8e5b1dde0bdc2898a1281bb098c37486eb01ba39ec2898a3e822b20d401540dd89be186c4178efe81a71e4c366803b05ee1c1a042cef31e3a137c41a8f1d000e216442b86e31e62021437286eb0d7e098c7434085800e397c01d827b10823c2a03cc83f005718b422881730056012e29c843e805700ac08a8f288057034c6c08f0300563b0c08d8173000e39bc36a803b010a3c640258f4d0dd209b43cf915f1d2e263c3cd93d10b7e01e40278e4280573c0c0698d8102e608a46db80d31b0205cc0038e6f0daa00ec0258f4d00560abc1648e971e521bc406e850d0be2306c6f687870a8e3d1a06ec04b1e9a00ac1578e9705923ca40b980851e32342c2898f3b062e2e6482380dd1c8508a678186370c4a028c08785150a4a2ba2069c173010a3c640258f4d0056079c0698f290dd208a47818287058e3b0a143c0071cde18b4228879f05f236dc84a843e8453017c01580071cde14dc6da82c71e8e36dc4dd8ec282e7021478c802b000e39bc08a8f2909ce137c6c08f0300be079c29b8f471b6a36dc0b987031d2e0b1c7618789065a04441a8417380be021478c802b03ce36d46db804b1e9a001c737803b04ba411c29c8e431bda014ca2b8e190246024c44d88f527ba0ad474b4115810a3c64421802a81a70b34015408580963d34316845108ae18cc2e780851c8617342d4879b1d2e0ff41f08ccf09c6139479488cb1b0102160258f4d0056034c794808509ca0b346c0408580d2012c7a680d31e521bdc42c88570e32021435f40d3800e39bc36a803b0056215c37484e304f615149888f4b1c3226241e0812703ae4a3c08a829f00861624868852a810b008c01582c91d8610e4211871d086a067c5218a371d9a0dac50c404b80560ffc02583131e51012e015882f1e32138c0bc828e8057001c7378ee7050e360402580d302e63ca4364802b005205e478c8e4309de013c288808527a23a5c4c793730e1a0b6437383451e8d00ae0158173000e0a1c16a402b82e621344238f2901a60a1c00382630e061e6c15d80a5208e17dc36e82d906860d141c48e4307763cec6f68f470efe00aa0b9c1730452212436c834704523d341438d811dce05cc78c80d304c63a5c1ed84e5146108a677380071cde216442b844908ae1bd438c881f081e1afc7a583c90766289a0b9cc771dce001c73782871b0200b442c84570c6620dc7a580e111ce492ca108e9704c640d2069c17301a6))) (q (ReplayFast.packedGroup 6 0xbd40888aa280bb00fc02e808e80f7001c72d8ed500ea0b4402e83b11c160ecc792862d0c6601ec0ea81e30f3620742e6407b800e396c1d894591c1501d600382d88097001c019802b00960b54316845100ea23ac76a8d6d00ea38cc0dd80071cb6112422b806b0e0613842728eef1e0e14e44198ddb07923c9475a80ff0766296203ac2631ada019c3cd82bb0b7e3c1c2728ed51e0e074c0038e5b0c5a11442e488071c163c9409386dd1e3a22d46d28043004a025c21f404b8066012c03a82b1000e396c76a8e83264a00fc70583b10e52239c476924b25b201ec0bc8f2726aa0f6c02a83af1bb63b94783407b88a2115c0bc83f480eb001c72d80331daa00ac22484571c6601d41d483c905621b5401d8e8300ae09cc473924b26aa207479340758096001c72d80331daa01d41d88e0b00f300fc08a4075809600cc1588e331daa114422b83f31d060f640db8b40809700ac019804b1dde001c72d8ed5089218b4228862508ae01d40ea81dd078e382c783868f076219e40bc8f2705623a0c1fa83db195501d60158033009618b4228930500ea1f043dc90551e3a3bbc0038e5b0c6e189402c838f07124dfc6d28529022609e203ac4510c5a23ac0158033009638cc77780071cb63b54224845108ae137478394a103c63c9c1fb83c71c160f741d88cad0aba2b0a025c0071cb63b5422484570f8a14dc790804b00f201d41e381d5056238cc74186d500761bbc548903680f3001c72d8ed50c5a114422b83b11c1607541588e33260a0fcc74183d91816085c5a540759e0e112431288550c6601d40ea8e0b2462167c2c78cbb15922e9465f822f0ea62ff49b38c7080eb06ac76a862d08a2115c719930505620fcc74183d90dde40dc5fc8ac311f208ec204404b800e396c76a84490c5a114422b883303ba52840f28f251c664c1479383f70a720ecc1ee8ddb042e2fe2019c033009601e401580751ada0b1c0258079006600ac03a8d6d0a72376c29b8f21014e3a0c0bf8eab0dde29846d24075800e396c016807b1d5612cc42087c51e0e20d44148f251e4e073c36985371e421bb406e82af1d06014403a88af115a4b1c925932905220bbc194839481bb03fc5a5407b86c2029c003806d06c20b4a025c0dd00f600cc03c802b009614dc003882910821b1c142817f045203f46d98e93021a39aa07ec53704521b1c00386e90e1226240b492c701fa391a114c78909c63c3a0b4c6c71312261c963924b24aa001c0b490cd0a7237020bfc05f087236d20b4c6370c5a189431984e30c4d046e3df8e4c81fb427c6c840dd80f60d8401980a788b6114495a80dc810b18b4228843e80f700cc015807b1082012c2718ea680f700ac01988410096139c163805a80ef14e46eb405b89c635a2025c62d08a2012a019c2290d8e00cc015808502d201e402d811b0452029c07e805107fe001c428826d00ee26244c3898f258e492c9e8817f090620a47358d3f005a09cc49d807b0732232449083e5037a210478a426d845200ac042816900f2016c08d803301fa323c1388229005602140b4807900b6046c01980fd0dd6097c963826d129d09c608d80a710aa1fec68a426d805602140b4807900b6046c114803301fa215468a86eb000e21443868987131e492c9e8817f0eaa0b7c77b8e631a7a00b4139893b0b2e11a415240fd800e21547238e7b1d1639cc12e86c9005a1e1c37384b30a6a26244c592c711aa20a449d8e9305de03f44a787231d0e1f0435688930a1a19d42b040fd8fa220d474740a7806608a408d802b00f202140b4805b000e029c7318e8b0d92014414940a7806608a408d802b000e03f4028826d014e20a473540fd84521b9c019811b02d2021401580070c6e18947238e7b1ce600b43c385351312263c96393d11276165c1778287009e38841468d9104e203f4743428d82d2371401580851ce612cc73d80330236112431280971842046456689e715b210846af9257008648c2143c0071c8e00b437387870a6a263c9e8912e84db1b9c0038051290a492c4c3896d014e20d473340a78d920a4a019c26d0452046c0158079010a05a402d80071ab635946ab8d751aa61e1c36480a71a8e001c6a986eb0a6a26249638033012e261c9258d650c5a18944148d7d27ba353c41a88411af21a3c6b480b30cf2352c520829c8067001c6a986370c4a350c0198271127635c417780fd8f8203f2136c229023600ac03c808502d2016c31b862d04da1522053c33700aa029a136c4510c5a23ac02c81db058e023c7398ea31d6e00f444a8d948453021403c8eab045201e4015811b108209b213cc51705fa2a9a136cf071dde18b4312868f0cf2073c21c8b5c823700ac03c808502363aac4208eef1e0e13ac114c2c71ad9067e26f84e71ac9046e01580850236210416382288237067c751405b82363aac751805b033f13a4146405b82363aac0038e4b0d9239cc375862d08a220d4414870d1d763afc4c48987258e492c05993dd1bf6389409381d704da016c211819f0a8e490a08dc62d0c4a215425987b9023508a61df84ed09de3baa0b4c08500f200ac0b482290f72038a114c62d08a23aac751854704f210fa0b4c08500f205a411489471d5508a60b4877d045200aa0b4c02b00f202141578eb71d561b9c751828704c60aec15a8d5b000e392c364803b1836) (q (ReplayFast.packedGroup 6 0x5e471785111ad20ac475392f31e1e14dc4e18eea806b001c72b86c929563c52001c0071cae00ec364928f258e228c066827300ba1b7478582f712ae1cbc7538eeb0f8a344a000c05b0096098c0068033000e0aec3cd86c10b4e01d472788d31be601dc72580010f121e7c7318537000900060038e4b00d6098c15d862d08a21c3c4c48987251e51944d780850002009c001802f006a354c6c6807f000a029c21f845d08a2025c04a8226814f001c19480a71b8203cc61040a78212037a03fc06b0f361c0c22d8451256a01fc9574085800e1b04264895f0dba397c4ab80050a6e14e47318dc10dce1ef203bc0071c9e1e6c2d3826305761b041588d5303a600bc03b870f131226344c7928f257a4f4426385e9138201f40268555132e370203bc0070efa038c73186e70efe09ec72f86dd1ccd01d602582630576016c0068033005601d41588077014e1df407186c10076201c04280cd11de4b1c9e88989262252ac3738d751e8633440bc8e3a810b1df436082ef010a1b743568f3f0a1a1b9c93c40858c6e189404285390a46500479687871de5029e689806b0f361c0c1c492af0c66067461040778d8200ec03b80a70f821f143dc8ed91d923b7428986e71835029e01d8d1300ef1df40718edd0dce1dfc13d8ed90dba3b7a03ac04b00b60034019802b10b221540538e9f00ea01dc069877d0f12377476e40d39d3e03f407d8edd01a626ec6cd40fb9d3e001c22d8637089218943db87ad1d923b6418f852305ee144c62a40d39dba03ec37387bf01a63b6207ec85910aa37746488edd065e1b9c4dd8dcf212a366a03bce9f08b61124228862510aa4ad4764879f05f2366c07d876d00ed03ee76e90550dce425203ac70500e9029e00687050066001c16c800d0096098c15d86c10f361c0c02d8705006600ac07d803b014e09cc963898926221c3c373810d0fe203f2086cebb1e7e1e7c29b8efa814f003402d80330096098c15d87050f361c0c015862d08a20ea405380fd8b921b7442c862d0c6620743bb85cd01fa043401f9380821b383c6fd8e170dd2034a07ec6332756308207dc62d08a21f84053c84b02f223aa02dc04b001a00cc271861b0a6e029c02d86c5000e395c78784e700761b9c6b480e105624b1c753898904521c22053c4e31d9d016e271805a80ff114422b803f01f6023a02dc4e700b6098c0038e571e221b2430d82bb0a6e00ec29c86dd1e1e375c78586e70efe1c8c053899b258e31ec03f40a79fea01fe1588ea6809700343828033000e0b5431286370056012c03f87c5071e03f400680a7021a046c319862d25760e4c3478a7b1a21046e2248625007a48c49ca410d996e0a3a07ec02b001a012c03f8085014f1f1430d407f801a1c1401988b880ef12d498b889280970034019802b0096029c03b8cb701fa207403f8e931bee1ba42a2407f80ee32dc05380fd0dd6043422b845100ee32dc40e83f5014e03f403f811b09c6335208dc3db103a385a07ec00708ae112465b83c71d9e39fc7039313076223b496c80fd07b6207478a40fd9d9e114422b817907ea1034205824d158501de05388590c5a114422b83f301fa3b3c73f8e2f07b21e5447a928f258e00ec06682ef1c7a3c2c4ab8eeb260a302c10b8076821b15146ff40fd8c5a114427188ea814f001c72386eb1c9e395c48a8e1d196e15146f9404b801a00cc003804b1c9e395c72380a700f632dc48a8e1c814f001c7278e471cae029c70e81bf07b2500a053c7051e01012e019800d0e0a3c04019800d08a218b4475861b0a6e138c228845707e6001c22483c910aa3b3c73f8e2f00ba3c3c37581b707b24c3c65787531959003602580a70596003202ececf07663c42006c04b0056029c019800d056601744188d7880bb355c0038d531ac2216442b844908a2115c3f083b3079201744128d7c80bb1fdc1ed83f514460172006c04b005620f402580a700660acc00380fd1cae13940868e67000e391c028800d1c9d03f602580a7005600cc159802d01fa043441281e5024a3c54771811b1d250496016882503ca115c22883f5000e11241e481251d9e39fc1d983db194d049609281d302d20ecc4b841e59dbe3c447478f49133e4d1ca104169900e3a3a092c02d1dbe39dc028940d115e049208dc0e111d2267a086c04b106200aa07ec04b014e00ac01986f710620acc42c8857104a1c649a992e50b4e03f42728f111e2a259c73f40a78096029c42b803310b2352402e40fd9d9e13946b040a7809600cc01580070892115c05388310791029e0158033009620f44128831014e18cc312859d021a046c0b480fd094a3b3a0b4c4a51dbd03f62c68a2901f9046e0038e4b1d4e3aec2e08ebe821b114422484b5144a03f638c834681bb21641bd40a7907a0ea4418807b007e18943198825014e07540938ad2814f18b431985cd119501ee003807b1c9e399c1da8df280f74cd41d983b71bfd0176389945a809700cc015804b00ea01ec02e8e0b000e115c22483c717163aac76a862d08a2189425a9231094a070c5d18b430406021c6d28ac5020a08bc6ed8bfb012e002c982405d80f601d400382d11cb63b5475584490c5a114425a84a500ba07540f188eb1e0e029c06e82ef05ee3c7426e811b1ddd037675584a50356001c72d83d10199029e75580071cb6116c2248da5063a) (ReplayFast.packedGroup 6 0x69c38f826304ce0a9417c80911062460c8d4808323aa094c11f83db06f6276a17cc825081e020c12989e68123000c152835308722e2c38e81a71a92098c04881d507f202144f182531465024600182a506a610e45c5871d034e1c7c6a4809111260d441d782f91456094c4f043af84c246948519135076e28b2179c9e3048e2802048c003034e06ac179809103ba21221bdc4ab13c50d4e1a9842f05390d4e00182a5068d0d46131826709323c7a1a3c34713ee27aa1a3c25113f10cbe19b832f22f10cee42982dd0ea60cea17bc82f099d0bce8d4826304c243bc8c191452156015c1ec83b1006e4c3444e91d5103e474a0d3c1a705ee27741b889ec834f279451d83731421024600182610626103c5138a37202631648a2400384ce0984001844105e610ac1e489a9034d02161a38091010a439a048c3e1012245da1a3d1a7012243b21a1c435051d0bce0018491141a000c2498a4f0006123c50f82f310a607dc001848d08f628b450b833f14690bce4e5865f00460bcc4fc823914950bce919924510ee25dc52641a7884e2e2a001c435142e12d4230846f08e612f45168b8b0e3a281c52681f510ee098c133888f110a20945258a4f1e3e195c51a83991272287c001823314190676325819c8047069c4fc8017034e0a9400e8347011e069c15286b10d7a0d0c3fa8017004605841a885f706a6210c41582f306c74c8459c81b706b7070c7b34353854a10d46d64351911e10d425e884f05960d121a3c56d27390d161a281c5039e07447b54345868a3eb40e18f6e868b07340e090ae865b0cb41a281b5038242121a2c32d1ede06b47c14343854a0cd633190c6865b07140e781b91ecd0bd60e681b521e50bce131801d0046099c0d08e1f03490a9615289ee855f193489142a5834e27e41268a3c854709341208a02853f183c3c841a793de183c15782a3034e21dc526887b149e02cc1238a06834f069c15782f513dd069e0d382a3055e10e44f7860f0d761adc8b09367145a293414f8a35143e118c200839908fa12b449f891d048e281c32692ab08f24e445239231149e1dec09a8753077216348f141e58d761ac491a84790e863c220d3c2a3055e10e44f7860f0d761ac43a281e505ee091c17a9161054a069c1308a2d142e28d423e84010732468c89a84ad1d323a74179932e854b199c43b82a485f3100451a42f786de0dd450a41e5854627bc0f28395055e4d9c17ac23b14190bc63318ffe85470abc21c89ef0c1e1ac435e888b0e3a0a8c42787f50df208ec12389fc855f28f40f2c4390c1e1ac435e888f22d60abc165884f0cc6079216fca07045e2832157c439111e183c0f882af23990aee3a88732855f005c01186490c9a058a152c6db140d0a8e30786b1002e1af4010888b0e3a1a545c5884f0ae60e3c3fa80c928d50a7e1b08375051e293214ec263002e00741308ec717150a4e44187e685231ff4138428f8e3a2e2a146c1930b490a26331856d0d190a1e3358e948007000c7664285802e00840629099019109ee22083f284f311cc933427187323be2136c08704ee0b3a114c0af015a2e4a113c9ad1559080e1018f8121e2071c841420384063db40dd90ac840706c40d78faa818f006400880c683cb431c3fa40e3910620442fb80e30a6e1a52069c49b01a5078e1b1932c833b198c2b48692821311cc32689b1021248c20c0c67102e7490c6dd86ce82d310d44ba41258b0a065c2e6411b803e006c6f7410d9b46005481d41098d3e01dc3e940eb85c202dc07593f481fb271429d80ce81f710c40f640f38cca222424983a681c719ac39540d38cce394404a9304818315b434a40b38c9a4ffa053c77505e102461ee83d92301021687683db21bd020e04e89ea80ff0224041802480a31b1c0288091138101ee36684e1141e131a03bc097053901d692184410421016e3598419073a1ad435582a28097204c33b40358e4a05ca019c4810cb644c42d9402b91161f32014c569117a07e428186630c96182c2fb860f0002311431d8e51267604bc24b8e10801b19ac19a4001805600cc0068001006a016c41986c700521a2c382800708a2215422b82d505a21f14413857711260fd428684a3009601dc03a8e4f1dbe37fc01b80b32506132a03bc705000e0b5402f945680eb001c22b84490792189431985a300f601d46f98df71c2a00ec1ed86c280eb001c0e1853d1c8e399c1ed8ca88097001c7718e6b00be515c0258e1680531c1400386370c5a114422b802902f2411c1fa86fb0a923b9416a40299066114422b83f3005201dc73b8e931cf6388427683dd1aae017c03a407788a2115c1f98029033e017c03a828901823b8a03ac00708ae11241e4862d08a24c141f9862500ea078c918807b17422fe41178ac280eb001c22b8449079218b4228930507e601d4a2b807a80eb2d045fc8235158501be0038ee31cd60ecc7a4405b806a000400687050066001c224862d08a2189421f88eb05aa016c0ee821116be01ae5e4824115e1017692b8b5115b209045da405b807a0602025c1c30a7900d60158033001a000422b879b0b7a1144381904707ee0294035904707761c1400386370c5a189442a86331d6a17dc00182d928ae023c01e92bb00dd000e1c383891125000602d804b04c60034019802b000e000472b8ecf0576000c4578989006a)))) (q (q (ReplayFast.packedGroup 6 0x3272402c493110a4f523fdc8791a591c3e442870e8e1b193430793908167436432681f910aa199498080f311124f6405985310e1a4f9c31d43eb8c9a26c49188043092e0fac04b8e50810736e492c93eb0296188405b800b0106112c09981888837123420d88b68fd320241fb43a78cde0e9a3f3c0150b0d0e9e1d3880906f11f362188c568f87223c0ce47c1911612123dfc49b25411ef605c800a8f6f1c6c97247b591064a6a3d8c88925351eb6447914c8eeb1dd413347a38e3a213a3cfc8151016099a3ccc41f13911dd62c18b1e850f06341434353892219b43ba8700831f063c3c6409b840e055c04d806506a50be692f82f88f2b135c3c6c0b9017e00923c3c09703d6327c01e802489a715f4328859f0cda15f40a381570136275c2698024813719b42be865103f2089492180750336114404d477785ba01ba346c0e90d191dd603b93048ee336e41d74765911a0e4457e4763831a17fc0a580fa8eab16140cb814522a51d263b2800c8e6f05341078e790e6d1d1624884168e6f51ac22180b916ae002c01284410c12327c1114735893603b411142a3854622fa399c893013905ce239849102e51ca644684b68e1f12dc1f6470d8d02193497781f910aa4c0429885928e1319349d34707911e1b6a37dcbc50c751bd64e285471ae51ba630182a68db3000431d46cf893e105a365c54b262d034e23c886d016e48c405e80d28d8b04fc0c446c38c9a11e4436807724611b06333864d0d251afe3058c1e8d7b182c15746bb873a10544d28d8300491ade3d489a72809169603292e4898b348c262415d80863af40ae43eb8cce169498242838e2609d491b828307d60b943f682668d631194833468d8ce2140c32983af0cf211442249305012a48c233cc1f918ea18ea24cca71093238c4599467788f2084231ac44b24d5189e44189d4890b183c242461ba6ce3082288c03d00b24d7414e8db489db13b428843b7876e1fa4139453d8dba1c9c1334003800614f20c0c003030101de001807680ff000c03f4035800600d2053c003014d034e00180d280b7000c02d4173800605ca014c0030051042600181088647000c1914095800602521f8c00307e1183600190688beb000c8a345f1800631fa1fbc00307ed173e0018c2c8b93000c48545c180062d3a2dec0030eed16b600190268b4b000c6af418980060622005c0030015168e00190788b33000c6ea459780061dc22bfc0030b5912ae001876286f3000c1bc4417800635321f7c0030e910ebe0018b2c81db000c076435380061b3a10fc003043d0d1e00187368687000c406419b8006066a16fc00325490a9600187348547000c954429d8006105a142c0032069099e00186be804b000c012405780ae504a106cadb14fa08c454941e58416083422080838c3e4c12011c839228100860d981cb21cd005e4088a70800707940418023000619d400b8021068d07960418003147901be24492468047020c525806f00460d4ca27829c802f000c03781e504ce005a0bdc64d2455000e037800306860792010c06f0041020e0418a3d086a020c51e806f000611c425e84b50922223c0bd89eb13b608cc4ec427985ba37f2133ca4b147a21fc526426388722132037c263072601ba131c26713de098c51e426784ce020c9c1806e84cf099c4f789f1050a1934037866704f22512142c26713de0a8c4f942798ae201ba133d37d00df01bc52642658c16448a131c253149501be03789ef147a094c1268a4b010627e4a2782a480df27bc13c8a4b071a0ebc35b86b104c61af41338249049e08f416f8a0713f22834239828508661d343d084ab04ca499c3fa8a2d1492206c51a8a4f0ffa01ba1d7c491047a283213cc9ef05be09e42488a0d046a08bc4fc83af140d0b7e0fd82de84f30e1c4f78279149e2224443802284f3287c35d86b70d621af442d87530ef615fc1f78a0d01ae08bc6f18279140d15fe44784b700450b7e0fc82de8acb1834891428588ee052c14293ea8a7b4a94956453585323912295c87d1619014e0298093275914a63659304821b0774086452781b61e6a292c53906b1148e2bf85c28a2f1384288c11900f913ae00a80110349132e43e8b58835f42bc0d78fac898b258c8034169891e05a20bfc4f502fd12de23787b0894b100c74d43d18c520f4221fc87913090d0e1c98342851b109414641258cda04921c1c4710705046e00a811a8827123420944278c9230e2025c8830095106622488fe881f001c7254331866e0cc2205cdbb16450f8e24183e28673120c19c430183ee0c02204c4691ce9101e3f58d9c87ef1d8c58b43e58622149a1e8c6350f690a0e36b8282879b2dd44a143c1872646621dfc42d1a6d0ece1338d6286bb124c442835c868f0d1c4f292fb14710ebea27802284cb099413388550926117a1bdc49d08bd0d4e217802286a3183434a42f988020e641dc417b82f6092411e89fc85e7195c4cc428f8f465012130c3250f860c720d3c3cf10760f1a048c82f10420f32041ca07048e27ba010c439051d00762fa8694802f000c1318017003a099c130802106a606ac21c8b8b1a921c7438f81a701060ea40488def1ebe0f340ea945707e60bcc04288250626103c8a291d3100e46fa048c26304c220c440f9183228a46a48ea83db0daa00ec8ab408380060d4c21c8b8b0e3a) (q (ReplayFast.packedGroup 6 0x25b657f896795ee130457844d38bf6134a4b1c62b0ced1d063108aa88e731d0439c82668a0b141401243cf879e208c1e3495f98b61d0a4a2c0b7128925661d785850eb9255e8f290f9037a3eda4a8c5830b99252e0038324928f1aac3fa4505a6b214124a2c0bd0335250e31180a08ee30b841c087708fbf160c3ef477188f228120c3c191030d18ae05b862a824b017c77440e7824a1dc411980e7150924ee0c892a68ee3250c073c0e7024a08f416dc24916fd049609282db0ee2039c54d82db81ce17f4092c2db1306049449d81251287039c54d412585b6260c092493b847e2b920c3c18700490b6e07382db07db17f448e42db87da0b6c938893b06ba201a49dc0e705b60fb4938823d06ba24be61a88791865249e54c823914d11dc611c8a6a87db039c3b883ed123b29ac11c8a9a87db0b6c3d0877115fe1dc456082db01ce1dc41ae92711536416491a8b0b123a0fb4266855a923b2744a038b0c87db039c1f64917830e04fc0f645fd847a093c597407f8bfa01fa3e5d35908bd1dc611e824f01ce2cbc11e923501ce309416d87a1047a039c61480e7047a2fdc07382db06ba49c42aa823d186630d421f865713a20fb64959303161d01fe012807f28b90b6e073812515ca08fc54d417384a6305a07dc5ff01f5049612980e7047a305a073c1fb0cda526c3e58479246a049424d82e124864c14073819b017a36e41058677008e189418e832508be0e145948410824b1f2c092849105b605cc43b89270ee20fb4403cb0d0ecb21e4585417382e61c3c58645df863a0c8436b8b6c82e719b491a8173143a195c48b8ac115fe2bdc2ef8765100e2c2a48bc74d14d50b6e09284910e9a1f2c12782db10ee249c3b883ed122b2dbc40bc87916d50b6e127812505b61d341ae8b6e85b7093c09282db0f951dc63b8870085b719b42489305032e1c043a687650cae034423c8b6b167e157c179875306da1cb403782db075e02f449480470649049640b812512172b9447fc25114d523a623c86510cee026c9184817824a4daa3b8c7550ee114ae2958ae4824b1f2c469880c80cb17fc4699499024a4eac0328621004a025c33b480da92e112ca4c818d01d206243629444900f10fc2a987ae8ff711e458c47cba6ce3a8449887e5031a1fec129824917822e5c32b85ff08721f2c0f78bbd011a021c2af8879087e29ec3f789d1125e2ee23fdc931031a1f942ff843903de02340438a7b0f961fbc3fd824b14e62a1c5418a7f10fa156632b85588ff72ad45738ae315ba195c43c8559887e156497b93028fdf525c225818d16ae16623e5c18d0bfe10e40f780870e3a0e3ca4c80e9031224dc29c85a30a8e1f2a3d8c253177d1dae32f855713311cfe00d801102c11cd683780ff1f8d1ac607f8fa28c5702f401244158c2215da1c5c8090b2d0a0620a8275073a205c5a48d8305020b8c0a2802485ff2c1440682ff0c56242c6338365193a0dcc1c58d2c8c570bfc1b08b0519f60dd41b48d2d193a1db43f745298e7e1dac24e871d1102288493e8809068d03b61b092448017126c170847911a60cec39a80ed001618ac921433b830604fc29442ff85fe23a43fd42ff8ff6242c633880d160a34b419d8bdd0d6233ec17f8d2f1276201c23681f512761d4c24482dd10a612443e9916101a2338c12d8399198211bca1342ff8d6233ec4858c67160a0cec5ee87fb101a0bfc3d88c9c85ff02ac48e893b289a330407987f726021d3c34f916102ce0bfc67146b186762f741238b04867734b43fd890b18ce2034582944f19820cec96a810908e634bc61586b1122e3272358c48b0cbe07dc429846905ba1d4c06b825b00de0e6443b89a119c50cee4858c67101a1feca278cc108d234b45828cfb047630ac8b08ce308fa10043868d2f10f61ac449e9367067632723fdcb051a5623fc3f7880d0ff634ac5828915127f1244490c88d28551fee6958b0511fe1fbc582880d1216319c6958d2d124234bc3fd893f1176327249fc6570abe1d4c16e89e900de1cbc06b8d19185609243de8bdc924334ac58288ff101a1fcc3f7491d81a2035c4e28c2a922f123ca13490b960a20344858917123a2f74490893b845e30aa490c4710922509a48ec80d1216480448b47078c1e1c1a48bccfb121620345828917047630aa48bc8ef048e2f7247fc24917b91fbe69588ff16090de63f783791027029c409490b9a562c144858915847a30aa485c80d160a264c69588ff84a633ea466c6af119923ee89b853b26010a9e30282a691df19344698479053a48c400c86c491d7096495c48e9a6fa2032469c4792021233e41981f0917f21dc3a9806e91731e3494348b588e610dc6f084911bea105c0a48087125207c4022883d14a104ce05b86210312002c099438b87164912457c38f1e351ef63388e790ca61a3499d87bd00e90c3621b849116b622144b783a7082e1c6475c4305860a0c3422f48ad8c3e2ada451c49110a2105a450c671113f14e49214851829202f449440c5818a4ae23b6c76d0ae200aa406cb65160a21445b2880d160a090411a8bdd021230aa3acc759133a233a44ec85725d1034e32680d2912b11e41f541a1a9260682255c7ed0fe212aa443c38d08350a26305828890a3093467d481d8a123762409c81d14e120364068d2a8aff36fc2bf480d960a093c5b24807a6ce) (ReplayFast.packedGroup 6 0x231c454833d023e01443d245b794d62cbc1178b1c89fb01a48ae40f381e62d621a5c64d28f103ce0798b692706289a079cb6116b22da41a58b6b09fa4d9c59f84fd26ce03cc52086c313b2290c513875303f619344368265017a16dc00089450c9a09945af8a6b169a21b4051847924620bfc5038e29139a273c49188c711521ea43828a4701a2139c08f4a47a746425c0b38cb700ce24cc5a2842f1719290e5208b6e8d87199c24b8e510d864c12520c9c528121b0e3618a27963a091c53543ad9106033a1a5cb6909fa2dac5b08b59166a27c45358247015e2c741a58b6f13b225c41b8d367167d0d2e32689c5156e11dc1a5429380960a4a1a5cb5906e22714a048b4526ce2d6459a84650d5a0e5459f8ead1d62402c23f82dd069601dc9bd90a9008a0eb489e49718aae25c20f1c1e3273d13f65ac8b2f047629aa0f1c4fd03c5276e33689da8a9316942a44a07969a1ff45b2497b912225ea4f6c667218d0e9624a829708460d0c1d242e7888a0b9c55c4613815e1cbc30983aa92e32664309c61311e50dc61b8837514a9256629793ba911347bc2728fba8a6714cc1ac45b78a9e155c52f4541962a2d4c09e8b4281e703cc59d897114ad03ce1b5836d14b902ce44480f30cca4c0442a81f90c9a02cc36d93d90a6216da149c883019e0a4c3268540928b25144ac93a293b32dbc493cb6b10f62d622a0c673093e21544e285410815247e4f68cf0902f19cc24f94091b7621821dbc6d3076d0f06096881684a304b41228bce825b094409683c1123e093c4cd412d825a247c51388771e7904b6503892713b2247c43b812c947f11cc79a49278782249c48f44a788de45321e0c91f10ee0f042538a0b07ce0f0251dc4c1184128460b7816d18050f0648f8a2714220f0451d4a3d82de1ff46b74a3b849e14aa51cd2891add28de2608cec923f094448f4a3586d60da4585428190aa0a02519c16f181528c63e58abe923f093c48f4a1b8e1e286a517c16f02da2a3248fcae5123e08e450d870f153528ae1238be8923f094448f8a29849e2b9248fca29123d2886248838d144128a6513876505fe093c5088a2914221ca43b282ff049e28ac2528aca945b25e491e869b15ad28a62ec86570c8228b433f9367145128b62a98b0a945325e491e8a2915810f0624883c0945727e456b4a29887e2c2a513c245144b093c5424a0d90fa34824f0c72f1a051d963b29367141a27845974a2389aa16f2506c23f13c22d643b289e102d22832510c435116d287e54e88791531285653780b115112786128823913c1284e60b887d1869278660b876502d2281a493c239125d24165f4887917c91d964f0835d0ec9146e39785530a3624149cf47658eca2d8440bc24f15ed1d9650c8a1513c21d9440b870101a22dbc0738b6b087e273c48682791669205e3b28b6f0eca285440b86570eca28540738a13143e19d45b389268ecb28543b2891f849e2c323b2c24f0eca195c12780e7044e2c2c2a989e91559146e320892b123e146a50fc55312c1286e1228a8494332cfc1278ac0942f2c4c1248a58942b27841f68491142a0f045014a1593c20fb42488245049e0f045424a1394aa08f45904a118472283e1278a9a941b08cc58e4a07847209145bf4a0594aa09245884a03963a28061248a6a93fb1cbc5f249f988e64f124fbc1df165d15362a6855515e10cfe2448853067d0f0623983c093e702bc6cf49f18e5e2cd24f7c72f17e108a61148a8701622aba4f6c87f1a3d02869ac80a0850311e414049eb83fa40e2288c51127991b160a486c4850710bc1414953a5d64ce23e5c7cb12a5279e326943c8ff711d49a8476d885a1fea291c43925290e261c4876c84f30d9c13c448790ae148a179c87905e50a462438290900b19342b2474991021d223abc46f1009016e24a805a87a318cc1e8433190a60cc2148c16f05210cbe376875686570344052832f20ca46c419580a5231527960588aa293c704e465847a78e5e1e9a287c72f0a1d278648589dd84a2094c53549db83364c120f1c46503c5276611c8c1692172d64127890a8f4f0d9c3d3495392a6322c1b98c3692a70db41b28c509287490c226894300e91fc641a843a8a1737443f8826685d7142c17547cb86ea254c1b78c3e8ef7151c00b889284ff09fc371405189ce014222cc2d105ae010404742fb801e0bec22c47258c2a1f2a283c8590a0d1bce39286f30f561dea17dc72d05f5275e13b8da093ab15f408a859f807e167a4ddc669260a065c1d748afa356138c8d6484f88be22bc30a85cc8e73215c39c84188f3f21343cf884e926b3de47db89bb23c9018e031805905ad240649a890103a6072c7b445438d56150a4e4cf9f037e3df24e1cb3724c526f60638db49377072485b49af8c822d82398d1250e6104068df8fcb020241ca4d4c5310c75269e853919f036243aa3cfc6e10f3d269626b937e933f4c5473448af8c663bb422f481d899a0002050c0250c560282171c2e310391c5e38b88ae93372b9443f8b0a932f265c43f8d08932f341443c8d028c63188431840fb831a52642e780fa932b0dd41b48ca285e7157c179498586d22e72233c467150925f621c81ec8a0b07f469d40bb8a0a02ec01249758a422bfa1bdc85505c20dea4b9c47924611b468ff91fd2176164436887d1076d25c61b483751679))) (q (ReplayFast.packedGroup 6 0x3412321c40109010dde321891904920ddc125893115c90dde48c824903ea25243a68b0526ce020c1bb8b0d158237d44868ad69293092c409491992321ec4498d367061924665eb87b10e9a24c4a25891883bf077c5d849318ba20bfa48cc7b10e9a0bfc9b38be917ca2e7c3d78a848f631ec4542490d867e36c20efcbdd0d362fa20b9cc25098230a2096c12d03be24340b98a9a921b0ea41e5414f829e02240f842f385e62a1c1258ae685e709241298bc0825b0ea409683ed26ce04b40ef8748825b0ea41e5890d2136077c61283a915361d5ca258c35186627bc1798169025924361d483cb03be0b6a1e5d36701050dde5c882491559077e0ef823f06ed077e11c823d14d61edc84d944b0d5a052c494823d042a0ea433a82271ea6396448681df1706169c2918c210ab615dc2eb920320c647c44198217079606a487f490d82d21eda47ec17701f523ce0658772919f094c57f48c993e633bc5f648a580c238e2440d3eb21363d4c72c81a883bb0774a04487d84922b5a430c86119f121e6676887d1a2921d65f4887d177d218643e8d288997132c5b742f790820bda40bcd8f102e1e0c3c49208902f48443c9920a87db020c1f647af8caa157c3d78d76901f1abc355881a8ec321d47c146bb90aa19bca3646598e3e0b621d3c3a716b11906619887f182d077e0ef8083185608f458241df8d7604b404181df102e190411e835d161608f440380e70a1a089c32c8553155a27a4586464181ce19041ae87770ec2287c43c824917011d863bb85530ec2092482c8a8912c22a72320c0e70a1a1d9432093eb101e028c1ae8c33186a2a6c4f788f2902f1434a258764901f21dc214880f125d1d865b88b8116fa12241da41df8ec2077c11e8af721361ede11e82331509077e0ef876084d30a9413441df8472077a3b0c0830f6e1d822acc92f186630d42ac8c288f6f309484d82da8eef2bd454c42db85b62a6a3b0c0830e93283c59746bb810617c61d985c1847e0f3e1298a9a801b220400643b3982e0dde11e8ae486133b4c505418b8ea61dda096c08317ee08f4560400d88621d24096800d0ec2142a096c5ff06ed020e041812d031631cc3db8c8c83172864096c18b025a2b2a115c7dd045504b609683b3031622d418443b38316020c65a430984922ea213cccc510f2331a096c18b010632d4096827905db19c423987b30d1a37e2140c491116d09e650b8245049e29d20c5c18b04f20bb4140418b84f20a04452828104f20c241ca818b12de127c3ed841686132aac13c428184f21d5c13c8673093e21540fd8931138a50246dd84771e5603a43b285c104161aec1408db907662c0c18488170be20f3c41a84ce8d77101c7a986ba8f2b0f045ac43b586ce0ed213cc2790f6e020c13c87950106204e1248ae48f2b1e543dbc491284610a43a2814f1a72021c4674795977e11dc1078cf9213633c40a58523146d15fe4bc923d0d36333213cc08304f215fc5ac857f145100d633680348aff11bc215857f163a12ac3ca8491116e11bc3388df9260a36ec07485c11252252447e88608aff12441e0857f14491e56248857e89571d941a9c65325de0d4c1084279840219c42558249048a24c45368a69092210fc92189cf01a2243413c8d9914091b3e3a98b0a895708043948930825b32e40968b44876b195c3a9872f27d10e9e43f8b6a81f71ff434d8f330bdd020e12989dd01f62b2c041879485db271424f8431074e105c2e78beb0f9a1fb440940fb84a62b2c12989dd094610c407d87952136052c9f592590c3e12ac92182ed279a0ed40f8899b072a28c4356822728ed12ae24f8b0c81f7277412984a30cea216c32b887d0d9e03ec17f879524b2187c9278a2d09560e5451888930d5a089c8e744aba4b2187c92793eb08ee083c17f8d850862232425587b70cfe174457f47b79cb210c42a58ac7279a4dec3db80a52481232648c8e1b07651e56129824b15091b3e129824b21362a121d3c49f074e1f340a786ce8e771ef465c42eda1360bb49f543b595562c3201ac3af076a50a439d8034876b194c3ca8268876342a41d883b5227a51c48e5452d8732120c464852c93e3289c4f84a3d802a00440d44a399f6207048594a2789ba138c44449f196563ee20e3c9f1038e072c0e98f74838f43040e38fc693e3478c85a81c91f6525ee4bd8f331c5125ee32d8a3c84f7110c13d45818746050c2c049458cb60a443fe816f1471243e48781cd036e3e22487cfb3036a43da46ec42511b90c0e236830288cb1c4c13341e388ca078a240c481121d0d061cc8401068123760c98da691b706346d348c78ea60dac8e8489185ca35023d2c5231a4a130468846c391ba0882079c141029e0092028cb6901e62d84028888f0c3217dc34a856d16c613045af45b786da01ba2bac75306da1ada19ec64d286d014602888911e6e2d840288891067a29ac5b18b1d0b6e02b44bd80cb0aea12dc5af815f168a154409e85711fd90cf68b3805196c20cd45b5833d0d861f4c068888f096e042417f865b14d62d8c58e8b45015a191c46b923d26ce2cfc244875300a221944f890d5140d1b0e2db8b630c9a099451d433d867a042444784b702be199c2488dbb0d3e1f4c5358b6316de2c745a2855726023bf4056813d1d8214ec7f6433d8b6e02cc5b7405186da155c46b88db120e) (q (ReplayFast.packedGroup 6 0x22142498a3f001a004c05a400d84f208ac4cb822b001a09e40c7887701061902115c4ab001a09e40c783cb1425003611e800d04f2266a006c23d001a09e4295400d847a09e400682490a5208ac10a88771712052c3e6887106fa1fa2006c249042a09e443b8b89141609fc9f5814b24b200342188e590c3e388c44081ed06fa3ad213fc30904f309e4742887704fe0d3425b892e869b3a1413f823d100d09fe3ab827984fe3a140c7887704f23004041c0cf0ef2020a13fc23d04932b2c0c7c18f04fe265c124827f031e201c1278914849309fc0c78877100e10dc1248e35047a24ba124c27f031e2414124880684ff063c742827f0a56093c265427f9d0a063c295823d14260d3413f8133826604fc36283a7003218aa099c8d3082e112c23c820b026648c213fc18f1d0a14ac11e8a13069a054443087bd04fe1c7426088790ade29121d3c671029204fc36283af1285054621c820f0c12053439b946b088207c49e6857f02a10d360c78e850a56092443a433b970a313213fca0d19e109c6a4c880d031a15520c7c18f095621541d488770cea266c33d867d04a608f412782490c820e9c21f8673099e033c24f8d7f138a1ef4138880907ae0d3448f86ad08fa278419d87cb0c1a165c38c827f087210ea19dd1b9082a46ba138c1fb08f236ec469833b0e49063e43b929b098a21dc26184cf0fee35fc339870f03f60d7442a82ff0caa144c97e818f0bb209145d88b9f0732120c0b7840304e2121c4928bd712ca15e42e14513950a091453544c59262130e26182db0fe617f2261c2db0fe62472255c3e7155617c2243d2f10bdd07f651e81fc88fb314c43f8c6c887f2efc43f8be487df05b451943ed8a82278c1e7c13702762ee21e0ca3719f10ede2608cf8876b007c21680f30ff50e960c383b086a721ec463407b8a2601ea119c233160d0d262318348865711cc2554305800e0c12181c6af074909462398352847f26bc028422b87520fb2098c131045507760d583c0831f06ac128416986520caa03dc02f00f500de01b83b6825b10dc0f7407f898a0012009c23f00261e841f74013802601fc11e8aac80ff0774009c12d047a01fc0098c28825b2bfc03fc07f060608fc09684371c021844446871b0e621b841f78473098626843c3407f87de0c0c1e7823d047e1fcc3088437161a2c2c2458169160a245c03f8af7076a11f20b4cb0b047e1fcc5868611086e004c1bc816915820ed4046852315ee07bc09f818f250d0f3e009823f07de0c0c54d87f30c7e30cc61a855f0cae0f3c5fb843f13a224ac2668ff90cfd0f3e11f816907dd01fe73c9287017201fa181c013079e08fca25830286f32a6c58688fd15ad0c0e009823f07de1fcc31f8303047a2c34585837908fb05a4560430380260fbc11f87f3184205a418142338eee08f41198a8287df004c16dc7b705b50f3e2ee8c20876310dc6d343798cae2a5c610423f847e004c1d9423f847e0de21d5c19324a10de600983ce85f30be41a4c47d19090c0e2ac8bf6858717cc92d41fd824e058a0c2c1850b0107760098bf0831740bc48183028113058c0fe942c802702249b3830d002502260098aab03160774044855b0026271407780e905be148a143c3b1234502260ee801303164d9c5188395093e19cc044814d0c8627146dd946b236a03a49e682c3106a1722044c1dd0026062c9b3839514621ab414382ff0c12032c24f8675082e0d248d591af0bae089c53d80891c110d2624f8417138a15dc29d8dc70be9062e0ee801303f619cc243849f06f2127c2a684168027077400982ff0be6063426b949901d20b7c0f580870fdd05463048348802705440ee818b28d63964107844316ae11041f78013007a146a0c5c7bd02a3062ca2581508317062c12487b083170544a258ae504961ec20a8c1dd0cea062c0a887a111260eac32186ad0c52094c681462984a6314c2af92030e5e18a2321c20f08822282314c25319e10eae0a8818b161a2c2c55681dd044e51ac051820f08c21e8432a83ab26ce37d40418a31156a190c55942f384522be20c5c7bd02a305440c58df510f9062e0a886550f62124433893671bea490c53b8bb3170e339c5ca80d106e6062a0a8d367010618a40ee860905e610dc3a28151010e07c2179c24b05e51e1e046871f14a10bce0fa82f304922b8c5518409156918a60ee86710f62124421b87451b76004c04385c88aff18a4921454d82a20b0a28dc4390b910dde231864283bb0ddc2a681dd0e1e233c67c41dda6ce020c1bb854d0f7a1f9438782ff0ba20774555857f04a6314c6788d0308d202bc28d457f84a632320eec3770a9a1f9417f85d10e1e50245ad8673093e4d9c55087bd0306271455583af14620e543568227029246e48bf91cf2152077417b882710663e848d1803112b6472a2a6d36706ee22d42bf854d04a633e22bfcaff0a9b0ddc486896126ce153417f8377293206342ff880d0aab00540a4878703c915366fa854d04a615fc2af85551a3e24fc678457f84a6174432b863f0cfe25e42bf923d09221a6c4908c830f5e339a2a6cdf512322bdc56b854d01f6059c99d80e90d8a148a48cc5d10cae18fc516867e921b2464486891912c20ddc17f85d126ce2c340418d05194a31bc6908491124211a4057851b1a6925863de83769233094c586490d8e9a) (ReplayFast.packedGroup 6 0x51ac72c81a883ef004c0f2936703ed06a65d581ed1ea606a2103c1e5053a02040f2829d0c1e07bc033806102ce083c326801305c2034c43b80f10e1a0e0416b8355114a1c1423d874f04561b2c103865b10c627344e7892311523a44673860715ad08e656b8341153508ae0f292ab0c1e2b9408b8ced0ba633e2107c80503c903c60f280f123cd081e586823b186903c62128013092a079430785a701e2053410781ed0886201483040f183ca21dc402800101e107de3868c351a0a08ec58640f18026079421281f70c1e1e4432693170cc6169c07886ad05d2081a0fbcbab13621dcc0a4813f03ed081e0f2864d00260b9c21284950c1e169c0fc8f53045607c40a482070a3a2274909422b807a14741818ade81e3198c24a864d03f211e4170829d113a117c00d82a101e2161c4d4863483ef0094221873c83cb078c45d801283c7002c00980fb161208ec83e401383c6513c0098c7303c648040f281e30e1a1934a27801303ee12143e088ef198e4e846238877198a184c39d41f783ca078ca278013180208ec65a41e583c6513c0098aca83c7078c00587d72136052c3d28d1c83c7002c0098cc282a330bc0a880fa83bb002c661415184762c22022c441156d004e009804502a24584084864d090a1c343e088ef1906323443b8ca514620dda0a8c00b194201160ee8013008a4584084864d090a183c38687c110ee22f42a581e311de1ef41b481510cb60ddc6738c4b0a1e336a0a8cd3518de33a469080af080205420f1cd051a06196c4cc81e30f7a33c20f1c9e10266314a0a8c72f03c5011600987bd0016077400981f704560da4699813318d6214c2d38d1d015e37d467284010ffa0ddc43b8439008a0e9c6cb81e502ce14b2022c00b02a2128c399871d087234cc6358df519ca214c11c93cd26f60114528423988020ea499d81670a5a372c770810701fe203c7628d5d0e6215bc01e903a8457002c0ee801303ee1ef468e8aab00162d6c67284012812059c1b4847f08c6027469888770aae12b449e894111e222a449987f714e21d3c3d3813318d507de00581f719fe34cc3d08491127e3494a158d3110ee04cc63586450f7a34720fbc00b0fe633fa0eecac10026063c32687c103ba063c326801322c212143868ad7146a21dc1bb8b0c83bb004c0c7810915c9063e0058b0880df18148e6401380264e0c0c74013801601bc009418f8026063c560823b17ed063e0098463146a063c0ee81f7047630cc43d860f06ee302c2129249053a2fc4309822a83ef004c0c781f70e1a30d2115c791184907de0ee823b00250776009818f146a2a6c585870d161a21ec1bb860f15ae1094924829d155a0c043c889ac831f002c037c43d1611004e005806f031e004c8b38ca08027004c037818f22ce002c2398b09185e035c0fb927118d622344d08ce5067e1b0a0c7c18f03ba0674037888f03bb002c0c792350026196c5848d31185e3284635809d01ae1d4c16e88770b6d063e0379201001601bc009865b1a3a2c246988c2f194202743a9836d0aae122c06b8877247e45c467288871e5d01be009865b031e48d40ee80fb0ae6314c0ce8877191a0b745728365182e035c037874f0a06198c47541dda46a0a7c0058a3118262b846448c4f002e33f406b82dd117d063e0c7800b270633fa0c7c0fb182e2b946468cf11a06035c1b6818f255651ac35683951706314c3979050831f33c467c8805146d0606208905681f7002c67f40138016004c3f992011a65020e00588e08027002c009401780160274570401399fe1c34682400d80162c340598b088017002c12988ff0016094c1258a8504561704005c00b001a0914500400d8016005c00680131326020a073cdf515ad020e10082da802f204c005c00d0106005c127800b01ce280c1518bbe81cf039c485824f13ee09fc17f849108e600343388181260a2d8c0b380fb13f22d32073c00d002649c411583b28017005c041800b177e093c501824905b5002e127800b121627dc5b58371049e27dc13f849108e60bb417f824f13ee003411f87af0302294a005c00d00264aac91a80e7143a0bfc0058309045608f40068c3317ee3fe43d7400b801a004c07382ff246a4aac50e8d030766403c00587af1919005e0c78a8515ca005c0ee827914d5077600b800d1146004a00bc017001a2a6c11c8a6b00261e84073839115fe0bfc3538378801700340058012831f020c5428ae5031e29ac0ee823905da1d220c7cb0b0cae0034009818f0f420c240738d8515ee2bfc56082ff0aa617445314083810608f4127801717d22dbc1158c34865715f42ce4309801a260c00942a3a4e2004a134c67103f6135c3298503103a141426a863b0f1a160c134427f8e9a0caa13cc2ed03b909260068993002502d6391897e81072c3400bc083002e25243d84017802e02d411589dc832f0dbc1ba8bee816b170400bc083001a092433580e7016a004c3298a0b093e50244e28dbb002e065c3c6853b26310926041866f0492127c11589c51b7603a413c82a30f2a02fc34642798106092455589c5281208ac24f866f03f221543ca8653246a140c35d868d0cf2102c2c387d9017e12644668f228493020c1d9422b801a04cc009418f801a48d400940b5801a1d9407380128107020c12784c31436020e77a80830e1e00340098a028107))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc6124281971e27f45e64251964a11fc11b831c821322140414095812a04240c7419986da0d941c240959442124404a870113760664105c03f007a24a20ccc199086a0a020ccc095021206641288701092226ec3a6800b09660e4c25586ad0a1e010c2668577022601cc10341139eae044c7de419988e61244084809d032b0e4c25d409585fe004c0ca90d70fd628840cc847305da19c42038095041506660ca82ff0026124423984eb0f6645644569304832b124481e82ff002606540cc89bf05fe004c0ca81991172002c08483f1125218ac9e6841f13f212ac356850f947207340e18f7287e31244239841f09722234443853900ee066417f8013032a22e4005810907e201b40e68f51031d0fc608482ff032a066445c83f100ee11cc29c849109721ab425584b50026002c287818f02260ebc01f8f568a1f476c7de81d1007e47c41589381104e104a265c1d1039e3ed204ac4911bf2025498244c589561ab48d7427d84fa1dd2261c08508490d1e2d18951068d127e0e5849e865f217437684c310021a9434e8f9b065d130e37689b511ca26744c6896b065d014608482928017002c02844ad80161cca04ec00b013912ae0058f2e893f002c2cd449d80164a5a24cc00b15a912560058abc8917002c61e44878016158a241c00b17c111fe0058ae088fb002c579445f8016179221fc00b0bd110f600585ea8877002c5d7442d8016335a212c00b19c910560058cf48823002c64b440b8016308a1ebc00b18110f2e0058bfe878f002c5aa43b7801633f21d9c00b19650e9e0058b68873f002c5ae4391801631721c5c00b189d0e160058c6886f3002c5dd437180162f8a1aac00b178d0d360058bca8683002c5d3433f80162a02198c00b0ac10c760058a668613002c5cd430580163222181c00b17bd0c060058d0085f3002c61842e780162bb2171cbbf015a33c2170ca9d1702091c60c42db812e3aba151c2e11e1a4992150cc17053f002c5728cff046a08bc5ac8bbf0527193492c824a84cf215c42c826684ff1c341494255910609fc24e825484ff0e2ca29427988824242119c00b1912091c5cd41e980162ebc1238cca82d3018405b80bb80162422030c471071a264c219929f21d235444c1844b089a018413a8f5f077e0f1c91b8279028249c44188e0d244202ec2a1413380163282031c00b1a6101869388983253e124c6a890e913260e3405b827f04660db40b48753026601840f480630d62414a0f4c00b016e264c4c1827f253e124c0b48d5110ee10cc1c682d71d021c14610855d0aea30ba031c4330dfa4abc03392a703d2182432e406180c24dfc704853b1f46042c80640618866018c030883d254d04ce00580b71326260c13f927104664a7c24981691aa20db443b847b08660e340468c210aba04cc850872d244e197c6174169801630c41178be2826749c405b899304660234610855d010235444c1827f06da21dc94f844d092643a4219838d08e24dfc099829f0aed04ce00588e30266412c06b8b7b18122ffc618846b02d20cc45939178853f002c1b680b70a3e0c7c16282ab053e37a4828877f0a6e414a14fc00b11c6413c8d0917d01ae2dec6048bff186211ac198427f80162fd213cd26326fe20c403140b78142004c216876d02960bfc1cf93eb11a602dc3158187010207a2129c53f0b75093e00982ff0bfe093c1258791100a2bdc578886b09822bfa127c00b1612092e00982ff0bfe06a43c882448353004c17f886b048a1934050804502e620140d48c20848b05cc07d404580260bfca4c8045292d05ce00982ff0bfe09143c8880504e221ac610823b02e50926009886b05fd091600982ff0bfe09c411fc00b087908f62838a228473002c617422b801634ca107c00b18d5078e4f884e709c2222204cc099109d028600982ff0bfe019421b891724e2214491a8d51071a24ec44780a10c5624a42668577031e078c0ea8e0883c715dc2ff874d07620b140f1811d184204440fbd01509c6405a0f1c00b184222bc2ae85511a3503ae0058ca1185e34c4699876b1a39028623c93590c560c72032c01305fe17fc469806501d61984326829d0d2206440508829253104ce8248107233903ae005806500260bfc0998811031e1ccc1c285a311a617fc07581e3105220b43e441e380260bfc0c3891703de054602f80248267004c17f806511a60286075893709ae0092032c13300260bfc03288191022128405085a31016205446984790bfe07e41fb8151204218540f181f72235078e8109309041d054621c88d300260bfc171818700ca20642ff81ed03de02040f140a180260bfc03288110142135c14e40a180161ccc0c740658016004c17f80650142269443681508143004c17f88d30bfe11e41718187291e1d0491884d70141083e9bf894b0e49081e0058d1083ef1c6441488230f9e0c1437141e580162d1a0f1c47903f2052409f80a10c6e1c92050c149027e02820cbca35158103c623182f88027004c078814d08ee49ca0a6c0f1289e078a078c01303ca50d4078814d002607dc9b3819683ef03c45654197847630020a6ccb501e30794009943503ca183c32692bf03ca479c0f2860f0f2210e40f2887701e2183c00985a7040e083c9b3814d03ee08ac11c81970476302a0cbc23b032e0dda115cced03530edc678414d829a) (q (ReplayFast.packedGroup 6 0x1c43e980d10d3e059c8b08cd50c7a118425b8361179207d49b3830d0e8a34549e38087027a12243fe865b03e204d410288d7247a241c478886506721d4c199823287c7223c10343cd8152233440d414d8afa1ffa02ec029012a3082014cced184205340778207029a128c02e864d0a1e0f34103802918410536610820709460f8c43b814d00ba2bc412680298052002a0a6c4a305fe05341f443e3840e308433383e313ce0fa65e4824715e10f8e10383cd079f067400543cd849a2bc21e4c849133e21321dfc6030b410d9e4648a1515250cb62a984e709c242ea12dc32d001501c612d807080cb513c032406786ce133403343b9846e090c5374067856a0adc0f183e900ce1c0c30d92ae86cf0fa4052843918390186030818e85bb035c11c426b85ba0d9c13543b784ea0e82128c64d175648c46da8059272505ce0318251074e063ca2580fb02e602ea1d9c729070902ae0f480ab07210946128839781f609340c7425184a208e404a81ab272e063a128c063072e3ff41284397872e09460d5821504a10e5e446806287170e5c1df874484fb142c13e83c886f312fc3f283cc86e306d47b9436b82be164c7ea434d925a44ea19fc64b0a061a8218ec24d074d02be009876305fd02ae055847d01620cfa055c0af01560d32179c2ef063a0bca12dc2ef04b62a940558bc286ab0d1c00043498dde52321a3cb0b06832b9443d8b0c86772ad41218a72864706b485b4309934e0086010907f037e428a181d0091fd606cc7fb430183d20cec0558bb685c70fb41e78ba2854b066c4ba4271998a04dc295426984d23f4c3c28fd684d31dfc3c78fd884b707a455242238336088a129cadd048629fa111cae5033f090c542419b849a09045df41898c9223420b4c36d06ea321a0abcdb514b502fe0f48fea813715442ae8d1e806b063c12d809501de00d40b4407588f23d0201ac09b04b619b40fd85030ca615ac0c48877006a18ec0ab858304e2301201ac25b0ca6140c04d80750cda18cc42b92bb017202fc0cd89eb0069055e04d87670ad6096c32985030cda07ec0ab863a8313026c134825a82af160c15286308137133412d8095031e1bd4256407581de063c0aa80750136110412d866d02ae025411281690f661a320abc4411e8a02540cd87b302d1026e26682070136063c04e825b012a1dec4d9409b82ae00fc04d81890e3a078a0c4c66d113d026e0ab8043007e096c04a818f01de17ec0c488550c4a081c25684d50136411c11141898cda490c12d8095031e03bc0c481fb04a5055e077815500ea3d144ed409b89aa14e413393190e2a002c039819f1ad901d612d866d02ae051c1d78651013601d2138c4d50549096e0c780ef272d08ce7788cc483d302b40578b90831b214c1154155831e05540778095272d0556077866d03f6063c25f8755031a05542cc83af0336490c284894308a20824967418d81de12fc4ff81898ca605a69b2800a81df10e42ff87e518c206343a6949b2932525c13881ef03da03a4077847b05be173c01f8189126e13343fb853902d21e4434a82db10ee222c41281e9161607dc560836b161a1d4c42f89d311562b5c1a48aca83ef2b6456d84c115b907a643b81e9048e146c1718ced19e2155c0fb41e9973e2efc5d88369175210042318399069224f41f18be882d3526421c818d0bfe07bc0f684cd0b9e09c429c8135292e11ec068949b0fca31843a681e906f20cfc184834106e210ec1aa8369080208cc12d82dd02d22e4212dc85308020e6423187e304b6246c49e875307720d2418187e110ee1e8a119ce991d963b1416584e91da107a62ff827129361d3411981e9093108ce2ff827118c21d34180823309290c060c78247293203a421c818d0bfe07b42e780ef05be525c23d87e50e9a0c041d98415002e214c1cc83b7068e0c8c1c5434788d607d416e80ab0fc6235c32343238bfe06344be818d0bfe1354a4c80ef292e21cc22684410cda0d1c24e81e10e2e0e3c19183f7101624da24ed499292e112c26a88db0a72127438a882d10721f7c1fb449d899a17fc0f1820688ff1a6c3a989c6802f11fc3be849d002d11fe23f877d09590e8623a83a10fda0f222afc6210e21156e3e886a88ab321ec5f4455588821da22a9cf6d09be3dc218ac31512bd153631190da8a831d04915406f8a7e002c10a8063289e1504253944d28462c2c247822f173a339c5f3806f17b618642b68177a66628ec68f406f8cbe2c2c06b821502ee1ff411088df0ada229c6108c3b00de4cca2a0c53f0016018ca278b0b047608bc5de453f846a2c2a296c8830cca3ffa295ccc502762f52294c8350b41147e23987ac8a37018c4478d028a273f1c7cb83371ec1012618880488a1f21dc89444bb911e12da259c8fb0fa504c6098863a80df1924037441f8966020a1c2c48306cb08bc11c41d9870e04cc09ec4bb083e0e141c68393070e2fdc3e18095173e0d94248869f1582325435680cb0aae1cbc80c8241167e1d3417f813d203627b464d85d30ada324a09ec68b03b218148958ff1193604f463944bb870e2b041178235173e480459f441f871a0e1c62044078ad20fc2054c6ab01510fc63259386870b0e4c1c38ca286cb2b045cf80ab18810d6e59c932106b507260e4876103a6072c7b341c99efe43cc0e49080863b08a40558bd085db) (ReplayFast.packedGroup 6 0x13602c805722721c140f180d7262215144c7909327a201647c780572272019c89a81d31382013429c903080cf01647c7805700ce44e206bc70500b2015c0f186e708d1019e0eb81cf0015016602c806701ad025e48b82fe80cf133417f405980ae048c02c9135012e433c03391210b4e035409086ef03cd048609185a701aa001406b81cb1ff613ec2a381212275072e04b90cf00b244d409185a701aa015c89c807721260b342a2913a812f035c27d913b0d8e016489a82b522421bac09185a7000a03542a3834d011a11844c3898b2496235419893c90a1a05bc00540598246169c06a8059000a035c02b9139081e392427d8547227644fc1a686c7093e1b9c145846121263fec4c5803f012e2354012812b0eba0cc4104850d1d5d048e27a80d780ae44e402f8123000a14dc89f80d70ad214e481884152276232c2d382cd057244d48908359066e0d2447c92bd0396023c0d5828d08be16342c780712282424c63c881f03aa254a0e5c057227200fc043909301b7072c00540d78246001429b805f00ae44e42078e4907c2136429c803520620e6489d843b07be036c102818f228a20c48a0858d1852035c20882b906b110ee1cc913b0246001438e857687c3015c89c86f7082a44ea1ccc057082a44e2091c057015e44e2090c34d0515040e2c6812124fe105a02bc05709e2015c3058057073213e416c810300ae13e47c7802f073244ec3638005024626244c7928f27a22bac98d843b1ff614341f081ab09d90f8602b84f91f1e0f848678077212620ec2c8914087c306d400541e78a8e44fa091c103073244ec363800500ae151c496913f0dce1182081c05709f23e3c00290310206063a02bc0570bfe015c1cc913b00523e3c0f3879b05a103963cd83f880af0e6489d805700523e3a02bc4bf226a015c15a912080af03942d3839922761bac25f9135105e20ec8a191410fa216fc02b40e584be0f8429b913f0a7240c419b805506920f8402f8db51ff614e4818809311ea23dc9df80e5042a0494a2b80271666424c44d8123219d0f861cc84c12275015e867805707c250c225fc399227612fc260c3ed000912fe25f805f1b6a3fec29c903101f2063a25fc4bf000a15a400581b70386433c65b9092897f0e641f6913a896f235421f44698a6e44fa1ccc469073227ec86784f710863e3c2078e49226a0b3c0dd879b0bf216d419f800a88d30e642fb88ca873320f48a2871d040909ae1cc846904d512760e781b91f15068659990430341046608c81071eb512660388c28892b02bc7d64489a21200a47c143518ada0d42243c7412459118e11d829e87730ce41dc8a94867308bc231420d841a091c19c447d867208ec5bb447b97722de411d8a7e88d702bc9064463848e303a230c4db0e1510fe26d8486887b136c21f443b89b61322214c4db098d105e26d843c80fb136c03e433189b60cc2014c4e70051105627180288807154401444018aba00a21fbc4e100510fb626f802887d3176c01442f389de00a2114c22905e50f9e04a8238869b45541a643b58bf21502084c3e702110d5642a8354849f128c127430d83560c321a4c05506910de63d58e5286bb006c1da428780aa0d2447b899d066e1bbc391875e84970ea41434155835a070c87840e38c9a2eac01f8980815f1374014403981c600d40c7835d06f2063c057835d049600e20a5c4e5005102be071835d0296063c1f489ff0ca603ec11d824d001602bc11c414b86ba038c0a581550071052e071835d02960fa61bc818e806342a401891b922fe4704378854487c7178401443b994fe08c456e43b3950e08c4573439f977a08bc60a4339981a08bc5db4333848e08ec5bf42ed8c061a143409126852326145de4221812a0cf428f81a28183223c2fb80c080df436417f8221052205640378753247e25ec06b8afe80df088444781ab00de035c8b38b0a85230a4411082ff111e0bb43a9916719890bb691f897b01ae0bc4564429184420bfc1cc84031dae08d48b386ce8443223c2398e8d046a088417f888f156225141788aba844307648ba407380e600a2037c2ff0442237c1478923052219349d3828f22ce0bb40378cc485db15cc29f428f8f86002a11fc2ed1865053e0a793eb029627fc199823f08520ce41cf88b703b20ca45c1828f0f721f14563428f829e052c35684ab27d60ccc11f8429073e22dc0ec83291706018c11c80d7204a416c1b0833910ee004c17f87570bfe08ac8368753093e0a3a1cfc14f047e0ce443b83330926123c1cf80eb895603aa1cfd44b047d0ce621484bd0726027211fc14f066608fc07d43338026055417f414f81760e142148491066618440a78416866702ec1d9809b805202ac06586ad095615dc04d9018865b07bc00542f385e6318a186c1f903f6096e9af83b9151e08b453c41eb838606dc84341b183e20d1400541af835e06c41ad41c9825604bc0d9c1eb04b506be0e481af036606f47b542e79392074c0dd90ea83c7078c280802885c7153c01441b1836206fc0dd8f6e846700a4972832c840f017c297818909b1081643b8082827b06ac1714071898200a2035c5b10c2e16ba02ec061041d00a6014806b00ba2f24038839f04820b9a035c071111e0f3c02e806a80e3081c89b857118421d3410383e324660bfc02e843722ca11c4307875b0c96))) (q (ReplayFast.packedGroup 6 0x58c97683a90a16113419386ad05de01ec0918065004223b496c840d082a467a032c06523410526038810f95ee0336106847c80f70a8403d819680cb453c066401380ca28c400940bb8176043c2468421096a110c2d5410f91ba0316158828c8163043c7e5403d831e0cd40588ad7007a063c4478af7031e2bfc1a88070807b0524062820102be25d40c7888f229a11c406582270d5a00f47f8414983ca02c456b40c58162031456b40b1831e223c1788aff031e223c0588151001502c60c781490fa612ec058888f15962c344a28b050bee14e434a41498292063c447815186a2259a0a4c00b045a2a6a058c3d304021d5c0588149153616240c78493260219943e9869f1b7612cc290815f007214ec35f899104650526058818f15fe27b454d40b1831e02c42968afe81631d5c249818f15ee2b2c116800b22d610dca138f9108e22c2c556818b03b1025e077800a80eb3974a2b403d95ee2a140588aac8063096c00540238816091421640218d9209ba009c021053a004c01e81491755004e050864d257e198c34886ad004203a40bd88770002004c29b80228027004c32686630d2220fc04b8150804703a4326866303f21424175863b0e32160c2324021804219343318691289e093c074886b111e0a4c0fb40218c9a07e400581e107c60fa417f89d500be51640478db500ea0104109802308920c242b892d10a5e1ab4010830327760ad40188c64861302bc20a91ac83c31934331832503c21a3a050d44f01410a7602f88cb00165164128808f1b6a0b3415c82130612110c22093b90b960fd20f0c05f03c20a746da886c83c319343318ea703f214bc02f863b0c5e07841cb864d03f203a45d592d102fe07b20f0d1bd209a32dca2c93a321d603a443581e1042e467c61483dd00e22a4c603851f05250e5e81f8baa864b46dc1f6853923550c7607d856d0ad201c46784315836e3eb2122c24501060c54449818f1bea0c5442d936502e50c560c78095090609046fa8182848b031405dc2450176063a122c18f048a0c541cb83c6862b063c122831c83cb07940c741bd8f3606f20acc595204501be19286dd06290036006818f289e002c86c8159012a11bc207833d111e4534568806f1529103e237818f289e002c0068411081e01c2208c18f012a2a4c19e888f229a01bc567440f8d7a063a17cc88505f10ff61f38235074d0d0e1a183fc809b01347cf43e1848209345db435785960ae41ab43df8802100c68f40c98cc626dc36d93bd08a203221dcc26d045e08fa0aad0f1001606d40aa8fab00f242b21d7c1b900150eae8f0814b1f610e869689044873f2a1454d823115c90e668eb814b1f550dce2209148805b00b448980e086933edc7ec8fdb1f260d2401d86988193010c2b486630a3a03242c98f4486e30ee423d436d9ec6052c836435d90ee1a2436c434da1fe06d47de416b982205ac664433986720fdc1f68fae86733eac01491d886630fdc87e4305836a444217ec87b18690bce2fc83aa852347ec1fb8fcc85170fb40148fbc85030a047e284151f990a06014814b241109b61408b910e5e2f3a10ec21d038206b47c3421d86e2422209bcbd7026e082665e81391751079e0f391f907ee3f2a0f3c0af02963f020f2c88f094d072e30f86210bee23020dec7bb02f2104a0ccd315108d03161c98798803f007c00a80c483070a3c1d3417396de0e9c44183ce8267151c0bc821c80630bf40184121977201c45db410f882a3f42076cfe1082a3f8a02ec0ed021e018c1b9805c81db03b408741198efa05ca087c0fb06ea05ca081c039095903a600982fe80af0e7c11d805681cb426c0a74067867211ea02cd4a101c90146028937d00b1014602c806706c24d9c51880ef05fe0144a04818322c225bc4e283af087209b2028d367132a0144074836d0a3503a69b380671919035e1b68c8c80f70dd4123829080a3169c9b3806714620164028836122c2183c21c807b090a09d423a83a106ba192c06b884d0e3e1c4c2ef80c7208a4abc3ed859881af39946c4407d977a0db45cb407b890a192c30786f922c2199c21c807b101e1cc438f871310361ae43a1904527464c140f7851104f101ee21c84850c96183c37c8667109a212438f87130e321fd435c8743208a4e8c98281ed01d2503c13c4067a84a01669b3807b00b20184033407b86c2491403b836901f501de9b3813280cf0794031836d06090166031819906e6122a02bc24716f9013637b804d208a052c7be82ff0b5220b47d3404d809a14e429785370296015c7d18f5d1ab635640c482b706b23e5419b813280af20e47d2858d056e3e8c7ae83591f2a0cdc64d404d829602bc7ce402380b2008c32c80591f1e015c0a59138804701647c7804d219e015c89c81bd004644ec179802f0d8e019c958843d12d24a3c214850d0872002a033c0232276015c89c80591f1e013486781bd05e6040c41191408047015c89c80591f1e052c02c8f8f009a433c02b9139037a040c011404d80ae44e402c8f8f039e015c89c80591f1e052c026913b09e600140338ffb00fa22c445988d5257a105c2c7909300ee046403d843f031e44f4286837915f501f602b913900b23e3c0a5804d227613cc28b800480cf052c28a810f00fa12dc458404d809a143402c8f8f00ae44e417980d7005e1b1c98892770851) (q (ReplayFast.packedGroup 6 0x2c2c05c8e3281572154055835481731e3c71b40a180162dbc2b9892680ef005c00088771355018e348912306b9017602e8389002d017600b886d00360a6c14b8063020602e403b881b0d72203c23c80c301f60174155891080ef005c23c864d03f22154332813106f5017600b80a10186002c14c80d3052e068c14d864d00ba20a403b40fb802e006c03180fa8173005c069801b052e028403181a3020611e404180c3001602e46f282a90556042402e40b9802e1c9c3da880f0e85018e00b801b020617dc05c806301ca042a06ec05d0015018e14d838108321ce406e8017000e1984326806305b102e600b82990ee2028405c41038206020c00b85f70cc2006c14c8297014211e4069864d0c56161472a85cc82170d2c00b4109802e03ec00d4103802e006c326801704ca1e6a07dc60b0f3503ae6d4895703a606fc7c640e5802e19340fc895881c30bfc517824d1421026e29b85248037005c04d864d262e005c2b6801a813b073c884401b8136006c04e40bd8546149204ec017070211e43269235042202740e4862b0a6e14d204ec0170c9a07e48e686630a5e0d7204dc0170036028423c864d03f202743408211246202f43018161025604a404d884307020b4c003863b0a6214ca04dc38101360b3c142831b05d1027600b83810142180c305809d0e7e02cc41e884108b102ee9d3801681671c2400b401b802e02cc30580170ee202cc05084790c9a023c918801700361dc4050860302c102e6266808e8167005c3b880a10c9a049498b40ab849a08d46018089183212945fd409d802e11e4965409b87020b5a04cd2d1212d022660b82fd186502161ef80bb15ed017602e8193023d01760e8805c810721b400b407789b20a2400b406390521a42030c265002d01760c9916e802f005c0c7403584ba1b4c2ad80e080470b9c8734017823200d41d38017013a01dc0318023096208bc81e8238804701dc011824506c9008e04180230bfe18440318017086e0174212879b0109008e0418017086e341c07283a90212027403b80230a060804031806100ba08140f781ed011a021c00080890572130a044c84b0fe21e6c2938d550e820222041c017013a01dc0318437104e07bc0f6803f0e8a0d9203bc063002e10dc0308109090602e407485ff0762245c03b8081117101de00b8483116e123c04a820501d5018e00b843700c20174072810900ee1ab42558023090602e404c8fa1041607541254023802e018425586ad00ba0634072820500c607d4100809b0156032c80581d9045625c4046822f0ea21d4c011826b072101de07283a9002e02cc2418109010601dc1b240838906005c03080fb04721d3404182fe81f708bc241408383ea03940318215010608ac204820e816711cc3d08184802f02cc00b40e581ca120c0ee80b3006a03ec0a783a681cb02cc01a809d03ea08040ee80fb074e0e14030820f08da042c05980fb006a0e9c0308df103b21d3417f820f08de0814031865b071624e2059c035013a128c449810310b605cc07482470905020e11c8245084900d6120848301ca02cc11a82410906039404a8083006a0bfc10283d705f202542ea84a518521f5c1e540e5849a005e00b8062806b00d49c440b38836028e05180b9051e08d407280a301720a3c09f90d9136e026404a80b30a3e0bfc0d181151466223c7c6411580860452059c393014602e4072813f071a0a3c17f83e9136e02cc04c8473012a21dc8a68221086a302c0b1819d207d058e5198f7f1f06062c0b18191079a3e1c3c78c328323373461a418b90560acc7c583db1ef5058e5198f84827f0cf4051411f862a3e0a089c1b71f550396051860b055e028a05cd20101470e4c03183fd0172100405140b9899a03a2051c38d07fa03943d08095031607641948393013211cc05181850d5a12ac2bb90631f7a2e0c0ea892881470ff4074838d0726028c08992871cf2257405c813f004a02041d841138d5a12ac2bb90fe81470e4c1fe80e902c602541c6818b07ce065c1b080990432064408f80a3250e109435684ab0aee044c8ed82b107b246220c8c1d90726018c10288c5247a25dc3f9822a8217221411540998132025411c810b01d208d40c1410b8132042c2ff85fb0321053e84d8061029d064603983a68217042c0c8809903960e9a085c1e102160264a258e608217026404a81e503c2017403084ab0d5a13341ef84c503b2062c08583291276418c9bf901883cb512c0f0c00b0397133403941978726107a0c8d287017211cc3d9806d0749026603690d90c9a065c14791e701d248ac3458191039612bc0eb80e90c9a48ac8f386830d1621dc86c813f289e02844db847303f21e442b28ab9000202620e5c197051e01b4074864d2456479c345887703f207bc2b2800125a1065e039939d0ada01ca0c9c1cf05e90646074841d2589062e16e81d8830b4a1c4ae87b30172049c9c08025032203a20b1c4cd004105464ca8196824733c443d8d2081af265406b8d02818b46fc0a58fa881770b8c1ef8b0a80f747f420a91f4804302ec2fc8021030a15f473886191132192426b88770a5e00049dd81ff004a0b7c2cf82c280cb015c5854021817617e4210839b05e6021c0c9879101de19a40d583d3051a206449b9375039644a406284d510de0aac15c948f076a223c42585370026) (ReplayFast.packedGroup 6 0xfec100808f0082001401394590016012436b883f10620ae43a18721270a00d48eb404983260fea001c0850a86000c09480fb108220f40058339208e07340db8f808007021435680490006078c36b882510620de43a18721036208ac12582c303c606440fb8549021208043a0815d260e002c0af802704ee270c00282b303a200d2001c11f0092053c43b8001017a037435681b1030202dc087854300d241141d088dd03fe000c03883708303150c0c340dd8092150c08f80bd10ee00040fd83a0817b07bc06e40499652150c356814f02c21cb443b8001107e078c085811f0a720124124822504b60c4418c831b06160ef400782a9017a108c0c0425b907e078c08585430a7221dc000814f023e1ab40248249044a09ac3cd825b0cee0c5c169426b8a5e047c085814f10ee000426b850512c6096e21c80d88493075c0c3c3a1061a002a024c72d036641141d081fb03fe07e400780d9030e162c024407b97321d2c39389f4806f01ec0138041007e001412491f721721f442c88036849310543684035a3ee47d48c386f1006908be0c789d48457063c0fb40978456028404b823e840f08fc231822683b3093415040d984b60362044c08910f60a7a0bbc333073d03c61238bd4810f021c19f40e581de004e0ca80b90025021e170823b045e2f02009c201018608040098087016e081c076808d0291021e0ca808d01da10e401086ad010e07e4084824f05260924157835515ee2c2c11380e50a6e14e4968884b03da1f8409a817706c201c41ae8add01e22b220bbc817082a050ea088498810f1ab40ca808d01da10e401080cb010e07fc2848773072a14dc29c84d5014a0bac9fa8e0d08a6111422d879f023e4eec425827d0fe1021e0ca808d0102021c0c3802503da050c0a440ed887200e404681e1032a0a8c135944b029e083c1c681d90556213415881030a7214dc2e586ad01da0b7c8cb9075066e487a076c0cb0d5a05dc076836704521d4c1159077042e4462115c227045e09b2076c0ed04560cdc3bf900486d7463c905833720d50b7e1dc82268457105480e4207811a02040ca81e1045615f418a887703aa0b7c00093f103fe1bfc1034013859602340ca871d041e0dac07780b90026043c0388371045620c4144436b85960ae404d820086d301549864365829e21321aecad100e2058c57b4169810a47cc68f401782d232641b4801686a30e04479434ba3b210548eb433386660a820a6c1e102990d0e2be831480f701ec1f6846a84970e641fb8494829b063c0a6420182f6080412580ef02060994266814982920dc219fc3b315390cf60388afe86130c248db401799ee01c468f40138026005a19ac3f1002d0326064801686530d7400b4327a3ce005a192c487002d0c7e1df8016803f007c00b43158bc6005a181c351002d0bf61e7801685f3225400b42f5867a005a110c221002d0306060801681c7038c00b4207840e005a176c2ed002d0bce948801682f705ec00b42f186d6005a0c4c189002d0bbe19f801684a3094400b42e9983e005a173c52d002d0b8e25d801685bb147c00b401d803a005a16cc3ad002d0b3e2af80168587153400b42af8a1e005a155d22d002d0a9e153801684ab095400b42938526005a13fc27f002d0a8e3838016853b1b6c00b429b8f6a005a14cc627002d0a5e3608016851f1ba400b402b8056005a025c04b002d06760ce8016851b1b7c00b4289884e005a142d123002d09be86c801684d7431c00b4265a26e005a130c64f002d097630e8016849f513c00b424ba456005a122c9b7002d08e689480168457186400b42199ffe005a109d391002d08468e68016841f45ac00b420d9fbe005a105cbab002d08169d480168403226400b41f7a62e005a0fad2b9002d0796401801683c3198400b41dd8d02005a0e5c5ed002d06fe3028016834b180c00b41978c02005a0cac5f9002d064e2fb80168323198c00b418f8c92005a0c6c88b002d062e3338016830b15b400b41638ad2005a0b0c883002d053e4478016828b1a5400b413f8d26005a09ec691002d04c6347801682531a2c00b411f8d12005a08cc687002d0456342801682171a0c00b41098c9a005a081c64b002d03ee307801681731e4400b40ab81563efc1f68fce815700a41fb91fe8153005c95c8407208602a426c4063802e18cc312862d08ba18dc0218062814309b412082268087005c34580d30086028407d4043802e040c05c80430c1e180c0af80d300021a2c003845b08a23cd40558573001626f413081091b0e07a41f04103802e010c30780d30d161144081810b1e6a0004055c8550155042e00b81030172010c307860302be034c34584510ae6065400580731a960426126813c8207005c34586252752005c069868b01f7114479a835481a7182c00b40c38ae2005a05cc01700861a2c22893d5002e183c305800110aa02841aa80ab83362762050c0170d1618949d44043802e1a2c2288043289e182c00080a127aa4f0400b944f0c4a48c40a285f70172182c05540b9802e18b422883eb260a36ec0d240ab800221541aa82350111028600b8855051e0282021c0170c06005c30580170c5a114431282112462010c34591e727024c1439f8f45000e216422d8457000217dc17f879b25ca13642b885690d56150c55c800b06860c7c05580a3145e)))) (q (q (ReplayFast.packedGroup 6 0x1cfc17687dd08ee4a1455c403181f6002c069803101ba01d60948363045a010c08a81dd0252034c0c981a50a5e08a4176812b0fb20662018c00d01a603ec0d2805f032201d405e8539044a00c203ac0d303260fec372805f22ba0164a50879b00ea43c41f690f480eb0a6406981a500ea024405483ed21c6445488983db10ba33840388cdc815343f48709101220a0f6c071407581a6063403a80852209024688383ed222d01d6069818d1066000c04290fd2206438488090ff0d8e1f4412f80b50bcd00ee0b9887b16d5003603a803b01920034069809101b901d61068393029e00ec064800d01f6064c0c180d3034a20ac2d292e50d4601d40598e5c80eb09bc10180750109024606490d701f6064c0c182ff07de034c0c9879b041a0e4c01d80c9001a03ec0c181a5091a0b740de83f907e6430c0af84570746080c3ec82ef010901d60fa826104b6410c1c186f280770834069814f03260694165803b29420fec42386b5128d00ee006814f0166064c17f83a90192435c06980fb070e03d400682bd01aa0e341588393021a060c0d2807501220fec01d80a90dca021436a827307de239c878910521c240ac925805526ad04360a780c9097a0ac409b40c9829e03ec0c980d30192047424884b908864184086411d966640ea064c0fb044200340a780d303260694a2180c902be0334081813f0316068c8a68471034207d2006c0fb001a034c04c40c9829e064c07d82e3094e068a006c14f097a03ec069819d001a0af41c6903f048a04ec064813508de069c225912a8193053c0d280fb01a6060c0ce800d097a0e3481f8245023a04ea006c14f01f6060c0ce84bd06c605940fc80a3001a0e340644165829e03ec0c1819d21ae057601e8235028709045bf403d807a2a1209dc14f097a034c07d838d034a01d407d90d72886060c0b186ad039e0574859413784f6453204cc04310d2026208ec209075204ec09b4107820e00a40a58f04820f35ac20a8d66819b002c04280af815e0332082c7fd19bd03fe0c08bd881c71e1419740dd81ba00a419840d1873a1e6c8308dc28143028400440cd81c63eaa057c1c1039a42b204fc1630015019e01e8a6e8013019c140809f015e00246b880991f0e3f3409481dd04b6030c29785370a7209a499d8f631a3e085c0388c270b2606fc10e800a8133045404c40af822a00240148f1d015e026603481d1045206ac04c40af805202bc07f853920e902be014830504b614e457b800b267606fc0a1409f80ce0a2c14840678dee002412d80af00ce027c6b883a1019a3e1c094883f1f8a07bc1d740cd813e019c00480af0dee35c41d08f870a723d8c12d821104724cec07d884310561e6c17f821700160fe4519409f80ce096c0c880cd013e01cc00580fb0279033603386f7015e096c0048877025220fc00083ab07420734196409f815e096c57b80710296019c37b85370a5e002406680d1020a0024057852f0a6e019c066825b15ee01c40c88211043227ec07d884310562c040c1809f121d04160048001242a0e8407d911d036a060a068c539018600241aa83a1068e48540d280fb26762b740058237185103360c8829902ca1c642d64067815e14e412d818f022a0db403380ff12d9019e0c7825b12da02bc29c811506da042412d810505763e8406380cb25ca0e340c781090336002c07780cd00e2019a057c25b03ee04240c782491f7a02bc7e280d1023a100c1ef81071f423d8c1c985a50092065400540d19f7a02bc7e289fb1f0e03447b181930b49034606882172676259c614424984b6052c1fb91f113f60d3412441f783ee09ae41e80ba84b7058c19a424b81f607bc416883f0649092607d800a845306440f5c52f030d074608a81dd112e14bc0b18187001606fc2dc41cf801606dc0e8908501a6002c0e681b71ece074484283ff00be528484681cf210614dc6da81dd0252422c1058fe7211e1cac42e84a90452364c67941cf801607440db9085039a3d9c1f681eb0326232a0e2c1c5039e09241fb91f6849301cc297824915ee3c4c78a818983120cf2124c53900e61bdc582879b208a14dc1f49193221a485c838833702da05bc4ef41c59f920fa40578fbf05fe3f2424e81e11af63f246be86f70356171429783a10652042426581c51eee0bc42158222845b113c22384b9061908ae0a78144843f0fb418442018456080410f41c7838e24d43c58900845708ac10091c084570804911878b243d087e10f92290f12473a10fc79d0f0a4722100c201043e1dfc3c991d0843f08049128783238d08063c087970f1e470a0ffc21f1515070e21184ea816302c40a58029241d061e194863b027a010e224804283032f4c3fe8bac82bb08fc116826c81c7070c7b640dd9f020fb47c240bd824a36d400a80e2813304bc020404987c22bda001c18d0005010629c92d1137d00de0348539013100d635682c50596177a007d327049a2ef2002c33b048209345cb4003800a047c08580030a861ab43968877000214e402f83fb0a5e03942828963004e05e41d081fb08aa113c00783d5058e0ac41fa40278216053c11280d8800b000c04285430092017c1fd82010016516400285cb104a20a41a59385036e43ea002c00300be150c1fd8201011e516400580850092001401b883506964e140e190b8800b0214001805f0a86) (q (ReplayFast.packedGroup 6 0x17140bc83d1109502be37b83a08157040c11c40a9942205aa052c27116d50286003822a812f3974a2c4049806221dc061808d012e012407e810e812f00f4005800715ee21dc0c8824103ca04f2046c00710ee02260c8829c806321dc0184055811a015404880070a96087a02ac08d00aa058c21c80910102001c0444055887202440408007011214dc29c80e5000e02441fd86e50f364f3c17f805d03b6026402a841523721b1c8bd91bb209a2a7c8de8817050e097c39187f90eb101568e1904f238a45f48d091c107b6097c02a8337052a23d447b899d012d02660128542812f1b34391894f0ff21d7a048c09101ca0bfa048c5a7119502268d591ad233a127c852408183aa0172037c1910431017604680070102017443b800100be0394074879b07f64b949e786b50d56064405c93a502c210e442581ed007e310c0ac806f0fea063c0f582a680df07cc01e802502820f141e180f305a20d441ca84a126b20c1c0374083807a00940bb824f035202dc1134081801a4cec0c593050882020408480b7156d020699d82db011a0174012803d031618e4982800301de0bfc0408395057a1552040c05d0006001c21c81ed031618e49828df504f202942d388cb0872001c168894d279e212a036c03d004a022202ec00701ca02349e7814501ca02049738262807b001c1328185007a083c165805c807b017401e8433279e0d9202ec05d00da06140f1406d80ba10dc1b2817903dd017602e84f304c9017637b803d208a04b201ec03d041e053c15582cb0206009406082f51aa21ab404b8008807b00f43a680ed04c900f621b819503de172c1b2402384ba002a00dc06d01860644585871900ba000ca2386ad012200f40118ae5161a020c1a982b7085e2b0400d819e8107030c0c8806d00ba000c01e8b0b0e32511c0488023068e1ab43a182e50356001c0e385390106159c3df837f01d500f6003803c804706ac00380390096033c14c82ff034628bc41683e901d6008c3c5910a8123030c036805d0d5a1c64a23800305920e041c68083800e030c5858ac101062c341a387532432074c8f5408395ca06ac00380390096033c17f81a3145e2b5c1f4840521e5017604c80c30012064404182270e321c4c13382830122030c004805d044d020e003814f007b0a7401e405d81862b941218a8500ba2b040a880828133030c00482270e321c4c133836107020e34560808301230584448853703fd020e0618af70e0a2c2c2a58b0d068e1d4c35b87a91536268c0fd923d1aee2c14297818880f7094401f8cb70b8e4cea031c44900c501d66b684151ad1019e08492ba80b7072c1174059820604f2024c1231a3d011e0cb82848087279453c40258186001c0124031800e0512012c18d0289007e00382e8803305ec074400d8172001e003884101a603ec006909d086a0bf402f8db50416088a006c0d3000e20bc00c8843015621040c980fb034a009406e801f032202ec0ce810905fe05b401880d900920bdc982849700e20032018d0d70286019a012c019000e2104069819301f60694012803100d206742178435052e002c9c082a5046500c6003819301f6070a012c007032603ec1a7401f81f6002c0818019000e210405d4019800e007c07d80d3013214e499d81630016069408a801903f225cc0418229025618ac217873e803f001c07d80d3013214e499d81630016030c0d28193003e1ab40048227046a08fa008c0c30a5e058c00a8011178a13640c386ab0d66022c17d8746803f045416383fb024a1ad400a82570b0e08a200cc15d01b10036129824101fd001e0068163001a001c41e819c800f0034069819301f60694012879b000e037400c801e800f21a444b85b905aa001c177401f81a6064c012879b001a040c0d282d505ae001c1f28031032207d4281825b003e410c0be86fa806307e40698193004a1e6c16a800701f605cc00681f504b60bbc10d803101560fe4503403183260694410811b0fb1009602f80fb01a636d400681032631003606980fb00160094018800d022a02a400c805f28ae06dc00581ad02aa0fb48584019836e0ce2006c043004a00c407d800b001a034c0c981a5008e0164186801900b5016600582ff02de05b402f8059017a14e499d8a1104862dca02dc047004a03ec03a800a808f011c41380ba808f011c135805b01a6009407d800b00620ce40dd80850225016e06981930f3600941fc8043006203ec005800d034a03841fd86b5032207ec112875d0fce171a023c18d0409010e069804300ed009606980fb0132011c03b8024808f016c06990470d56225c0d2817913f6046442387f503261e6c13a804705a9016e08c810901a603ec04c89fb032613f4823800b17321f1c050804781a6064c27e80fb013227ec08c90470d56225c0d28179108e1fd45638ee500b6034424b80f4804b034c0c881a5112e16e407d88690eba18ec284802501a603ec0c992c12075009606980fb013227ec82386ab032613f4034879b00160b5c16a8025015e02140c687c7071e01ea012c127008e0092018c0fb0016034c0c981a50062232c97280a9016602440fc8e5d06b502ce0218e2b07ee353a054c0d303264b9446580fb034a042408a8e5d0e3a0332048c031107a064409f801981a6064c9728019119620dc07d800b034a0d8c29782291cba) (ReplayFast.packedGroup 6 0x16c57f800d0006002c00480ef160a15ec10a8069007e119c2518b0b26ce01140a88ac106822c3424087530ffa0ffc01381670065016e012800d0006002c004821500d2128c585815305ce2b2c1a08b0d01de4d9c582815106ed01164e282d90a76007a01fc109016e0112004c00d0006002c0008a8504622a6a001c02500da06ac0068aff000e063c0048ad704862a1411b8a9b051a0be411380028013067c01f806d15fe01dc01283d300ea2c340fc81ab001a1f5c56584a505fe23a403284d3044e016c0044075835600e40b0827f160a068c5178074807f0644036803f15fd01b6121806d150901de11b8a9a80db04240068af700c201c2001c061000601ec004406981ce2a6a033c713005d00ae29c802a80cb072c0a64063831e08f202fc007250100ee012803a80bb10bc1db403d807a33e202cc02518d9015e00381f080a700f4678404f8faa0562026c16106f9010e0038212804f001c013404180c601da00cc03d05250006084801900c607e400092d101d100060748007004e13340004037800e2122017c007109900b6180804315ed00a601489b90a720282014c0290322001c0a7802d053a0572014c191000e053c02c402780ba07ba010c1850289005e01e802525360c9c0c28007019628c41ca80552012052c7a74011977e15645f24005802e001c000879b004e14e421c843505fe00bc0b1800b032214dc1f4801110ee0084014813d02120012014c36b0052144a010c01110ee000400b8191085e001c1fd93cf0d6a1aac422801584321fd2008c00105fe10e400b802702c6002c1f48423000e00dc09280150022134401040118872017ca2c8027024a0b1c0008191106a047c18f8010807f21dc10c402f80020bfc21c80270f36005c00381630136002c16383e9005e00de01b807300ad00be013843502c60a6c061802f031e006a017c877000e005c01380010f3610e4211809b058e041c29b852f02c6064429c802f0776126c0bc80691c22506c1af8845025e0c54800402f800e002c0d182ff07de0fa4244402b83f6010499d4027800e005c0f18001002e001c21c805f07f636d48ae82c703ea00ac17f800b0a860fa428c81688003001c0f084390002009c01782c70582017c1678db505e651640338007028a002c6da808f031a000c042815700fe2ab41208b90805f000400b800703c5009e000800705850006000802702f200844118163018610d401c82890035009e00081e1000e0a740138017000e000442284d5085e10e421a802f02c6030c01c800701620d0c00dc04900e2006a017c00702be041c0c785070b79009e00b80070002211421c81630a6e135c2178435058e0b040bf82b50136516402d80c3017a1a5c19082011462347c58580a5017d000629c84d702c610bc21c8435000e21dc41a811f0006000401f802f058e02f404592d1004d00be0178008807f001c195402f83c214bc2828163001614e426b80c3061a4b440d9933b02be258c1034023807a0094032806d010d005e21c8016803734a4693887b19f1005e41f8007002e006c01140178e321c742118435059a20fc4168007007e0bfc0c8825d0016071403983e9005e3f2c10c804900e2005c08282551a5100fe0f08435107e001c01f813d0212088a01fc83f0156002a00dc71d107e2c2c01f800704ba006c0a2403f859a20fc003802f007e0bfc1f4825d1f961e5c3c5800906f23f1a01fc83f10720a24055896c805f0b24026402180a6013c017802100ea06ac03c82c7007e06ac061853700be36d40d690c5215643247f9878902222c2a03cc1ab005e008403c803f807e049203cc07900e9013e0108075009e014c1668079836e0c8a029c02f0042017404f404f8042020401f8125005f008402e82fd004201740a28075035a06dc02782cd00be515c017404f80f242da017d0bd07da4312010c00703ce0084058402d807a060a010c07501063f2c29c9073005e00843cd92e5232a058c29b9219066e1bbc016800b00e6006a016c25f009e0c9c17f80c7203e03dc04980df00a6230c0ba8866804301d429c90731e2e0784048802d1072207c8f2921d27e2523c3a083dd004246541b483a90791008629c82b302c60404005802106b900b629c8fcb009e486c04e921d0626028c8ca82ad056645a4080802c81473f2c017853920e625541ec9151018902763fb88490872027a048cfcb00e6058c00d408380ea06e40a580830a723d9403a879b25ca3e640b185371fb21bbc17f83e90b52002c7ee8327105a207c06383491eb2298415f8fa88107058c125800a80eb0274883818500ea001c887407580ea105488b4075813a441c03a84ff000e02440414075800e0274883818500e90276003854b0289020e8878075024a00fc8478415222e0b340b180db21f101d6887814b1f19015e058811f02163f0c03a8107018600dc00185390a5e14dc08b873500123d84194877f01f207247aa8083007a0a4c06380cb00ae0c3c0778df526ce4cec5e28a5103ae14a2041c539018601041128b1b01462822020c069008100de05880030012030c29b8b0b006e3f1c3bf8fc2806f02c408f8107000200a4041800b038206d485f80370139020e29c80b1000600240c880b3044a020a059c191020e14bc1948029016607242e2806903ae14a45e240b3a3be06c40e6800b03de))) (q (ReplayFast.packedGroup 5 0x4c0008023000200bc3898719006e00e402582990ede029c2de805d004e07f402b40158002008a009c00510ee00c401787190e26099c0018037000e0974014800b028a0c3429785370532006c0c78063015e007c02781ae800721dc0188005005e0b2c018887700a2000c0038005005e0b14190825d011226f400988ca800721dc0188005006e00bc38c800704ba0264023802b007e14f41728357000611d400a400390ee001c12e82b905961c6401582e5007e00a401a89d7000600f4000812480a321dc002802f000e0974014844100a2016401a83170572000c000815a800726f416d805506b2000a02cc877000a00bc16282cb06e501461628441089a0de40b84031811a00c2019c0a91f0500c600c8179000a009e014802701b100660c28030802300a443b8007051a0064008400d801a00cc02c40258072012c0d140158322005200dc025003500d60128034808f00945944003804a035c0014045804a0212021c073000501060f48002807f0094a234011804a004201ec19104b100ce1b78002805700943a1401f832218ea00cc2470005003e0128394801b0dd4001400980520034004801f0032000c01281090206003c005401f804a000c0c7810901e233da00cc0250206347c03881850a46020402f400d800600240c781090206003400c824717d2011400f8185029100660068d05008a0a82006c00300120424006824704762dfc001800902060034126800b06ea091c07782ff0cb637d4077885b0012063c08481df17622f5c4e687fd06ee15ec4538019175100360048103001a00ac005400d80060904006402b80060a849b38009031e040c67880ef1bea00f417f865b0af600340568c8d199a35dc3fe89cb139a23644538647196a0066218802702ce16ca006c109177d00260148019054200640148009177e000c0129367005600640068061010a001402180290482002c01380ef1bea0bfc68181671a0a32346668d770ffa11fc4e688a7082a01aa015c02500060064006802900120a849b3805100fa09040054019800600940068009048e08ec126800b00320dd40288b7c8033018400680190086002401580030476091c5bf8003049a002c07782ff1bea091c5d883771752054c0388bd6805728ac001401980120034001802919e2091c5e7400983220024023801902c60a3a00cc0030032002c015807b005200cc001800b049a305a015c0090322000c00c800b0082001c014828f000a0d140a3802b03b100260068009000600640058033185202541268cf8801306440038009026100ce11a80028013000c00c80070172002c014824d0639000e0148ae5004a) (q (ReplayFast.packedGroup 3 0xa414d8017001a003c803401390ee001c12e80488017002c43b800704ba00a400c801a8017001401d8877000e00a414d800d001e008401c82ff009a001c1f4804307f63e7a002c877000e00840148877000e097400283c100a5001643b800704ba00a400982ff00160fa40218005019600b47aa8121012e3fbc09c8cf8800b002c021802905fe0fa443b8007051a001400e804b004a00ca002c00507f61bfc033401d8052006a009c877002600a467c800704ba01c40244013830a0072001c0090006004c43b806f10ee001c12e802900360b6409984ce802700640044003801221dc0038021001221dc00280310006) (ReplayFast.packedGroup 1 0x4887700de000c004887700160c0c001800910ee001c12e800b000200140228013008200340088014801b001c12e80010196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41526 : (runProg 6 (evenMask 217) (s41526,get4 s41526 0) p41526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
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
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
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
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h34 h62 h72 h80 h84 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3021 u60 60),Z6952,(R u1 Z3 1)⟩,⟨Z671,Z4142,Z7810,Z671⟩,⟨Z1414,(R (R Z5245 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2279,Z6202,Z2279,Z2279⟩⟩,⟨⟨(R u84 Z175 84),(R u124 Z3295 124),Z7177,(R u84 Z175 84)⟩,⟨Z926,(R Z4763 u72 72),Z926,Z926⟩,⟨(R u29 Z1557 29),Z5528,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2466,Z6426,Z2466,Z2466⟩⟩,⟨⟨Z359,Z3528,Z7373,Z359⟩,⟨Z1117,(R Z4888 u72 72),Z1117,Z1117⟩,⟨(R Z1870 u98 98),Z5746,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2616 113),Z6626,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z537,Z3767,Z7576,Z537⟩,⟨(R u84 Z1228 84),Z5072,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2116 109),Z6028,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2842,Z6771,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3081 124),Z7029,(R u65 Z29 65)⟩,⟨Z750,Z4418,Z7835,Z750⟩,⟨(R u84 Z1447 84),(R (R Z5275 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2314 109),Z6244,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3325,Z7214,Z244⟩,⟨Z979,(R Z4800 u72 72),Z979,Z979⟩,⟨Z1604,(R (R Z5579 u62 62) u126 126),Z1604,Z1604⟩,⟨(R u49 Z2495 49),Z6462,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z406,Z3574,Z7489,Z406⟩,⟨Z1144,Z4922,Z1144,Z1144⟩,⟨Z1970,(R (R Z5816 u62 62) u126 126),Z1970,Z1970⟩,⟨Z2681,Z6660,Z2681,Z2681⟩⟩,⟨⟨Z560,Z3825,Z7637,Z560⟩,⟨(R u93 Z1287 93),Z5115,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u98 98),Z6076,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2860,Z6824,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3097 124),Z7094,(R u65 Z64 65)⟩,⟨(R u16 Z788 16),Z4570,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1484 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6288,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z292,Z3386,Z7274,Z292⟩,⟨(R u84 Z1029 84),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 Z1723 34),(R (R Z5641 u62 62) u126 126),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2522,Z6490,Z2522,Z2522⟩⟩,⟨⟨Z488,Z3617,Z7509,Z488⟩,⟨Z1173,Z4979,Z1173,Z1173⟩,⟨(R u103 Z2019 103),Z5954,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2779,Z6694,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z576 16),Z3866,Z7673,(R u16 Z576 16)⟩,⟨Z1349,Z5147,Z1349,Z1349⟩,⟨Z2225,Z6116,Z2225,Z2225⟩,⟨Z2881,Z6862,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3234,Z7146,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4742 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1500,(R (R Z5479 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6386,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z324 u39 39),Z3464,Z7324,(R Z324 u39 39)⟩,⟨(R u93 Z1070 93),(R Z4854 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u34 Z1831 34),Z5692,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2557 113),Z6525,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z509,Z3696,Z7546,Z509⟩,⟨Z1201,(R (R Z5027 u62 62) u126 126),Z1201,Z1201⟩,⟨(R Z2051 u39 39),Z5988,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2815,Z6741,Z2815,Z2815⟩⟩,⟨⟨Z605,(R Z3998 u72 72),Z7713,Z605⟩,⟨Z1380,(R (R Z5185 u62 62) u126 126),Z1380,Z1380⟩,⟨Z2257,Z6154,Z2257,Z2257⟩,⟨Z2946,Z6894,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3026 124),Z6975,(R u1 Z8 1)⟩,⟨Z715,Z4210,Z7818,Z715⟩,⟨(R Z1434 u20 20),Z5253,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u124 Z2284 124),Z6210,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z182,Z3300,Z7183,Z182⟩,⟨Z953,(R Z4769 u72 72),Z953,Z953⟩,⟨(R u29 Z1568 29),Z5537,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2475,Z6434,Z2475,Z2475⟩⟩,⟨⟨Z363,Z3538,Z7377,Z363⟩,⟨Z1127,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5757,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6634,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z543,Z3794,Z7607,Z543⟩,⟨(R u84 Z1234 84),Z5091,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨Z2847,Z6775,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3085 124),Z7056,(R u1 Z36 1)⟩,⟨(R Z774 u80 80),Z4442,Z7845,(R Z774 u80 80)⟩,⟨Z1451,(R (R Z5296 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z6262,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z257,Z3335,Z7233,Z257⟩,⟨(R u84 Z1017 84),(R Z4806 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u16 Z1625 16),Z5591,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6470,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3582,Z7495,(R u65 Z440 65)⟩,⟨Z1148,Z4930,Z1148,Z1148⟩,⟨Z1974,(R (R Z5852 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z6672,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z564,Z3830,Z7642,Z564⟩,⟨Z1307,(R (R Z5125 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2199,Z6086,Z2199,Z2199⟩,⟨Z2865,Z6828,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u124 Z3101 124),Z7107,(R Z87 u98 98)⟩,⟨(R u16 Z792 16),(R (R Z4686 u62 62) u126 126),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z6354,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3405,Z7289,(R Z296 u72 72)⟩,⟨(R u84 Z1033 84),(R Z4831 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5657,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z496,Z3633,Z7515,Z496⟩,⟨Z1184,Z4997,Z1184,Z1184⟩,⟨(R u103 Z2027 103),Z5962,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2784 u126 126),Z6704,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z580,Z3881,Z7678,Z580⟩,⟨Z1355,(R (R Z5155 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u99 Z2233 99),Z6124,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2888,Z6867,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3246,Z7151,(R u99 (R u65 Z129 65) 99)⟩,⟨Z883,(R Z4747 u72 72),Z883,Z883⟩,⟨(R u29 Z1505 29),Z5499,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6394,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3489,Z7335,(R u103 Z341 103)⟩,⟨(R u93 Z1083 93),(R Z4859 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z5707 u62 62) u126 126),Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z6602,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z513,Z3726,Z7551,Z513⟩,⟨Z1209,(R (R Z5049 u62 62) u126 126),Z1209,Z1209⟩,⟨(R u103 Z2058 103),Z6004,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2821 103),Z6752,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4013 u72 72),Z7726,(R Z612 u80 80)⟩,⟨Z1394,(R (R Z5192 u62 62) u126 126),Z1394,Z1394⟩,⟨(R Z2267 u60 60),Z6162,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z2971 u62 62),Z6903,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3031 124),Z6984,(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4326,Z7823,(R Z721 u80 80)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5262,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u124 Z2288 124),Z6218,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z194,Z3310,Z7202,Z194⟩,⟨(R Z959 u20 20),(R Z4774 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),Z5547,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2484 u80 80),Z6442,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u16 Z367 16),Z3545,Z7383,(R u16 Z367 16)⟩,⟨Z1134,Z4906,Z1134,Z1134⟩,⟨(R u34 Z1931 34),(R (R Z5781 u62 62) u126 126),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6644,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z547,Z3800,Z7614,Z547⟩,⟨Z1242,(R (R Z5100 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u34 Z2156 34),Z6052,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2852,Z6798,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3089 124),Z7083,(R u1 Z40 1)⟩,⟨(R u16 Z780 16),Z4474,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u124 Z1455 124),Z5306,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2322 109),Z6270,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z267,Z3353,Z7242,Z267⟩,⟨(R u84 Z1021 84),(R Z4813 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1641,Z5601,Z1641,Z1641⟩,⟨(R u113 Z2510 113),Z6475,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3591,Z7499,(R u65 Z452 65)⟩,⟨Z1160,Z4954,Z1160,Z1160⟩,⟨(R u103 Z2006 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2755 u62 62),Z6680,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z568,Z3850,Z7663,Z568⟩,⟨Z1321,(R (R Z5136 u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2214 u35 35),Z6094,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2870,Z6834,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3105,Z7113,(R u1 Z91 1)⟩,⟨(R u16 Z796 16),(R Z4733 u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1492 93),Z5460,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z6370,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z300,Z3427,Z7309,Z300⟩,⟨(R u84 Z1037 84),(R Z4842 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u99 Z1799 99),Z5667,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6509,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z500,Z3641,Z7521,Z500⟩,⟨Z1192,Z5002,Z1192,Z1192⟩,⟨Z2043,Z5974,Z2043,Z2043⟩,⟨Z2792,Z6720,Z2792,Z2792⟩⟩,⟨⟨(R u16 Z584 16),Z3885,Z7684,(R u16 Z584 16)⟩,⟨Z1359,Z5164,Z1359,Z1359⟩,⟨Z2243,Z6138,Z2243,Z2243⟩,⟨(R u49 Z2895 49),Z6873,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨Z150,Z3260,Z7156,Z150⟩,⟨(R Z906 u20 20),(R Z4753 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),Z5514,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6402,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3496,Z7345,(R u103 Z345 103)⟩,⟨Z1101,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1101,Z1101⟩,⟨(R u99 Z1849 99),(R (R Z5723 u62 62) u126 126),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2590 49),Z6610,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z524,Z3737,Z7555,Z524⟩,⟨Z1216,Z5058,Z1216,Z1216⟩,⟨(R u103 Z2064 103),Z6012,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2828,Z6758,Z2828,Z2828⟩⟩,⟨⟨(R Z617 u80 80),Z4054,Z7798,(R Z617 u80 80)⟩,⟨Z1406,(R (R Z5220 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u124 Z2271 124),Z6178,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2987 124),Z6912,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3035 124),Z7011,(R u65 Z24 65)⟩,⟨(R u16 Z731 16),Z4382,Z7829,(R u16 Z731 16)⟩,⟨(R u124 Z1443 124),Z5267,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),Z6232,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3319,Z7208,(R u65 Z226 65)⟩,⟨(R u84 Z968 84),(R Z4780 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1592 93),Z5568,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z6449,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3550,Z7388,(R u16 Z371 16)⟩,⟨Z1139,Z4916,Z1139,Z1139⟩,⟨(R u34 Z1943 34),(R (R Z5805 u62 62) u126 126),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6652,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z555,Z3818,Z7625,Z555⟩,⟨(R u29 Z1255 29),Z5108,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨Z2856,Z6817,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u124 Z3093 124),Z7089,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u16 Z784 16),Z4534,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5422,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2326 109),Z6278,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z282,Z3373,Z7265,Z282⟩,⟨(R u84 Z1025 84),(R Z4817 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1655 u80 80),(R (R Z5623 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),Z6482,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3596,Z7505,Z472⟩,⟨Z1169,Z4967,Z1169,Z1169⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5907,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2770,Z6684,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z572 16),Z3855,Z7668,(R u16 Z572 16)⟩,⟨Z1330,Z5141,Z1330,Z1330⟩,⟨Z2219,Z6102,Z2219,Z2219⟩,⟨Z2875,Z6856,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u109 (R u93 Z3151 93) 109),Z7120,(R u65 Z115 65)⟩,⟨(R u16 Z802 16),(R Z4738 u72 72),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R u93 Z1496 93),Z5469,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z314,Z3452,Z7316,Z314⟩,⟨(R u84 Z1041 84),(R Z4849 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5676,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2550 113),Z6516,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z504,Z3690,Z7542,Z504⟩,⟨Z1197,(R (R Z5010 u62 62) u126 126),Z1197,Z1197⟩,⟨Z2047,Z5982,Z2047,Z2047⟩,⟨(R Z2810 u39 39),Z6730,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z595,(R Z3978 u72 72),Z7706,Z595⟩,⟨Z1368,Z5177,Z1368,Z1368⟩,⟨Z2249,Z6146,Z2249,Z2249⟩,⟨(R u113 Z2933 113),Z6880,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3272,Z7165,(R Z164 u20 20)⟩,⟨(R u84 Z922 84),(R Z4757 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1534 93),Z5523,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u16 Z2453 16),Z6418,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u16 Z355 16),Z3503,Z7352,(R u16 Z355 16)⟩,⟨Z1111,(R Z4875 u72 72),Z1111,Z1111⟩,⟨(R u99 Z1853 99),(R (R Z5736 u62 62) u126 126),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2605 113),Z6618,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z532,Z3758,Z7570,Z532⟩,⟨(R Z1223 u20 20),Z5066,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u103 Z2833 103),Z6763,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4114 u62 62) u126 126),Z7802,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1410,Z5235,Z1410,Z1410⟩,⟨Z2275,Z6186,Z2275,Z2275⟩,⟨Z3011,Z6946,Z3011,Z3011⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3022 u60 60),Z6953,(R u1 Z4 1)⟩,⟨(R u16 Z682 16),Z4146,Z7811,(R u16 Z682 16)⟩,⟨Z1416,Z5247,Z1416,Z1416⟩,⟨(R u124 Z2280 124),Z6204,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z176,(R u124 Z3296 124),Z7180,Z176⟩,⟨Z927,(R Z4764 u72 72),Z927,Z927⟩,⟨(R u29 Z1564 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,Z6428,Z2469,Z2469⟩⟩,⟨⟨Z360,Z3531,Z7374,Z360⟩,⟨Z1119,(R Z4890 u72 72),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5748 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6628,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z539,Z3769,Z7577,Z539⟩,⟨Z1229,Z5088,Z1229,Z1229⟩,⟨(R u109 Z2121 109),Z6030,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2844,Z6772,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3082 124),Z7039,(R u65 Z31 65)⟩,⟨(R Z771 u80 80),Z4422,Z7836,(R Z771 u80 80)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5280,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2315 109),Z6246,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3326,Z7227,Z247⟩,⟨Z980,(R Z4802 u72 72),Z980,Z980⟩,⟨Z1606,(R (R Z5582 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z6464,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7490,(R u1 Z408 1)⟩,⟨Z1145,Z4925,Z1145,Z1145⟩,⟨(R Z1971 u98 98),(R (R Z5841 u62 62) u126 126),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u49 Z2682 49),Z6662,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z561,Z3826,Z7638,Z561⟩,⟨(R u93 Z1292 93),Z5116,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u98 98),Z6078,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2862,Z6825,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3098 124),Z7095,(R u65 Z66 65)⟩,⟨(R u16 Z789 16),Z4574,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),Z6292,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z293,Z3388,Z7277,Z293⟩,⟨(R u84 Z1030 84),(R Z4826 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5645 u62 62) u126 126),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2523 49),Z6492,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z489,Z3619,Z7510,Z489⟩,⟨Z1180,Z4980,Z1180,Z1180⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5956,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2781 u126 126),Z6696,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u16 Z577 16),Z3868,Z7674,(R u16 Z577 16)⟩,⟨Z1352,Z5148,Z1352,Z1352⟩,⟨(R u99 Z2229 99),Z6118,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2882,Z6863,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3235,Z7147,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4744 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),Z5480,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6388,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3465,Z7326,(R Z325 u39 39)⟩,⟨(R u93 Z1076 93),(R Z4855 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u34 Z1832 34),(R (R Z5696 u62 62) u126 126),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2574 u98 98),Z6528,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z510,Z3719,Z7547,Z510⟩,⟨Z1203,(R (R Z5040 u62 62) u126 126),Z1203,Z1203⟩,⟨(R Z2052 u39 39),Z5998,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2816 103),Z6743,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z606,(R Z4002 u72 72),Z7714,Z606⟩,⟨Z1382,Z5186,Z1382,Z1382⟩,⟨(R Z2263 u60 60),Z6156,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6895,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3028 124),Z6977,(R u1 Z12 1)⟩,⟨(R Z718 u80 80),Z4234,Z7819,(R Z718 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5256 u62 62) u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2285 124),Z6212,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u84 Z183 84),(R u124 Z3307 124),Z7184,(R u84 Z183 84)⟩,⟨Z954,(R Z4770 u72 72),Z954,Z954⟩,⟨(R u29 Z1569 29),Z5538,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2478,Z6436,Z2478,Z2478⟩⟩,⟨⟨(R u16 Z364 16),Z3539,Z7379,(R u16 Z364 16)⟩,⟨Z1128,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1917 109),(R (R Z5759 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2651 u20 20),Z6636,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z544,Z3795,Z7608,Z544⟩,⟨Z1236,Z5092,Z1236,Z1236⟩,⟨(R u34 Z2138 34),Z6046,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2849,Z6777,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3086 124),Z7060,(R u1 Z37 1)⟩,⟨Z776,Z4450,Z7846,Z776⟩,⟨(R u124 Z1452 124),(R (R Z5301 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2319 109),Z6264,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z261,Z3339,Z7237,Z261⟩,⟨(R u84 Z1018 84),(R Z4809 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u16 Z1626 16),Z5593,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2506 113),Z6472,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3585,Z7496,(R u65 Z441 65)⟩,⟨Z1154,Z4932,Z1154,Z1154⟩,⟨(R Z1975 u98 98),(R (R Z5855 u62 62) u126 126),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2731,Z6674,Z2731,Z2731⟩⟩,⟨⟨Z565,Z3843,Z7660,Z565⟩,⟨Z1309,Z5128,Z1309,Z1309⟩,⟨(R Z2210 u35 35),Z6088,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2867,Z6831,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3102 124),Z7110,Z88⟩,⟨(R u16 Z793 16),(R (R Z4702 u62 62) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2357 109),Z6356,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3410,Z7291,(R Z297 u72 72)⟩,⟨(R u84 Z1034 84),(R (R (R Z4836 u62 62) u72 72) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5658,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2527 49),Z6505,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z497,Z3635,Z7516,Z497⟩,⟨Z1187,Z4998,Z1187,Z1187⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨(R Z2785 u126 126),Z6708,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z581,Z3882,Z7679,Z581⟩,⟨Z1356,Z5160,Z1356,Z1356⟩,⟨(R u99 Z2235 99),Z6125,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2889,Z6868,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3255,Z7152,(R u99 (R u65 Z130 65) 99)⟩,⟨Z901,(R (R (R Z4749 u62 62) u72 72) u126 126),Z901,Z901⟩,⟨(R u29 Z1506 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z6396,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3491,Z7336,(R u103 Z342 103)⟩,⟨(R u93 Z1088 93),(R Z4862 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z5710,Z1836,Z1836⟩,⟨(R u49 Z2579 49),Z6604,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z518,Z3729,Z7552,Z518⟩,⟨Z1210,(R (R Z5052 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u103 Z2059 103),Z6006,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2822,Z6753,Z2822,Z2822⟩⟩,⟨⟨(R Z613 u80 80),(R Z4030 u72 72),Z7729,(R Z613 u80 80)⟩,⟨Z1395,Z5208,Z1395,Z1395⟩,⟨(R Z2268 u60 60),Z6164,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2975 124),Z6905,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3032 124),Z6991,(R u65 Z20 65)⟩,⟨Z722,Z4334,Z7825,Z722⟩,⟨Z1440,Z5263,Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6220,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3314 u126 126),Z7203,(R u1 Z195 1)⟩,⟨(R Z960 u20 20),(R Z4775 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5549 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2485 u80 80),Z6444,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 Z368 16),Z3546,Z7384,(R u16 Z368 16)⟩,⟨Z1135,Z4908,Z1135,Z1135⟩,⟨(R u34 Z1936 34),(R (R Z5784 u62 62) u126 126),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6646,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z548,Z3811,Z7616,Z548⟩,⟨(R u84 Z1245 84),Z5101,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2166,Z6054,Z2166,Z2166⟩,⟨Z2853,Z6805,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3090 124),Z7084,(R u1 Z41 1)⟩,⟨(R u16 Z781 16),Z4494,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u84 Z1456 84),(R (R Z5308 u62 62) u126 126),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2323 109),Z6272,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z268,Z3355,Z7243,Z268⟩,⟨(R u84 Z1022 84),(R Z4814 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1650,Z5603,Z1650,Z1650⟩,⟨(R u113 Z2511 113),Z6476,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3593,Z7500,Z455⟩,⟨Z1161,Z4957,Z1161,Z1161⟩,⟨(R u103 Z2007 103),(R (R Z5868 u62 62) u126 126),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2757,Z6681,Z2757,Z2757⟩⟩,⟨⟨Z569,Z3852,Z7665,Z569⟩,⟨Z1322,Z5137,Z1322,Z1322⟩,⟨(R Z2215 u35 35),Z6096,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2871,Z6835,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u45 (R u29 Z3121 29) 45),Z7114,(R u1 Z99 1)⟩,⟨(R u16 Z797 16),(R Z4734 u72 72),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1493 93),(R (R Z5462 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2364 109),Z6372,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z302,Z3428,Z7312,Z302⟩,⟨(R u84 Z1038 84),(R Z4843 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u99 Z1800 99),Z5668,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2531 49),Z6510,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z501,Z3672,Z7539,Z501⟩,⟨Z1193,Z5005,Z1193,Z1193⟩,⟨Z2044,Z5976,Z2044,Z2044⟩,⟨Z2796,Z6723,Z2796,Z2796⟩⟩,⟨⟨Z585,Z3886,Z7686,Z585⟩,⟨Z1360,Z5172,Z1360,Z1360⟩,⟨Z2244,Z6140,Z2244,Z2244⟩,⟨(R u113 Z2921 113),Z6874,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z159,Z3261,Z7157,Z159⟩,⟨(R Z907 u20 20),(R Z4754 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2424 109),Z6404,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3498,Z7346,(R u103 Z346 103)⟩,⟨Z1102,(R Z4871 u72 72),Z1102,Z1102⟩,⟨(R u99 Z1850 99),Z5724,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z525,Z3739,Z7556,Z525⟩,⟨Z1217,Z5061,Z1217,Z1217⟩,⟨Z2070,Z6014,Z2070,Z2070⟩,⟨(R u103 Z2829 103),Z6759,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z618,Z4078,Z7799,Z618⟩,⟨Z1407,Z5223,Z1407,Z1407⟩,⟨Z2272,Z6180,Z2272,Z2272⟩,⟨(R u124 Z2988 124),Z6916,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3051,Z7017,(R u65 Z25 65)⟩,⟨(R u16 Z733 16),Z4386,Z7831,(R u16 Z733 16)⟩,⟨(R u84 Z1444 84),Z5271,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2305 45),Z6238,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3320,Z7209,(R u65 Z227 65)⟩,⟨(R u84 Z969 84),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1593 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6450,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z372,Z3563,Z7390,Z372⟩,⟨Z1140,Z4917,Z1140,Z1140⟩,⟨Z1948,Z5807,Z1948,Z1948⟩,⟨(R u124 Z2671 124),Z6654,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z556,Z3820,Z7631,Z556⟩,⟨(R u29 Z1260 29),Z5110,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2181,Z6060,Z2181,Z2181⟩,⟨Z2857,Z6818,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u124 Z3094 124),Z7091,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u16 Z785 16),Z4538,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u29 Z1474 29),Z5424,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z6280,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z283,Z3375,Z7266,Z283⟩,⟨(R u84 Z1026 84),(R Z4819 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1656 u80 80),Z5634,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2517 113),Z6484,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z475,Z3613,Z7506,Z475⟩,⟨Z1170,Z4968,Z1170,Z1170⟩,⟨(R u103 Z2013 103),Z5935,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2772,Z6688,Z2772,Z2772⟩⟩,⟨⟨Z573,Z3856,Z7669,Z573⟩,⟨Z1343,Z5143,Z1343,Z1343⟩,⟨(R u99 Z2220 99),Z6106,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2876,Z6857,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3211,Z7123,(R u65 Z116 65)⟩,⟨(R u16 Z803 16),(R Z4739 u72 72),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1497 93),Z5474,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6380,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z321,Z3455,Z7318,Z321⟩,⟨Z1042,(R Z4850 u72 72),Z1042,Z1042⟩,⟨Z1818,(R (R Z5678 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6518,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z506,Z3691,Z7543,Z506⟩,⟨Z1198,Z5012,Z1198,Z1198⟩,⟨Z2048,Z5984,Z2048,Z2048⟩,⟨(R Z2811 u39 39),Z6734,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z599,(R Z3982 u72 72),Z7707,Z599⟩,⟨Z1369,Z5179,Z1369,Z1369⟩,⟨Z2251,Z6148,Z2251,Z2251⟩,⟨(R u113 Z2934 113),Z6882,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3273,Z7171,(R Z165 u20 20)⟩,⟨(R u84 Z923 84),(R Z4758 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨(R u16 Z2454 16),Z6420,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z356,Z3505,Z7370,Z356⟩,⟨Z1112,(R Z4884 u72 72),Z1112,Z1112⟩,⟨(R u99 Z1854 99),(R (R Z5741 u62 62) u126 126),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6620,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z533,Z3762,Z7571,Z533⟩,⟨(R Z1224 u20 20),Z5068,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2084 45),Z6022,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2835,Z6766,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4117,Z7803,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨(R u124 Z2276 124),Z6188,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3012,Z6947,Z3012,Z3012⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3023 u60 60),Z6966,(R u1 Z5 1)⟩,⟨Z696,Z4170,Z7816,Z696⟩,⟨Z1419,Z5248,Z1419,Z1419⟩,⟨Z2281,Z6206,Z2281,Z2281⟩⟩,⟨⟨(R u84 Z177 84),(R u124 Z3297 124),Z7181,(R u84 Z177 84)⟩,⟨Z934,(R (R (R Z4766 u62 62) u72 72) u126 126),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5531,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2472,Z6430,Z2472,Z2472⟩⟩,⟨⟨(R u16 Z361 16),Z3533,Z7375,(R u16 Z361 16)⟩,⟨Z1122,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1122,Z1122⟩,⟨(R u109 Z1906 109),(R (R Z5752 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6630,Z2628,Z2628⟩⟩,⟨⟨Z541,Z3774,Z7587,Z541⟩,⟨Z1231,Z5089,Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z6034,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2845,Z6773,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u124 Z3083 124),Z7048,(R (R u65 Z34 65) u97 97)⟩,⟨(R Z772 u80 80),Z4426,Z7839,(R Z772 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5283 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2316 109),Z6248,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z250,Z3328,Z7230,Z250⟩,⟨Z988,(R Z4803 u72 72),Z988,Z988⟩,⟨(R u16 Z1623 16),(R (R Z5586 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2499 49),Z6466,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z429,Z3578,Z7493,Z429⟩,⟨Z1146,Z4926,Z1146,Z1146⟩,⟨(R Z1972 u98 98),(R (R Z5845 u62 62) u126 126),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z562,Z3827,Z7640,Z562⟩,⟨(R u93 Z1293 93),Z5120,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u98 98),Z6080,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2863,Z6826,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3099 124),Z7099,(R u65 Z67 65)⟩,⟨(R u16 Z790 16),Z4654,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3392,Z7282,(R Z294 u72 72)⟩,⟨(R u84 Z1031 84),(R Z4827 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),(R (R Z5648 u62 62) u126 126),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2524 49),Z6501,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z491,Z3620,Z7511,Z491⟩,⟨Z1181,(R (R Z4989 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5958,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2782 u126 126),Z6698,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z578 16),Z3875,Z7676,(R u16 Z578 16)⟩,⟨Z1353,Z5150,Z1353,Z1353⟩,⟨(R u99 Z2230 99),Z6120,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2886,Z6864,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3237,Z7148,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4745 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6390,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3471,Z7331,(R Z326 u39 39)⟩,⟨(R u93 Z1077 93),(R (R (R Z4857 u62 62) u72 72) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u34 Z1833 34),(R (R Z5700 u62 62) u126 126),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2575,Z6530,Z2575,Z2575⟩⟩,⟨⟨Z511,Z3722,Z7548,Z511⟩,⟨Z1204,(R (R Z5045 u62 62) u126 126),Z1204,Z1204⟩,⟨(R Z2053 u39 39),Z6000,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2818,Z6747,Z2818,Z2818⟩⟩,⟨⟨Z607,(R Z4006 u72 72),Z7717,Z607⟩,⟨Z1383,(R (R Z5188 u62 62) u126 126),Z1383,Z1383⟩,⟨(R Z2265 u60 60),Z6158,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6896,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3029 124),Z6978,(R u1 Z15 1)⟩,⟨(R Z719 u80 80),(R (R Z4246 u62 62) u126 126),Z7820,(R Z719 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5259,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2286,Z6214,Z2286,Z2286⟩⟩,⟨⟨(R u84 Z187 84),(R u124 Z3308 124),Z7186,(R u84 Z187 84)⟩,⟨(R Z957 u20 20),(R Z4772 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2482,Z6438,Z2482,Z2482⟩⟩,⟨⟨Z365,Z3540,Z7381,Z365⟩,⟨Z1132,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1132,Z1132⟩,⟨Z1924,Z5770,Z1924,Z1924⟩,⟨(R (R Z2652 u20 20) u60 60),Z6638,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z545,Z3797,Z7611,Z545⟩,⟨(R u84 Z1238 84),Z5093,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u34 Z2150 34),Z6048,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2850,Z6778,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3087 124),Z7067,(R u1 Z38 1)⟩,⟨(R u16 Z778 16),(R (R Z4462 u62 62) u126 126),Z7848,(R u16 Z778 16)⟩,⟨(R u84 Z1453 84),Z5303,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2320 109),Z6266,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z262,Z3351,Z7240,Z262⟩,⟨(R u84 Z1019 84),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1628,Z5594,Z1628,Z1628⟩,⟨(R u113 Z2507 113),Z6473,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3586,Z7497,(R u65 Z446 65)⟩,⟨Z1155,Z4933,Z1155,Z1155⟩,⟨(R Z1976 u98 98),(R (R Z5858 u62 62) u126 126),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2734,Z6676,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z566 16),Z3847,Z7661,(R u16 Z566 16)⟩,⟨Z1315,Z5131,Z1315,Z1315⟩,⟨Z2212,Z6090,Z2212,Z2212⟩,⟨Z2868,Z6832,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3103 124),Z7111,(R u1 Z89 1)⟩,⟨(R u16 Z794 16),(R (R Z4714 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1490 93),Z5455,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2359 109),Z6358,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z298,Z3422,Z7307,Z298⟩,⟨(R u84 Z1035 84),(R Z4839 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5661 u62 62) u126 126),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6506,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z498,Z3637,Z7518,Z498⟩,⟨Z1190,(R (R Z5000 u62 62) u126 126),Z1190,Z1190⟩,⟨Z2041,Z5966,Z2041,Z2041⟩,⟨(R Z2786 u126 126),Z6712,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u16 Z582 16),Z3883,Z7680,(R u16 Z582 16)⟩,⟨Z1357,Z5161,Z1357,Z1357⟩,⟨Z2238,Z6126,Z2238,Z2238⟩,⟨Z2891,Z6869,Z2891,Z2891⟩⟩⟩,⟨⟨⟨Z141,Z3258,Z7153,Z141⟩,⟨(R Z904 u20 20),(R Z4750 u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z6398,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3493,Z7341,Z343⟩,⟨Z1091,(R Z4863 u72 72),Z1091,Z1091⟩,⟨Z1837,(R (R Z5715 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2586 49),Z6606,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z519,Z3730,Z7553,Z519⟩,⟨Z1211,Z5053,Z1211,Z1211⟩,⟨(R u103 Z2061 103),Z6008,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2823 103),Z6756,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4034 u72 72),Z7731,(R Z614 u80 80)⟩,⟨Z1396,Z5213,Z1396,Z1396⟩,⟨Z2269,Z6168,Z2269,Z2269⟩,⟨(R u124 Z2976 124),Z6909,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3033 124),Z7009,(R u65 Z21 65)⟩,⟨Z724,Z4354,Z7826,Z724⟩,⟨(R u84 Z1441 84),Z5264,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2300 45),Z6224,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3317,Z7204,(R u1 Z206 1)⟩,⟨Z962,(R Z4777 u72 72),Z962,Z962⟩,⟨(R u93 Z1590 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2486 u80 80),Z6446,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z369,Z3547,Z7386,Z369⟩,⟨Z1136,Z4910,Z1136,Z1136⟩,⟨(R u34 Z1937 34),(R (R Z5788 u62 62) u126 126),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u124 Z2665 124),Z6648,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z550,Z3813,Z7617,Z550⟩,⟨(R Z1251 u72 72),Z5103,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2172,Z6056,Z2172,Z2172⟩,⟨Z2854,Z6806,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u124 Z3091 124),Z7087,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u16 Z782 16),(R (R Z4506 u62 62) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5312 u62 62) u126 126),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2324 109),Z6274,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z270,Z3357,Z7244,Z270⟩,⟨(R u84 Z1023 84),(R Z4815 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1653 u80 80),(R (R Z5606 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6478,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3594,Z7501,Z459⟩,⟨Z1165,(R (R Z4964 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u103 (R u99 Z2008 99) 103),(R (R Z5871 u62 62) u126 126),(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2763,Z6682,Z2763,Z2763⟩⟩,⟨⟨(R u16 Z570 16),Z3853,Z7666,(R u16 Z570 16)⟩,⟨Z1323,Z5138,Z1323,Z1323⟩,⟨(R u99 Z2217 99),Z6098,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2873,Z6837,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 (R u93 Z3147 93) 109),Z7116,(R u1 Z100 1)⟩,⟨(R u16 Z798 16),(R Z4736 u72 72),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u93 Z1494 93),Z5464,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6374,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z303,Z3430,Z7313,Z303⟩,⟨(R u84 Z1039 84),(R Z4844 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R (R Z5670 u62 62) u126 126),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6512,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z502,Z3677,Z7540,Z502⟩,⟨Z1195,Z5007,Z1195,Z1195⟩,⟨Z2045,Z5978,Z2045,Z2045⟩,⟨Z2802,Z6724,Z2802,Z2802⟩⟩,⟨⟨Z593,(R Z3973 u72 72),Z7687,Z593⟩,⟨Z1362,Z5174,Z1362,Z1362⟩,⟨Z2246,Z6142,Z2246,Z2246⟩,⟨(R u113 Z2927 113),Z6876,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3263,Z7158,(R Z162 u20 20)⟩,⟨(R u84 Z920 84),(R Z4755 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1531 93),Z5521,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩⟩,⟨⟨(R Z347 u72 72),Z3500,Z7347,(R Z347 u72 72)⟩,⟨Z1107,(R Z4872 u72 72),Z1107,Z1107⟩,⟨(R u99 Z1851 99),Z5733,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2603 113),Z6614,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z528,Z3741,Z7559,Z528⟩,⟨Z1221,Z5062,Z1221,Z1221⟩,⟨Z2073,Z6016,Z2073,Z2073⟩,⟨(R u103 Z2830 103),Z6760,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4094,Z7800,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2273,Z6182,Z2273,Z2273⟩,⟨(R Z2997 u126 126),Z6918,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3079 124),Z7018,(R u65 Z26 65)⟩,⟨Z741,Z4402,Z7832,Z741⟩,⟨Z1445,Z5272,Z1445,Z1445⟩,⟨(R u45 Z2312 45),Z6240,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3321,Z7212,(R u65 Z232 65)⟩,⟨(R u84 Z970 84),(R Z4783 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1594 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),Z6451,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3564,Z7391,(R u16 Z373 16)⟩,⟨Z1142,(R (R Z4919 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1954,(R (R Z5809 u62 62) u126 126),Z1954,Z1954⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6656,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z557,Z3821,Z7635,Z557⟩,⟨(R u93 Z1281 93),Z5111,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u98 98),Z6070,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2858,Z6821,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3095 124),Z7092,(R u65 Z62 65)⟩,⟨(R u16 Z786 16),(R (R Z4546 u62 62) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z6282,Z2329,Z2329⟩⟩,⟨⟨Z290,Z3382,Z7271,Z290⟩,⟨(R u84 Z1027 84),(R Z4821 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1657 u80 80),(R (R Z5636 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2519 113),Z6486,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z478,Z3614,Z7507,Z478⟩,⟨Z1171,Z4975,Z1171,Z1171⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5938,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2773,Z6690,Z2773,Z2773⟩⟩,⟨⟨Z574,Z3857,Z7671,Z574⟩,⟨Z1347,Z5144,Z1347,Z1347⟩,⟨(R u99 Z2223 99),Z6108,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2878,Z6858,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3216,Z7127,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4740 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z6382,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3462,Z7319,(R Z322 u39 39)⟩,⟨(R u29 Z1044 29),(R Z4852 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u34 Z1829 34),Z5679,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2553 113),Z6520,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z507,Z3692,Z7544,Z507⟩,⟨Z1199,Z5016,Z1199,Z1199⟩,⟨Z2049,Z5985,Z2049,Z2049⟩,⟨(R Z2812 u39 39),Z6736,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z600,(R Z3990 u72 72),Z7711,Z600⟩,⟨Z1370,(R (R Z5181 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2253,Z6150,Z2253,Z2253⟩,⟨(R u113 Z2939 113),Z6883,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3274,Z7174,(R Z166 u20 20)⟩,⟨(R u84 Z924 84),(R Z4759 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1554 29),Z5526,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2455 16),Z6422,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z357,Z3506,Z7371,Z357⟩,⟨Z1114,(R Z4885 u72 72),Z1114,Z1114⟩,⟨Z1862,Z5743,Z1862,Z1862⟩,⟨(R u113 Z2614 113),Z6622,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z534,Z3763,Z7572,Z534⟩,⟨(R Z1226 u20 20),Z5069,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u109 Z2110 109),Z6024,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6767,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4122,Z7805,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1412,Z5240,Z1412,Z1412⟩,⟨Z2277,Z6190,Z2277,Z2277⟩,⟨Z3018,Z6948,Z3018,Z3018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3024 u60 60),Z6974,(R u1 Z6 1)⟩,⟨Z714,(R (R Z4182 u62 62) u126 126),Z7817,Z714⟩,⟨Z1425,Z5249,Z1425,Z1425⟩,⟨(R u124 Z2282 124),Z6208,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u84 Z181 84),Z3299,Z7182,(R u84 Z181 84)⟩,⟨Z936,(R Z4767 u72 72),Z936,Z936⟩,⟨(R u29 Z1566 29),Z5535,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2473,Z6432,Z2473,Z2473⟩⟩,⟨⟨(R u16 Z362 16),Z3536,Z7376,(R u16 Z362 16)⟩,⟨Z1124,(R Z4894 u72 72),Z1124,Z1124⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5754,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2649 u60 60),Z6632,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z542,Z3793,Z7605,Z542⟩,⟨(R u84 Z1232 84),Z5090,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2133 u97 97),Z6036,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2846,Z6774,Z2846,Z2846⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3084 124),Z7054,Z35⟩,⟨(R Z773 u80 80),Z4430,Z7844,(R Z773 u80 80)⟩,⟨(R u84 Z1450 84),Z5294,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2317 109),Z6252,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z255,Z3333,Z7231,Z255⟩,⟨(R u84 Z1016 84),(R Z4804 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1624,Z5588,Z1624,Z1624⟩,⟨(R u49 Z2503 49),Z6468,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3581,Z7494,(R u65 Z434 65)⟩,⟨Z1147,Z4927,Z1147,Z1147⟩,⟨(R Z1973 u98 98),(R (R Z5848 u62 62) u126 126),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2713 113),Z6668,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z563,Z3829,Z7641,Z563⟩,⟨Z1304,Z5122,Z1304,Z1304⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨Z2864,Z6827,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3100 124),Z7100,(R u65 Z69 65)⟩,⟨(R u16 Z791 16),(R (R Z4666 u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1487 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6352,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3395,Z7285,(R Z295 u72 72)⟩,⟨(R u84 Z1032 84),(R Z4828 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5652 u62 62) u126 126),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6502,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z492,Z3632,Z7514,Z492⟩,⟨Z1183,Z4996,Z1183,Z1183⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5960,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2783,Z6700,Z2783,Z2783⟩⟩,⟨⟨Z579,Z3880,Z7677,Z579⟩,⟨Z1354,Z5152,Z1354,Z1354⟩,⟨(R u99 Z2232 99),Z6122,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2887,Z6865,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3242,Z7150,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4746 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6392,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3488,Z7332,Z340⟩,⟨(R u93 Z1082 93),(R Z4858 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u34 Z1834 34),(R (R Z5703 u62 62) u126 126),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2576 49),Z6532,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z512,Z3725,Z7550,Z512⟩,⟨Z1205,Z5047,Z1205,Z1205⟩,⟨(R Z2055 u39 39),Z6002,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2819 103),Z6748,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z611,(R Z4010 u72 72),Z7725,Z611⟩,⟨Z1386,Z5189,Z1386,Z1386⟩,⟨(R Z2266 u60 60),Z6160,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z2970 u60 60),Z6901,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R u124 Z3030 124),Z6981,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z720 u80 80),Z4314,Z7822,(R Z720 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5261,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2287 124),Z6216,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z189 u72 72),(R u124 Z3309 124),Z7187,(R Z189 u72 72)⟩,⟨(R Z958 u20 20),(R Z4773 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1581 93),Z5544,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2483 u80 80),Z6440,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z366,Z3542,Z7382,Z366⟩,⟨Z1133,Z4904,Z1133,Z1133⟩,⟨(R u34 Z1925 34),(R (R Z5772 u62 62) u126 126),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6640,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z546,Z3799,Z7612,Z546⟩,⟨(R u84 Z1240 84),Z5098,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u34 Z2151 34),Z6050,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2851,Z6794,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u124 Z3088 124),Z7082,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u16 Z779 16),Z4470,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5305 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2321 109),Z6268,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z263,Z3352,Z7241,Z263⟩,⟨(R u84 Z1020 84),(R Z4812 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1639,Z5597,Z1639,Z1639⟩,⟨(R u113 Z2508 113),Z6474,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3589,Z7498,(R u65 Z447 65)⟩,⟨Z1158,(R (R Z4935 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5862 u62 62) u126 126),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2750,Z6678,Z2750,Z2750⟩⟩,⟨⟨Z567,Z3848,Z7662,Z567⟩,⟨Z1318,Z5133,Z1318,Z1318⟩,⟨(R Z2213 u35 35),Z6092,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2869,Z6833,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3104 124),Z7112,(R u1 Z90 1)⟩,⟨(R u16 Z795 16),(R (R Z4730 u62 62) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2360 109),Z6360,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3424,Z7308,(R Z299 u72 72)⟩,⟨(R u84 Z1036 84),(R Z4840 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5666,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2529 49),Z6508,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z499,Z3639,Z7520,Z499⟩,⟨Z1191,Z5001,Z1191,Z1191⟩,⟨Z2042,Z5968,Z2042,Z2042⟩,⟨Z2787,Z6719,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z583 16),Z3884,Z7681,(R u16 Z583 16)⟩,⟨Z1358,(R (R Z5163 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2242,Z6128,Z2242,Z2242⟩,⟨Z2892,Z6872,Z2892,Z2892⟩⟩⟩,⟨⟨⟨Z148,Z3259,Z7154,Z148⟩,⟨(R Z905 u20 20),(R Z4751 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1527 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6400,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3495,Z7342,(R u103 Z344 103)⟩,⟨Z1095,(R Z4864 u72 72),Z1095,Z1095⟩,⟨Z1838,Z5720,Z1838,Z1838⟩,⟨(R u49 Z2588 49),Z6608,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z522,Z3732,Z7554,Z522⟩,⟨Z1215,(R (R Z5056 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u103 Z2062 103),Z6010,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2827 103),Z6757,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4042 u62 62) u72 72) u126 126),Z7797,(R Z616 u80 80)⟩,⟨Z1402,Z5218,Z1402,Z1402⟩,⟨Z2270,Z6170,Z2270,Z2270⟩,⟨(R u124 Z2986 124),Z6910,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3034 124),Z7010,(R u65 Z22 65)⟩,⟨(R u16 Z729 16),(R (R Z4362 u62 62) u126 126),Z7828,(R u16 Z729 16)⟩,⟨Z1442,(R (R Z5266 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u45 Z2302 45),Z6228,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3318,Z7207,(R u65 Z221 65)⟩,⟨(R u84 Z967 84),(R Z4779 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1591 93),Z5567,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2487 u80 80),Z6448,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u16 Z370 16),Z3548,Z7387,(R u16 Z370 16)⟩,⟨Z1137,Z4911,Z1137,Z1137⟩,⟨Z1940,(R (R Z5800 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u84 Z2667 84),Z6650,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z551,Z3816,Z7618,Z551⟩,⟨Z1254,Z5104,Z1254,Z1254⟩,⟨Z2175,Z6057,Z2175,Z2175⟩,⟨Z2855,Z6811,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3092 124),Z7088,(R u1 Z43 1)⟩,⟨(R u16 Z783 16),Z4514,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u124 Z1458 124),Z5420,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2325 109),Z6276,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z281,Z3359,Z7247,Z281⟩,⟨(R u84 Z1024 84),(R Z4816 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1654,Z5618,Z1654,Z1654⟩,⟨(R u113 Z2514 113),Z6480,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z471,Z3595,Z7504,Z471⟩,⟨Z1167,Z4966,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5879,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2764,Z6683,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z571 16),Z3854,Z7667,(R u16 Z571 16)⟩,⟨Z1327,Z5139,Z1327,Z1327⟩,⟨Z2218,Z6100,Z2218,Z2218⟩,⟨Z2874,Z6838,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u109 (R u93 Z3150 93) 109),Z7117,(R u1 Z102 1)⟩,⟨(R u16 Z799 16),(R Z4737 u72 72),(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R u93 Z1495 93),Z5466,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6376,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z308,Z3451,Z7314,Z308⟩,⟨(R u84 Z1040 84),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5675,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2549 113),Z6514,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z503,Z3689,Z7541,Z503⟩,⟨Z1196,Z5008,Z1196,Z1196⟩,⟨Z2046,Z5980,Z2046,Z2046⟩,⟨(R Z2808 u39 39),Z6726,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z594,(R Z3974 u72 72),Z7705,Z594⟩,⟨Z1365,(R (R Z5176 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2247,Z6144,Z2247,Z2247⟩,⟨(R u113 Z2928 113),Z6877,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z163,Z3264,Z7163,Z163⟩,⟨(R u84 Z921 84),(R Z4756 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1532 93),Z5522,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2452,Z6408,Z2452,Z2452⟩⟩,⟨⟨Z354,Z3501,Z7349,Z354⟩,⟨Z1108,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1108,Z1108⟩,⟨(R u99 Z1852 99),Z5734,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6616,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z531,Z3756,Z7567,Z531⟩,⟨(R Z1222 u20 20),Z5064,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2082 u72 72),Z6018,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2831,Z6762,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4102,Z7801,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1409,(R (R Z5233 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u124 Z2274 124),Z6184,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2999,Z6920,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3080 124),Z7021,(R u65 Z28 65)⟩,⟨Z742,(R (R Z4414 u62 62) u126 126),Z7833,Z742⟩,⟨(R u124 Z1446 124),Z5273,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2313 109),Z6242,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3324,Z7213,(R u65 Z233 65)⟩,⟨(R u84 Z971 84),(R Z4799 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1595 93),Z5577,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2494 49),Z6452,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z376,Z3572,Z7396,Z376⟩,⟨Z1143,Z4920,Z1143,Z1143⟩,⟨Z1966,(R (R Z5812 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6658,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z559,Z3823,Z7636,Z559⟩,⟨(R u93 Z1286 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u98 98),Z6074,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2859,Z6822,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3096 124),Z7093,(R u65 Z63 65)⟩,⟨(R u16 Z787 16),Z4554,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1483 29),Z5427,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6284,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z291,Z3385,Z7272,Z291⟩,⟨(R u84 Z1028 84),(R Z4822 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1658 u80 80),Z5637,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6488,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z486,Z3615,Z7508,Z486⟩,⟨Z1172,(R (R Z4977 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5946,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2776,Z6692,Z2776,Z2776⟩⟩,⟨⟨Z575,Z3861,Z7672,Z575⟩,⟨Z1348,(R (R Z5146 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u99 Z2224 99),Z6114,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2880,Z6861,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3233,Z7145,(R u99 (R u65 Z118 65) 99)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4741 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6384,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3463,Z7320,(R Z323 u39 39)⟩,⟨(R u29 Z1057 29),(R Z4853 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u34 Z1830 34),(R (R Z5691 u62 62) u126 126),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2555 113),Z6524,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z508,Z3694,Z7545,Z508⟩,⟨Z1200,(R (R Z5019 u62 62) u126 126),Z1200,Z1200⟩,⟨Z2050,Z5986,Z2050,Z2050⟩,⟨(R Z2813 u39 39),Z6740,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z601,(R Z3994 u72 72),Z7712,Z601⟩,⟨Z1375,Z5183,Z1375,Z1375⟩,⟨Z2255,Z6152,Z2255,Z2255⟩,⟨Z2942,Z6887,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3284,Z7176,(R Z167 u20 20)⟩,⟨(R u84 Z925 84),(R Z4761 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1555 29),Z5527,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2456,Z6424,Z2456,Z2456⟩⟩,⟨⟨(R u16 Z358 16),Z3527,Z7372,(R u16 Z358 16)⟩,⟨Z1116,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1116,Z1116⟩,⟨Z1863,(R (R Z5745 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6624,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨Z536,Z3765,Z7573,Z536⟩,⟨(R Z1227 u20 20),(R (R Z5071 u62 62) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2115 109),Z6026,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6768,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4134,Z7806,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨(R u124 Z2278 124),Z6192,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3020 u60 60),Z6951,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41526 ok41526)
