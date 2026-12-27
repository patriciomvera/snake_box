import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38510 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906676941) (lf 7674638242969750470664) (lf 155653)) (node (lf 7969822186296669536392) (lf 734172511369134104) (lf 1108013063494090800) (lf 7969822186296669536392)) (node (lf 93696104730989123407855638) (lf 9371900836136794882072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12396716473473078755400) (lf 900818889037381684) (lf 12396716473473078755400) (lf 12396716473473078755400))) (node (node (lf 4899020807) (lf 974937) (lf 9076861010750892507148) (lf 4899020807)) (node (lf 1351843) (lf 900806791725080606) (lf 1351843) (lf 1351843)) (node (lf 94905178124558540946620442) (lf 8265096193911231774748) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116164807) (lf 963880278936961096) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 5435940873) (lf 3277077) (lf 738672804677025814) (lf 5435940873)) (node (lf 59926672416805) (lf 963870386754863158) (lf 59926672416805) (lf 59926672416805)) (node (lf 614467) (lf 810742494416699432) (lf 614467) (lf 614467)) (node (lf 1826971) (lf 127553751859214) (lf 1826971) (lf 1826971))) (node (node (lf 30238650343447) (lf 3547567) (lf 972886377069330464) (lf 30238650343447)) (node (lf 62125695688745) (lf 7084252369413516525592) (lf 62125695688745) (lf 62125695688745)) (node (lf 7969930299079227113608) (lf 8265042159511796252716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925351) (lf 936856482887630916) (lf 1925351) (lf 1925351)))) (node (node (node (lf 7158066364012550996100) (lf 7584211053) (lf 1044949471886704648) (lf 7158066364012550996100)) (node (lf 85837127663781805736280076) (lf 954846689523949592) (lf 1044953873959813188) (lf 85837127663781805736280076)) (node (lf 135801968320663) (lf 8264852999531353325596) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 864791191529979958) (lf 64327403610181) (lf 64327403610181))) (node (node (lf 1006739467) (lf 134156258083004) (lf 6125057700878335901710) (lf 1006739467)) (node (lf 1026919682631049378) (lf 107214061027368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4094074925) (lf 1144001175226744862) (lf 4094074925) (lf 4094074925)) (node (lf 6510288983) (lf 9371909876321398472788) (lf 6510288983) (lf 6510288983))) (node (node (lf 10035389090458612383756) (lf 3408159) (lf 1044936278686498838) (lf 10035389090458612383756)) (node (lf 130304007577765) (lf 1008911880586788928) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412670170696942895236) (lf 900819985864507432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832804045) (lf 96765278027808) (lf 14832804045) (lf 14832804045))) (node (node (lf 100615985488019) (lf 3440973) (lf 1108016358136594464) (lf 100615985488019)) (node (lf 12886352046) (lf 810731499300388888) (lf 12886352046) (lf 12886352046)) (node (lf 100344827885064449117683724) (lf 6715425586424339398702) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6778560549) (lf 134155989114996) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 10000375941) (lf 16309182643) (lf 1044916486805815308) (lf 10000375941)) (node (lf 86441664369572064459407374) (lf 819740898585133084) (lf 9076861048134287851600) (lf 86441664369572064459407374)) (node (lf 3825655849) (lf 7822203199355556839452) (lf 3825655849) (lf 3825655849)) (node (lf 134704738771141) (lf 1008906379606097974) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 95118293049483) (lf 925761) (lf 9076590795872761413646) (lf 95118293049483)) (node (lf 819750800901554310) (lf 900814488306475052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4362592287) (lf 7527091324072197799966) (lf 4362592287) (lf 4362592287)) (node (lf 119311441764553) (lf 828747552714588168) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 46731190542357) (lf 3457321) (lf 127554354970656) (lf 46731190542357)) (node (lf 25841409253391) (lf 1144024269602144328) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120453701) (lf 1144026463994478632) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321375) (lf 747687708499165220) (lf 15101321375) (lf 15101321375))) (node (node (lf 18143619768329) (lf 3178841) (lf 7969930278730879074340) (lf 18143619768329)) (node (lf 64325255864357) (lf 8264925054926368129048) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629901) (lf 8265006131814288850990) (lf 130306960629901) (lf 130306960629901)) (node (lf 6912794663) (lf 9076437670186895654920) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 4764917767) (lf 7986667575) (lf 9076545758776975998988) (lf 4764917767)) (node (lf 6509830175) (lf 107212853608476) (lf 6509830175) (lf 6509830175)) (node (lf 105565532897460) (lf 7527136358968959959068) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426915254295) (lf 954868681635692608) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 3154239495) (lf 3383707) (lf 882786895388737556) (lf 3154239495)) (node (lf 10920724715757726105608) (lf 918829992434565166) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 17114325151) (lf 9371846796239801221150) (lf 17114325151) (lf 17114325151)) (node (lf 761939) (lf 828747552983023628) (lf 761939) (lf 761939))) (node (node (lf 99516071190661) (lf 3522869) (lf 936845484885409824) (lf 99516071190661)) (node (lf 131404458762415) (lf 1008923970718318659) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035271) (lf 7527082324569524437036) (lf 128107132035271) (lf 128107132035271)) (node (lf 106389051217826615441096736) (lf 1107976778201088038) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 84628054252196339615170568) (lf 3244397) (lf 1044953871946547238) (lf 84628054252196339615170568)) (node (lf 134702322458773) (lf 7822284261949826400280) (lf 134702322458773) (lf 134702322458773)) (node (lf 16040845455) (lf 1008901981559586862) (lf 16040845455) (lf 16040845455)) (node (lf 15638233288) (lf 747672307484590088) (lf 15638233288) (lf 15638233288))))) (node (node (node (node (lf 1204357) (lf 1957999) (lf 7231952413996934955016) (lf 1204357)) (node (lf 253979) (lf 878288798956634136) (lf 1044949475107930168) (lf 253979)) (node (lf 101717107957911) (lf 1008889886931681304) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 8265096207105371308084) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 4899151881) (lf 958521) (lf 6493929531958414721038) (lf 4899151881)) (node (lf 1351717) (lf 1008895937332641822) (lf 1351717) (lf 1351717)) (node (lf 1548443) (lf 963856089681149980) (lf 1548443) (lf 1548443)) (node (lf 135804116066455) (lf 1144024264971518024) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 2214699017) (lf 3375385) (lf 936831191234117654) (lf 2214699017)) (node (lf 90673421238059478307651620) (lf 100063074869302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 1008900880973791272) (lf 1663171) (lf 1663171)) (node (lf 999920077649821850) (lf 792718756500865044) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 84023517438318590189256710) (lf 3260741) (lf 972891874627551264) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 702645112269930520) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443753096) (lf 7896125292435443646508) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990891) (lf 127556503429188) (lf 1990891) (lf 1990891)))) (node (node (node (lf 2483101701) (lf 7584210993) (lf 1062977064535949320) (lf 2483101701)) (node (lf 846763051944411276) (lf 89620399128600) (lf 9076861041537218084932) (lf 846763051944411276)) (node (lf 9076626847213796245654) (lf 864776894657396764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 8265042165009354391606) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 13624254603) (lf 140204243271902) (lf 7305649321597894688782) (lf 13624254603)) (node (lf 1368103) (lf 109962102112296) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 774706004842872862) (lf 12953559213) (lf 12953559213)) (node (lf 5973401625) (lf 1008923971792142422) (lf 5973401625) (lf 5973401625))) (node (node (lf 3422740499) (lf 3522847) (lf 9076734915458884042774) (lf 3422740499)) (node (lf 130304812884133) (lf 105560633008192) (lf 130304812884133) (lf 130304812884133)) (node (lf 47833655336967) (lf 1144014369366392872) (lf 47833655336967) (lf 47833655336967)) (node (lf 14832738461) (lf 107760394469408) (lf 14832738461) (lf 14832738461))) (node (node (lf 118209782210711) (lf 3375445) (lf 1044926384021225508) (lf 118209782210711)) (node (lf 12282405043) (lf 963853888912687128) (lf 12282405043) (lf 12282405043)) (node (lf 114912724082885) (lf 810743597954924590) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638241445) (lf 5534653800828964536328) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 13221666949) (lf 7852564533) (lf 747674506507845644) (lf 13221666949)) (node (lf 999886538786652302) (lf 900809546141335580) (lf 9076861052532334362712) (lf 999886538786652302)) (node (lf 4362543157) (lf 7084360458003596869660) (lf 4362543157) (lf 4362543157)) (node (lf 121510330671253) (lf 7822320312737077985344) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 112710479093893) (lf 3187075) (lf 1044949472289357838) (lf 112710479093893)) (node (lf 8486322024707295297670) (lf 1008900880973979692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 9371765731446508404766) (lf 4228243487) (lf 4228243487)) (node (lf 119311441666201) (lf 972862740790706184) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 83418980732527781374738436) (lf 3457325) (lf 792724797103849504) (lf 83418980732527781374738436)) (node (lf 91276186993368266130636814) (lf 112157702848579) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535120453641) (lf 1008923970718318632) (lf 44535120453641) (lf 44535120453641)) (node (lf 2089183) (lf 891802896575283236) (lf 2089183) (lf 2089183))) (node (node (lf 48929945346057) (lf 3440987) (lf 9002947946860493013028) (lf 48929945346057)) (node (lf 93091568025198314593337364) (lf 7084360455804573614104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 900815590502498350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257831) (lf 6789068426640514777096) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 11208302727) (lf 140204310323415) (lf 7674638245168773726220) (lf 11208302727)) (node (lf 53328528777241) (lf 89620801191966) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565532881048) (lf 864776897878818844) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038939215151126) (lf 1008911877164236864) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 11745222795) (lf 3326217) (lf 1107966880112705556) (lf 11745222795)) (node (lf 3154485291) (lf 107214061568046) (lf 3154485291) (lf 3154485291)) (node (lf 96716463925156082222497824) (lf 9371864810638310735902) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 778315) (lf 1071941932861472780) (lf 778315) (lf 778315))) (node (node (lf 117108525670533) (lf 3473719) (lf 1071953475719790624) (lf 117108525670533)) (node (lf 131403384938639) (lf 123156241973344) (lf 131403384938639) (lf 131403384938639)) (node (lf 128106595147913) (lf 7379517379178834346028) (lf 128106595147913) (lf 128106595147913)) (node (lf 1013431976714764496) (lf 936845489918836784) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 101715094462613) (lf 3342703) (lf 7969822198936891752496) (lf 101715094462613)) (node (lf 9002839869819446395028) (lf 9371810764144247308312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1071978771065159822) (lf 8264961099116549947444) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906726059) (lf 891787497707929608) (lf 15906726059) (lf 15906726059))))) (node (node (node (node (lf 1204359) (lf 17114718443) (lf 9076626821371245559816) (lf 1204359)) (node (lf 1302683) (lf 783715955561054232) (lf 7674737355146901635140) (lf 1302683)) (node (lf 135802505339063) (lf 6346391615862070296604) (lf 135802505339063) (lf 135802505339063)) (node (lf 5704933395) (lf 1008905280094470196) (lf 5704933395) (lf 5704933395))) (node (node (lf 110511187370119) (lf 1040507) (lf 792711602964267022) (lf 110511187370119)) (node (lf 55528894341157) (lf 86868935335966) (lf 55528894341157) (lf 55528894341157)) (node (lf 1466539) (lf 1144000075715706908) (lf 1466539) (lf 1466539)) (node (lf 9076770979996205891734) (lf 8265105227498765598796) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 5436088333) (lf 3522841) (lf 7231862349700968775702) (lf 5436088333)) (node (lf 97318390292645) (lf 900825483422752832) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115943860034904130) (lf 1008901980485435432) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321693) (lf 85222217744406) (lf 6510321693) (lf 6510321693))) (node (node (lf 100615582834835) (lf 3211591) (lf 127557845057568) (lf 100615582834835)) (node (lf 7583703081) (lf 7084261376612771282968) (lf 7583703081) (lf 7583703081)) (node (lf 1663115) (lf 8265096202707324796972) (lf 1663115) (lf 1663115)) (node (lf 1990819) (lf 127556637646918) (lf 1990819) (lf 1990819)))) (node (node (node (lf 4630618117) (lf 13577312605488510795824) (lf 639588115048153100) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 734173611149213724) (lf 1044953874094030918) (lf 8117414155484147122316)) (node (lf 35737953558581) (lf 6420241642551826022428) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530437) (lf 8265060179407863906358) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 1155085) (lf 1148553160883421374) (lf 9076536752677232869390) (lf 1155085)) (node (lf 88858040197222780681601030) (lf 10939662376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 9371729702649489375262) (lf 12685058205) (lf 12685058205)) (node (lf 48933972287513) (lf 698134917183275016) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 12013707411) (lf 3309861) (lf 9076861016248450646038) (lf 12013707411)) (node (lf 8707655931444491223180) (lf 1144021520621748288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12027736550504384708614) (lf 954873077803057192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8523620447) (lf 114359611818016) (lf 8523620447) (lf 8523620447))) (node (node (lf 7896026202252887867526) (lf 3490133) (lf 9076590807967389319204) (lf 7896026202252887867526)) (node (lf 16308953267) (lf 7379472332187444281368) (lf 16308953267) (lf 16308953267)) (node (lf 112713566560397) (lf 7896026214343152943150) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547845) (lf 7674476113383164837896) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 1006706695) (lf 134706483601589) (lf 936825693675978764) (lf 1006706695)) (node (lf 18144022470681) (lf 954848888547205148) (lf 9076870070726705397868) (lf 18144022470681)) (node (lf 4362543145) (lf 810733702350274588) (lf 4362543145) (lf 4362543145)) (node (lf 8117540287063797563540) (lf 9371846814931498893376) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 918820095354028164) (lf 3293443) (lf 1108013061212389390) (lf 918820095354028164)) (node (lf 31339370061863) (lf 107213927350316) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575599) (lf 7896071241543333707806) (lf 12953575599) (lf 12953575599)) (node (lf 123709622395033) (lf 1107970729612066824) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 86321931657363) (lf 3457327) (lf 972868784883023904) (lf 86321931657363)) (node (lf 91277957943850287122137102) (lf 1144026468625399884) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933166948361) (lf 1144037459110920232) (lf 48933166948361) (lf 48933166948361)) (node (lf 6510338137) (lf 1107975678689460260) (lf 6510338137) (lf 6510338137))) (node (node (lf 31337759285257) (lf 3375457) (lf 9076861023945032040484) (lf 31337759285257)) (node (lf 101716973740181) (lf 7084369463003828371480) (lf 101716973740181) (lf 101716973740181)) (node (lf 14966988999) (lf 918829989012013102) (lf 14966988999) (lf 14966988999)) (node (lf 16577781959) (lf 9076464691784659927048) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 13355835527) (lf 1144050111280365782) (lf 1044936278015410188) (lf 13355835527)) (node (lf 4362346521) (lf 810737553727979550) (lf 4362346521) (lf 4362346521)) (node (lf 499739) (lf 8265042150715703230492) (lf 499739) (lf 499739)) (node (lf 135804250415315) (lf 7896125307828606435400) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 11745353871) (lf 3440913) (lf 7969822183543728963604) (lf 11745353871)) (node (lf 11611234443) (lf 954862082686738484) (lf 11611234443) (lf 11611234443)) (node (lf 869299194305118384) (lf 9371900839435329765406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 679963) (lf 747682759824424974) (lf 679963) (lf 679963))) (node (node (lf 7822230220957885309074) (lf 3391803) (lf 972878680487821344) (lf 7822230220957885309074)) (node (lf 8781505959783715651726) (lf 1144037461594194016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906181) (lf 7822284272944942678060) (lf 128107668906181) (lf 128107668906181)) (node (lf 123709823844560) (lf 1071953478740197424) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 119309428007063) (lf 3252619) (lf 1044942877501194288) (lf 119309428007063)) (node (lf 31339772796967) (lf 900803495874592792) (lf 31339772796967) (lf 31339772796967)) (node (lf 62127843418185) (lf 7822284277342989189172) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 1107960283042938888) (lf 1941613) (lf 1941613))))) (node (node (node (node (lf 1335435) (lf 140203773452463) (lf 9076680864566774104072) (lf 1335435)) (node (lf 18143888187405) (lf 900809545872900120) (lf 9076689904751377694788) (lf 18143888187405)) (node (lf 135801968418983) (lf 7379409283991684235292) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309215443) (lf 7527136373262611120182) (lf 16309215443) (lf 16309215443))) (node (node (lf 109960357789828) (lf 16376496348) (lf 972855590743441422) (lf 109960357789828)) (node (lf 99517413499013) (lf 1144021518340046878) (lf 99517413499013) (lf 99517413499013)) (node (lf 1548349) (lf 900806791724859422) (lf 1548349) (lf 1548349)) (node (lf 53332287348821) (lf 9371954907919625748556) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 5436219401) (lf 3473693) (lf 9076545764274534137878) (lf 5436219401)) (node (lf 130303739125925) (lf 954868679756505152) (lf 130303739125925) (lf 130303739125925)) (node (lf 97926681115943859833552900) (lf 1008905279020367912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305045) (lf 90170355646496) (lf 15101305045) (lf 15101305045))) (node (node (lf 118208171548823) (lf 3408201) (lf 130857453862944) (lf 118208171548823)) (node (lf 105564995961004) (lf 7895918115857467949080) (lf 105564995961004) (lf 105564995961004)) (node (lf 44535388872717) (lf 963864885774172204) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693637) (lf 1071971070926241872) (lf 7315693637) (lf 7315693637)))) (node (node (node (lf 9463472261) (lf 16443662547) (lf 5534689831825006821388) (lf 9463472261)) (node (lf 86440483642843358226989070) (lf 107212853018652) (lf 1044953874765119568) (lf 86440483642843358226989070)) (node (lf 35737953558569) (lf 7895981168451274506268) (lf 35737953558569) (lf 35737953558569)) (node (lf 117112149942421) (lf 954863184077553718) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 3020136461) (lf 8523751521) (lf 7969786151448175050766) (lf 3020136461)) (node (lf 88859811120685952352403462) (lf 783720904101576748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548445) (lf 810734801861902366) (lf 1548445) (lf 1548445)) (node (lf 6510288921) (lf 85221278220296) (lf 6510288921) (lf 6510288921))) (node (node (lf 7748434236364146507923) (lf 3260711) (lf 882795691481792544) (lf 7748434236364146507923)) (node (lf 1433647) (lf 963880277192015939) (lf 1433647) (lf 1433647)) (node (lf 15503909063) (lf 1144024264971190312) (lf 15503909063) (lf 15503909063)) (node (lf 8523603999) (lf 15570526240) (lf 8523603999) (lf 8523603999))) (node (node (lf 18143619768341) (lf 3424599) (lf 7969876235535350530084) (lf 18143619768341)) (node (lf 31339638579221) (lf 8264916047727113371672) (lf 31339638579221) (lf 31339638579221)) (node (lf 130306155323533) (lf 7379562416274619760686) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927751) (lf 6789041405042750504968) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 1543626759) (lf 1103514964915290292) (lf 1107962482066194444) (lf 1543626759)) (node (lf 2214846489) (lf 1008892084880957468) (lf 2214846489) (lf 2214846489)) (node (lf 101717107974297) (lf 8264961085922410414108) (lf 101717107974297) (lf 101717107974297)) (node (lf 9003002018649834291348) (lf 918839884616663104) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 1171471) (lf 3449251) (lf 738671705165398036) (lf 1171471)) (node (lf 26940786647049) (lf 810743601377476654) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819292319) (lf 7527172388865490616350) (lf 12819292319) (lf 12819292319)) (node (lf 977398781112287384) (lf 85221546655756) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 117108525670547) (lf 3391797) (lf 1107976775717404704) (lf 117108525670547)) (node (lf 105015240155303) (lf 116555749425219) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502125765) (lf 8264925065921484406828) (lf 119310502125765) (lf 119310502125765)) (node (lf 6510288977) (lf 936839992360697894) (lf 6510288977) (lf 6510288977))) (node (node (lf 48930482233353) (lf 3490145) (lf 1044936279760240678) (lf 48930482233353)) (node (lf 103916265447573) (lf 819738702581776408) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730767) (lf 9371900848231422787630) (lf 16040730767) (lf 16040730767)) (node (lf 15638249700) (lf 7969669054559328321544) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 7305658333200028598407) (lf 1144050110474928310) (lf 1044949472155140108) (lf 7305658333200028598407)) (node (lf 303139) (lf 864780749256523806) (lf 303139) (lf 303139)) (node (lf 1007679) (lf 7896125283639350624284) (lf 1007679) (lf 1007679)) (node (lf 122610110881943) (lf 7896161336625625464904) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 3288457229) (lf 3358995) (lf 1044953870738587668) (lf 3288457229)) (node (lf 8633859947400709554314) (lf 1144013272338382900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115490054320) (lf 1008893185466564638) (lf 106115490054320) (lf 106115490054320)) (node (lf 1810635) (lf 882783600545136654) (lf 1810635) (lf 1810635))) (node (node (lf 1237015) (lf 3350935) (lf 972885277557686304) (lf 1237015)) (node (lf 35737416622125) (lf 139646433361987) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311039013001) (lf 9371810775139363586092) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925349) (lf 891820488761327684) (lf 1925349) (lf 1925349))) (node (node (lf 119309428007049) (lf 3219847) (lf 1044953872617635888) (lf 119309428007049)) (node (lf 30239992635415) (lf 9371864807339775852568) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965261) (lf 9371810779537410097204) (lf 7583965261) (lf 7583965261)) (node (lf 13429734148749317144652) (lf 6789149491433807593480) (lf 13429734148749317144652) (lf 13429734148749317144652)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15906676909) (lf 7969786148149640167432) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 702645109250031640) (lf 9076861030542101807152) (lf 972878684850667656)) (node (lf 93696104703966975552176150) (lf 8265105198911463276568) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027432137) (lf 9371846808334429126708) (lf 14027432137) (lf 14027432137))) (node (node (lf 1677795333) (lf 974905) (lf 6051198666989325418510) (lf 1677795333)) (node (lf 1368227) (lf 900827138461597726) (lf 1368227) (lf 1368227)) (node (lf 1564861) (lf 954848890426392604) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 9371909869724328706120) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 3288604687) (lf 3293461) (lf 792716001010778134) (lf 3288604687)) (node (lf 59926672416781) (lf 963877534855512118) (lf 59926672416781) (lf 59926672416781)) (node (lf 680003) (lf 864785690750451752) (lf 680003) (lf 680003)) (node (lf 1728715) (lf 1071941932995690510) (lf 1728715) (lf 1728715))) (node (node (lf 47830836387863) (lf 3178821) (lf 127556636950560) (lf 47830836387863)) (node (lf 4362477615) (lf 7379400274593406222360) (lf 4362477615) (lf 4362477615)) (node (lf 8560226109437932765320) (lf 900814490990870572) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990887) (lf 972885277557686299) (lf 1990887) (lf 1990887)))) (node (node (node (lf 1089541) (lf 62129856946257) (lf 8707800026287440527368) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 963853888912908312) (lf 1062977068562481220) (lf 85837127663780156267462668)) (node (lf 7010591510958326464662) (lf 711654510547943452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 9371810780636921724982) (lf 48933972254741) (lf 48933972254741))) (node (node (lf 80396297311661228071944203) (lf 2089087) (lf 6493992582353198022670) (lf 80396297311661228071944203)) (node (lf 1026915284114751620) (lf 100066497314856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094074909) (lf 7379472335485979164702) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348761) (lf 1008922872280514644) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 10035389090458612383752) (lf 3440927) (lf 1044942875756363798) (lf 10035389090458612383752)) (node (lf 103915728511117) (lf 1008911876090257472) (lf 103915728511117) (lf 103915728511117)) (node (lf 8412670172895966150788) (lf 963870381587218472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810645) (lf 101165472088096) (lf 1810645) (lf 1810645))) (node (node (lf 118208171532435) (lf 3457357) (lf 1108019656671526944) (lf 118208171532435)) (node (lf 12886352044) (lf 819738698689347608) (lf 12886352044) (lf 12886352044)) (node (lf 100344827939109294114947084) (lf 7084360467899201519662) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709733) (lf 135255500742774) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 11074117765) (lf 1108019665060905138) (lf 675616912067182604) (lf 11074117765)) (node (lf 105014031999119) (lf 864780749122306076) (lf 1062977069904658520) (lf 105014031999119)) (node (lf 3825655833) (lf 8264925057125391384604) (lf 3825655833) (lf 3825655833)) (node (lf 119311307415701) (lf 9371954895824997842998) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 112710479093899) (lf 794689) (lf 7674674275065304383502) (lf 112710479093899)) (node (lf 1035927981531652258) (lf 954857684640227372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4228309039) (lf 7896026205547059920926) (lf 4228309039) (lf 4228309039)) (node (lf 119311441764505) (lf 882790748243132424) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 46732801155093) (lf 3375405) (lf 1062939679260966944) (lf 46732801155093)) (node (lf 34637770711055) (lf 954875276826345539) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933166964805) (lf 1008922871206674472) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827031) (lf 792723704772952100) (lf 1827031) (lf 1827031))) (node (node (lf 31338296188951) (lf 3277145) (lf 1044949473765752868) (lf 31338296188951)) (node (lf 64324987297813) (lf 783709905562746904) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 864786793483468846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927463) (lf 5534689829625983565832) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 4765048839) (lf 69826975031351) (lf 6789194529629104635916) (lf 4765048839)) (node (lf 53330676293663) (lf 1144003926019784732) (lf 53330676293663) (lf 53330676293663)) (node (lf 864792845495992472) (lf 7822284264148849655836) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 65426780905495) (lf 9371900858127027437632) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 3154370575) (lf 3178761) (lf 972858889278324756) (lf 3154370575)) (node (lf 10920724719606218145800) (lf 1008901984982138926) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1581121) (lf 7896125284738862252062) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 882790748511567884) (lf 761931) (lf 761931))) (node (node (lf 117108257235077) (lf 3359031) (lf 972874282441244704) (lf 117108257235077)) (node (lf 131403519221903) (lf 117655261069379) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912455614601) (lf 8264952087519248678956) (lf 114912455614601) (lf 114912455614601)) (node (lf 123710025179345) (lf 828759098861748272) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 84628054252200188107210760) (lf 3309933) (lf 1062977066549215270) (lf 84628054252200188107210760)) (node (lf 6936804533563976614036) (lf 7896071238244798824472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065159878) (lf 9371954891426951331886) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7449976939) (lf 792708304429383688) (lf 7449976939) (lf 7449976939))))) (node (node (node (node (lf 1335429) (lf 69826572574767) (lf 7674674271766769500168) (lf 1335429)) (node (lf 221203) (lf 89620398538776) (lf 1044953873154506808) (lf 221203)) (node (lf 135802102669491) (lf 9371954879332323426328) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 954862084565925940) (lf 123159329734856) (lf 123159329734856))) (node (node (lf 4899282953) (lf 7852466233) (lf 6789077437138304417806) (lf 4899282953)) (node (lf 29140078370853) (lf 1008893184392585246) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564851) (lf 9371909845535072895004) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571270) (lf 8265096220299510841420) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 3288440841) (lf 3408153) (lf 972859988789952534) (lf 3288440841)) (node (lf 90673421184014633310388236) (lf 1144014371850010678) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1728707) (lf 94565516541992) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 882786899080019988) (lf 1810525) (lf 1810525))) (node (node (lf 84023517546404981246148614) (lf 3293509) (lf 127557308121120) (lf 84023517546404981246148614)) (node (lf 4362477613) (lf 9371648634557661675544) (lf 4362477613) (lf 4362477613)) (node (lf 1679563) (lf 8265060173910305767468) (lf 1679563) (lf 1679563)) (node (lf 1925315) (lf 127556503167044) (lf 1925315) (lf 1925315)))) (node (node (node (lf 4630585349) (lf 62129856716849) (lf 1071984263790706696) (lf 4630585349)) (node (lf 990878240020267148) (lf 83570400452632) (lf 1044949476047454278) (lf 990878240020267148)) (node (lf 9076653869361651826838) (lf 1008892084880736284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 900819988549009462) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 11476787339) (lf 140204243271870) (lf 7674584203072756809742) (lf 11476787339)) (node (lf 30239724216359) (lf 116559171977256) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559197) (lf 6641611579735509680158) (lf 12953559197) (lf 12953559197)) (node (lf 6510288981) (lf 9371954913417183887446) (lf 6510288981) (lf 6510288981))) (node (node (lf 5570224147) (lf 3178789) (lf 1044953870872805398) (lf 5570224147)) (node (lf 130303739076749) (lf 107215269527616) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027664485213765386246) (lf 1008911876090232872) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1810589) (lf 108856349032475) (lf 1810589) (lf 1810589))) (node (node (lf 6715326495144419672198) (lf 3391829) (lf 6789194542823244169252) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 1008889885857480728) (lf 12148170899) (lf 12148170899)) (node (lf 130306155323595) (lf 9371756733043346669614) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443613413) (lf 630578716770140168) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 13221798021) (lf 7852433461) (lf 792710503452639244) (lf 13221798021)) (node (lf 999903581552459926) (lf 900805692213452828) (lf 1071986469256413292) (lf 999903581552459926)) (node (lf 31339638497305) (lf 7379508363183486566428) (lf 31339638497305) (lf 31339638497305)) (node (lf 134705007206549) (lf 7896107289032050409536) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 112711552835717) (lf 3195139) (lf 9076734911060837531662) (lf 112711552835717)) (node (lf 26940786663461) (lf 1008913530458210348) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341871) (lf 7379562407478526738462) (lf 8523341871) (lf 8523341871)) (node (lf 123709622493385) (lf 127553751810056) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 83418980840616371656237074) (lf 3506477) (lf 828753594659684384) (lf 83418980840616371656237074)) (node (lf 91277957943850287122169894) (lf 112163273179212) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933166964745) (lf 117655261069352) (lf 48933166964745) (lf 48933166964745)) (node (lf 1826975) (lf 936838892849070116) (lf 1826975) (lf 1826975))) (node (node (lf 18143619751945) (lf 3473755) (lf 9076734923155465437220) (lf 18143619751945)) (node (lf 93091568007182266614972436) (lf 7379508360984463310872) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14027415751) (lf 9371846805035894243374) (lf 14027415751) (lf 14027415751)) (node (lf 16577847527) (lf 7969660047360073564168) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 13355786375) (lf 140204310323383) (lf 7969786150348663422988) (lf 13355786375)) (node (lf 4362346525) (lf 107212987236382) (lf 4362346525) (lf 4362346525)) (node (lf 516157) (lf 9371810766343270563868) (lf 516157) (lf 516157)) (node (lf 103367511405016791359471638) (lf 9371954901322555981888) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 96217938911367) (lf 3358987) (lf 7231862348601457147924) (lf 96217938911367)) (node (lf 3154468875) (lf 1144009973803499566) (lf 3154468875) (lf 3154468875)) (node (lf 106115691389105) (lf 7896161313535881281566) (lf 106115691389105) (lf 106115691389105)) (node (lf 1007711) (lf 698139315632504846) (lf 1007711) (lf 1007711))) (node (node (lf 117110136348821) (lf 3506487) (lf 1098975073886666784) (lf 117110136348821)) (node (lf 131404458745999) (lf 123152819290179) (lf 131404458745999) (lf 131404458745999)) (node (lf 119311039013061) (lf 819749697698054188) (lf 119311039013061) (lf 119311039013061)) (node (lf 123709958095064) (lf 936845487771353136) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 119307280507029) (lf 3482023) (lf 1044936280431329328) (lf 119307280507029)) (node (lf 9002857884217955877012) (lf 7822320290746845429784) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978771065127054) (lf 819754095744565300) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943819) (lf 936823494652723208) (lf 16040943819) (lf 16040943819))))) (node (node (node (node (lf 1335431) (lf 140203773485231) (lf 7969876220142187741192) (lf 1335431)) (node (lf 1269907) (lf 819744752580083736) (lf 7969885260326791331908) (lf 1269907)) (node (lf 101717107859607) (lf 6641539521041959993372) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150867) (lf 9371954894725486215220) (lf 14430150867) (lf 14430150867))) (node (node (lf 110511187370117) (lf 1007731) (lf 828740400520101902) (lf 110511187370117)) (node (lf 88255274378863047984037892) (lf 107212987826206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 783713199668396062) (lf 1466523) (lf 1466523)) (node (lf 9076798002144061472918) (lf 963882477960216652) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 5436219405) (lf 3375389) (lf 7674584207470803320854) (lf 5436219405)) (node (lf 97318390292621) (lf 900827140743299136) (lf 97318390292621) (lf 97318390292621)) (node (lf 97926090784102505085681668) (lf 95665028186152) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 792718756635082774) (lf 6241820749) (lf 6241820749))) (node (node (lf 118207768879251) (lf 3260743) (lf 1071975465952673824) (lf 118207768879251)) (node (lf 7583834161) (lf 7379409281792660979736) (lf 7583834161) (lf 7583834161)) (node (lf 1679437) (lf 954857686519414828) (lf 1679437) (lf 1679437)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850)))) (node (node (node (lf 2483200005) (lf 7852679219) (lf 6051171644292049518604) (lf 2483200005)) (node (lf 1302559) (lf 711654507528044572) (lf 1062977068696698950) (lf 1302559)) (node (lf 31339772813353) (lf 7084324429206577840156) (lf 31339772813353) (lf 31339772813353)) (node (lf 134704738771155) (lf 918834387058524214) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 5167489035) (lf 1040497) (lf 6494001589552452780046) (lf 5167489035)) (node (lf 88859811120685952419553314) (lf 13087146024) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548469) (lf 7084360459103108497438) (lf 1548469) (lf 1548469)) (node (lf 5973385241) (lf 698136016694919176) (lf 5973385241) (lf 5973385241))) (node (node (lf 14161191059) (lf 3326245) (lf 747687700647411744) (lf 14161191059)) (node (lf 8707709976289488486540) (lf 918844280247222339) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430052551) (lf 963880277192015912) (lf 14430052551) (lf 14430052551)) (node (lf 6510338079) (lf 118753161642011) (lf 6510338079) (lf 6510338079))) (node (node (lf 7896026205551489900678) (lf 3539285) (lf 7674674287159932289060) (lf 7896026205551489900678)) (node (lf 8929043885775664726162) (lf 7527046284777389129752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871693) (lf 8264961095818015064110) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443547813) (lf 7969624018563054534664) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 1543577607) (lf 16443547861) (lf 127552744325132) (lf 1543577607)) (node (lf 2214846493) (lf 954870333855924252) (lf 9076897092324469669996) (lf 2214846493)) (node (lf 4362543129) (lf 7084369465202851627036) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406036) (lf 7822338327135587500096) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 918828891447050372) (lf 3318163) (lf 9076861011850404134926) (lf 918828891447050372)) (node (lf 26940786663433) (lf 1144008874291871788) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575583) (lf 8265006123018195828766) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627905638600) (lf 698136016963354636) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 99516071190675) (lf 3506479) (lf 127554489204768) (lf 99516071190675)) (node (lf 97318524510375) (lf 963886874261880899) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933703852041) (lf 139646433361960) (lf 48933703852041) (lf 48933703852041)) (node (lf 6510338129) (lf 792724804284579878) (lf 6510338129) (lf 6510338129))) (node (node (lf 48929945329673) (lf 3408225) (lf 6789194543922755797030) (lf 48929945329673)) (node (lf 134702591025331) (lf 7379517368183718068248) (lf 134702591025331) (lf 134702591025331)) (node (lf 16040730823) (lf 9371864819434403758126) (lf 16040730823) (lf 16040730823)) (node (lf 16577781927) (lf 675614713043927048) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 11208417415) (lf 1144050111280365750) (lf 1044942875085275148) (lf 11208417415)) (node (lf 6509830169) (lf 810734798842003486) (lf 6509830169) (lf 6509830169)) (node (lf 1007677) (lf 900805694897848348) (lf 1007677) (lf 1007677)) (node (lf 119311441748119) (lf 8265060189303468556360) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 783713206178758790) (lf 3457297) (lf 1044936278552281108) (lf 783713206178758790)) (node (lf 15772000427) (lf 963869282075697204) (lf 15772000427) (lf 15772000427)) (node (lf 106115624304824) (lf 8265105202209998159902) (lf 106115624304824) (lf 106115624304824)) (node (lf 104576584825608356753915930) (lf 792718756098211854) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7822230218758660702340) (lf 3473723) (lf 127555697311776) (lf 7822230218758660702340)) (node (lf 8781505959233624260750) (lf 1144037459110920259) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119310502109321) (lf 7896071249239915102252) (lf 119310502109321) (lf 119310502109321)) (node (lf 843843) (lf 1107982275759226928) (lf 843843) (lf 843843))) (node (node (lf 101715094446217) (lf 3375481) (lf 1044943977012838448) (lf 101715094446217)) (node (lf 31339772698647) (lf 9371846792941266337816) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 7896071253637961613364) (lf 5436448841) (lf 5436448841)) (node (lf 59930564993069) (lf 6789140484234552836104) (lf 59930564993069) (lf 59930564993069))))) (node (node (node (node (lf 1597579) (lf 16040911023) (lf 1044943974328483848) (lf 1597579)) (node (lf 85835946946058649289785356) (lf 900803493190197272) (lf 1044949475913236548) (lf 85835946946058649289785356)) (node (lf 135801968418967) (lf 7526983236581629083676) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134419) (lf 7822284278442500816950) (lf 14430134419) (lf 14430134419))) (node (node (lf 900803497552822404) (lf 16376496316) (lf 127552878542862) (lf 900803497552822404)) (node (lf 125906229502117) (lf 94568939094056) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575925) (lf 963857187447570462) (lf 4362575925) (lf 4362575925)) (node (lf 48934106603593) (lf 1144026463994773580) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 5436219425) (lf 3490077) (lf 6789194535126662774806) (lf 5436219425)) (node (lf 130303739125901) (lf 963875884313002048) (lf 130303739125901) (lf 130303739125901)) (node (lf 8412670172896167502018) (lf 98963563118632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305037) (lf 91269867290656) (lf 15101305037) (lf 15101305037))) (node (node (lf 100615582834823) (lf 3457353) (lf 134155988795424) (lf 100615582834823)) (node (lf 105564995961004) (lf 8264852997332330070040) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551661581) (lf 1008900882047959084) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693605) (lf 1098992668690514000) (lf 7315693605) (lf 7315693605)))) (node (node (node (lf 10000343173) (lf 16443662515) (lf 666609712812425228) (lf 10000343173)) (node (lf 86441664234464075638292494) (lf 783715955829489692) (lf 1062977069367787600) (lf 86441664234464075638292494)) (node (lf 35737953558553) (lf 8264916049926136627228) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470319253) (lf 9371900852629469298742) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 5167620109) (lf 8523751489) (lf 8707655914397899292686) (lf 5167620109)) (node (lf 100617059360903) (lf 810742501865848876) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 9371756724247253647390) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 738675560167014408) (lf 5973286937) (lf 5973286937))) (node (node (lf 1220629) (lf 3309863) (lf 891802890870751264) (lf 1220629)) (node (lf 26941189316623) (lf 109958679560259) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430036103) (lf 954875276826345512) (lf 14430036103) (lf 14430036103)) (node (lf 15101321431) (lf 135247849324571) (lf 15101321431) (lf 15101321431))) (node (node (lf 13745439023113) (lf 3473751) (lf 1044942876695887908) (lf 13745439023113)) (node (lf 29140480991253) (lf 774702706307989528) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306960629957) (lf 7527136368864564609070) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927719) (lf 7674485120582419595272) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 2617368583) (lf 2023543) (lf 7674584201973245181964) (lf 2617368583)) (node (lf 35736342749209) (lf 1008913529384468508) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 819740901605031964) (lf 106115288719513) (lf 106115288719513)) (node (lf 1761367) (lf 9371864829330008408128) (lf 1761367) (lf 1761367))) (node (node (lf 2080497675) (lf 3482023) (lf 747678904554356756) (lf 2080497675)) (node (lf 31338833158153) (lf 819750800632234030) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114325175) (lf 7822320294045380313118) (lf 17114325175) (lf 17114325175)) (node (lf 1008925627905540248) (lf 738675560435449868) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 86321931657349) (lf 3424565) (lf 828759092217905184) (lf 86321931657349)) (node (lf 97318524477583) (lf 116561319690324) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 783720900679024684) (lf 128106595147973) (lf 128106595147973)) (node (lf 53332287299617) (lf 972868789379727398) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 48932092911641) (lf 3514795) (lf 1044942876830105638) (lf 48932092911641)) (node (lf 101716973625493) (lf 9371765728147973521432) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040681671) (lf 8265105211006091182126) (lf 16040681671) (lf 16040681671)) (node (lf 128108541542600) (lf 1044917586049024008) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1122313) (lf 974965) (lf 1044953870201716748) (lf 1122313)) (node (lf 319523) (lf 864777994370547742) (lf 319523) (lf 319523)) (node (lf 417835) (lf 8265060165114212745244) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 8265096218100487585864) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 5435940877) (lf 3178773) (lf 1062977065341255700) (lf 5435940877)) (node (lf 1417261) (lf 1144013269854871604) (lf 1417261) (lf 1417261)) (node (lf 1597507) (lf 9371954882630858309662) (lf 1597507) (lf 1597507)) (node (lf 1810587) (lf 891797947900542990) (lf 1810587) (lf 1810587))) (node (node (lf 17044108140563) (lf 3375425) (lf 127556502716448) (lf 17044108140563)) (node (lf 3288719405) (lf 139651063988336) (lf 3288719405) (lf 3288719405)) (node (lf 128107132035209) (lf 7527172396562072010796) (lf 128107132035209) (lf 128107132035209)) (node (lf 1990885) (lf 891820486613844036) (lf 1990885) (lf 1990885))) (node (node (lf 828746454143238280) (lf 3416479) (lf 9076770958549554233392) (lf 828746454143238280)) (node (lf 65424633159703) (lf 7896161310237346398232) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510223433) (lf 7527172400960118521908) (lf 6510223433) (lf 6510223433)) (node (lf 110016382146554406048989228) (lf 1044926382142177288) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))))) (node (node (node (node (node (lf 1106053) (lf 15906480301) (lf 1044931879700398088) (lf 1106053)) (node (lf 972878684850651272) (lf 878287699444989976) (lf 1044942878038065208) (lf 972878684850651272)) (node (lf 93696104730989123407757334) (lf 963853890657894424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101206733) (lf 8265060178308352278580) (lf 15101206733) (lf 15101206733))) (node (node (lf 2751537157) (lf 7986683961) (lf 675618011578810382) (lf 2751537157)) (node (lf 1400995) (lf 918821190502998046) (lf 1400995) (lf 1400995)) (node (lf 1548467) (lf 9371900838335818137628) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 1008916275210747976) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 5436088335) (lf 3162391) (lf 828744798566613014) (lf 5436088335)) (node (lf 59926403915789) (lf 1008913531129298998) (lf 59926403915789) (lf 59926403915789)) (node (lf 1614019) (lf 900814488306286632) (lf 1614019) (lf 1614019)) (node (lf 1728667) (lf 698140415546802196) (lf 1728667) (lf 1728667))) (node (node (lf 47832447000599) (lf 3195205) (lf 1062958370958917664) (lf 47832447000599)) (node (lf 62126769446959) (lf 7895909108658213191704) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262138234951729288) (lf 9371846803936382615596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1892547) (lf 972885282054144068) (lf 1892547) (lf 1892547)))) (node (node (node (lf 872488965) (lf 62129856946225) (lf 9076734907762302648328) (lf 872488965)) (node (lf 103914386137229) (lf 1008889885857701912) (lf 1099005865581510724) (lf 103914386137229)) (node (lf 9076653869361651925158) (lf 9371657643955939688476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 7527172402059630149686) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 9597722763) (lf 8523800687) (lf 6789140487533087719438) (lf 9597722763)) (node (lf 1026919682161262724) (lf 105564055535656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094009373) (lf 7527046288075924013086) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 9371954912317672259668) (lf 5973401673) (lf 5973401673))) (node (node (lf 10035389090458612367368) (lf 3473695) (lf 9076680872263355498518) (lf 10035389090458612367368)) (node (lf 130304812916909) (lf 1008913531800387648) (lf 130304812916909) (lf 130304812916909)) (node (lf 1630279) (lf 1008906378532012072) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 107756703186971) (lf 14832803997) (lf 14832803997))) (node (node (lf 100615985488007) (lf 3539277) (lf 6494001601647080685604) (lf 100615985488007)) (node (lf 1466419) (lf 864774695634141208) (lf 1466419) (lf 1466419)) (node (lf 100344827939107644646129676) (lf 7822230230848925761582) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443580645) (lf 1108015261108060268) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 13221601413) (lf 2007157) (lf 7969669056758351577100) (lf 13221601413)) (node (lf 122606218043535) (lf 864776894858919964) (lf 1099005866923688024) (lf 122606218043535)) (node (lf 35737953542185) (lf 783712104586002460) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704738771093) (lf 1144014369366868022) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 112711552835723) (lf 7584096321) (lf 1044942875219492878) (lf 112711552835723)) (node (lf 1035923583015338118) (lf 963864884029186092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4228309023) (lf 8264961087021922041886) (lf 4228309023) (lf 4228309023)) (node (lf 123709622509769) (lf 891797947497889800) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 46732801187861) (lf 3391789) (lf 1098968476816801824) (lf 46732801187861)) (node (lf 61027123585063) (lf 1008918473160097859) (lf 61027123585063) (lf 61027123585063)) (node (lf 40136939708425) (lf 116555749425192) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587351) (lf 792723702625468452) (lf 17114587351) (lf 17114587351))) (node (node (lf 48930482233367) (lf 3359067) (lf 8707800041680603316260) (lf 48930482233367)) (node (lf 93089501971846011145191444) (lf 9371729699350954491928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117504253868195217548) (lf 9371810776238875213870) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577798375) (lf 666607513789169672) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 9597689991) (lf 140204310421719) (lf 7231916387398939181068) (lf 9597689991)) (node (lf 2214830105) (lf 1144000075715338268) (lf 2214830105) (lf 2214830105)) (node (lf 101717040857240) (lf 7896071240443822080028) (lf 101717040857240) (lf 101717040857240)) (node (lf 103367511432038939215151174) (lf 963875880890449984) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 96217938911371) (lf 3211529) (lf 127553281196052) (lf 96217938911371)) (node (lf 10920724719606218129416) (lf 1008913530592428078) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 4362543153) (lf 8265060166213724373022) (lf 4362543153) (lf 4362543153)) (node (lf 1007709) (lf 936833944040112140) (lf 1007709) (lf 1007709))) (node (node (lf 117110136316053) (lf 3408183) (lf 127555160375328) (lf 117110136316053)) (node (lf 96218744414351) (lf 1144031961552699459) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107668906183) (lf 810742498443296812) (lf 128107668906183) (lf 128107668906183)) (node (lf 123709890961617) (lf 882802294390292528) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 84628054252200188107194376) (lf 3285391) (lf 9076861025044543668262) (lf 84628054252200188107194376)) (node (lf 9002857885867424759972) (lf 8265006119719660945432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999913480043151502) (lf 1144009971320356910) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040960235) (lf 828737101985218568) (lf 16040960235) (lf 16040960235))))) (node (node (node (node (lf 1597573) (lf 110621361578709332567834670) (lf 7969822176946659196936) (lf 1597573)) (node (lf 221195) (lf 107212584583192) (lf 1108013064030961720) (lf 221195)) (node (lf 105015777091751) (lf 1143997876692451352) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 9371900851529957670964) (lf 1728595) (lf 1728595))) (node (node (lf 40134926082057) (lf 729145) (lf 738668406630514702) (lf 40134926082057)) (node (lf 55528894308389) (lf 1008913529518686238) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564843) (lf 1008892085954936860) (lf 1564843) (lf 1564843)) (node (lf 8191327264458147414166) (lf 954875278705459276) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 5435924489) (lf 3424537) (lf 1062931982679539734) (lf 5435924489)) (node (lf 90673421238059478307651596) (lf 1144014369366499382) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1613893) (lf 864786790262095912) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 936833944576983060) (lf 6510321749) (lf 6510321749))) (node (node (lf 84023517546408279848181766) (lf 3342661) (lf 1071971067906097184) (lf 84023517546408279848181766)) (node (lf 7583703085) (lf 6346391613663047041048) (lf 7583703085) (lf 7583703085)) (node (lf 15772262603) (lf 918828889500385324) (lf 15772262603) (lf 15772262603)) (node (lf 1925283) (lf 936857584546742342) (lf 1925283) (lf 1925283)))) (node (node (node (lf 1409392645) (lf 7584194641) (lf 1108013060809736200) (lf 1409392645)) (node (lf 990895282651873428) (lf 1144003925751349272) (lf 8707800060372300988486) (lf 990895282651873428)) (node (lf 9076653868811560468630) (lf 85769423487004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974708232082422267924) (lf 9371846809433940754486) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 13624270987) (lf 140204243140798) (lf 7969732108252646506510) (lf 13624270987)) (node (lf 30239724199943) (lf 117658683621416) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581245) (lf 8264925058224903012382) (lf 1581245) (lf 1581245)) (node (lf 53332287332377) (lf 1144031961552912470) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 82814444134824463330082835) (lf 3195173) (lf 9076770944255903072278) (lf 82814444134824463330082835)) (node (lf 6936768500368374268044) (lf 1144019869408149568) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12027736542807803314182) (lf 105560632983592) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1826911) (lf 108862053597216) (lf 1826911) (lf 1826911))) (node (node (lf 7895918115861830975622) (lf 3424597) (lf 7674638258362913259556) (lf 7895918115861830975622)) (node (lf 16308936883) (lf 83570400231448) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082829) (lf 7084369475098456277038) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676933) (lf 6493884492663606050824) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 7231862348606289805445) (lf 16443662549) (lf 828739301008474124) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 900827138327379996) (lf 1099008067020685420) (lf 999903581552459918)) (node (lf 3825639465) (lf 7527082315773431414812) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 8265042170506912530496) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 112711552966797) (lf 3219847) (lf 1044953870335934478) (lf 112711552966797)) (node (lf 31338833174565) (lf 94568939651116) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341855) (lf 7527136360068471586846) (lf 8523341855) (lf 8523341855)) (node (lf 123709622493337) (lf 1071941932593037320) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 83418980840614172431630340) (lf 3359023) (lf 891803990382395424) (lf 83418980840614172431630340)) (node (lf 91277957880799342247591950) (lf 1144026466477916236) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48933703852101) (lf 1144031961552699432) (lf 48933703852101) (lf 48933703852101)) (node (lf 17114587295) (lf 972867689868099620) (lf 17114587295) (lf 17114587295))) (node (node (lf 31338296188949) (lf 3539291) (lf 1044953871812329508) (lf 31338296188949)) (node (lf 93091568025198314593222676) (lf 7896017195049270280216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040730827) (lf 7822338317239982850094) (lf 16040730827) (lf 16040730827)) (node (lf 16040911047) (lf 1044916486537379848) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 10134610055) (lf 140204310192311) (lf 1044931879968833548) (lf 10134610055)) (node (lf 6509830173) (lf 774708756708950046) (lf 6509830173) (lf 6509830173)) (node (lf 499763) (lf 7527172387765978988572) (lf 499763) (lf 499763)) (node (lf 103367511432038389123694614) (lf 1144019866925006912) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 10671480967) (lf 3375377) (lf 7674584206371291693076) (lf 10671480967)) (node (lf 7181033515) (lf 864790088998453300) (lf 7181033515) (lf 7181033515)) (node (lf 106115557171377) (lf 8265096195010743402526) (lf 106115557171377) (lf 106115557171377)) (node (lf 680011) (lf 85221680873486) (lf 680011) (lf 680011))) (node (node (lf 6641530511650192507012) (lf 3522871) (lf 1107982273275625504) (lf 6641530511650192507012)) (node (lf 7010555477762724118670) (lf 123158389456992) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 7379562415175108132908) (lf 128107132035269) (lf 128107132035269)) (node (lf 123709958095056) (lf 972874286937866288) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 101715094462601) (lf 3539313) (lf 8781478938181588418608) (lf 101715094462601)) (node (lf 9002857885867424645268) (lf 7896107267041817853976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978770662473870) (lf 9371765743541136310324) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040943787) (lf 972852292208558088) (lf 16040943787) (lf 16040943787))))) (node (node (node (node (lf 1597575) (lf 16040943791) (lf 1044942874816839688) (lf 1597575)) (node (lf 1269899) (lf 864780748853870616) (lf 1044943978355015748) (lf 1269899)) (node (lf 135802102669479) (lf 6715326497336932417564) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309199059) (lf 1144013269855240244) (lf 16309199059) (lf 16309199059))) (node (node (lf 83572078723204) (lf 1007723) (lf 891790796242812942) (lf 83572078723204)) (node (lf 88255274414891845003001860) (lf 1144003926154002462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1400987) (lf 810734797835272222) (lf 1400987) (lf 1400987)) (node (lf 9076798001593970114710) (lf 9371909871923351961676) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 3288604681) (lf 3391773) (lf 9076536757075279380502) (lf 3288604681)) (node (lf 130304007577771) (lf 918839888039215168) (lf 130304007577771) (lf 130304007577771)) (node (lf 97926681079912863791333380) (lf 819754091852234792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241820701) (lf 936833944711200790) (lf 6241820701) (lf 6241820701))) (node (node (lf 87421443301511) (lf 3293511) (lf 1108004263508508704) (lf 87421443301511)) (node (lf 91882494649641645491191848) (lf 7526983234382605828120) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 42336231399437) (lf 9371900847131911159852) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876069) (lf 972891879123910736) (lf 1876069) (lf 1876069)))) (node (node (node (lf 4630683653) (lf 111830139851395719213236274) (lf 6493893502061884063756) (lf 4630683653)) (node (lf 18144022421519) (lf 878288799225069596) (lf 1108013064970485830) (lf 18144022421519)) (node (lf 31339772813337) (lf 7379472334386467536924) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307530389) (lf 9371864823832450269238) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 42333143932939) (lf 1040481) (lf 7231916388498450808846) (lf 42333143932939)) (node (lf 88859811084653856798556166) (lf 139648916504616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12684992669) (lf 7379508364282998194206) (lf 12684992669) (lf 12684992669)) (node (lf 6510288969) (lf 698139315229851656) (lf 6510288969) (lf 6510288969))) (node (node (lf 12013723795) (lf 3162407) (lf 792723697592205344) (lf 12013723795)) (node (lf 8707709974640019669132) (lf 918844288233209928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503794375) (lf 1008916274136809512) (lf 15503794375) (lf 15503794375)) (node (lf 8523604055) (lf 118757658394656) (lf 8523604055) (lf 8523604055))) (node (node (lf 7896026205551422750854) (lf 3359063) (lf 1044936279626022948) (lf 7896026205551422750854)) (node (lf 1482805) (lf 7822194189957278826520) (lf 1482805) (lf 1482805)) (node (lf 130306155323589) (lf 819750797209681966) (lf 130306155323589) (lf 130306155323589)) (node (lf 15369543845) (lf 9076428662987640897544) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 2617319431) (lf 16443547829) (lf 1062926485121400844) (lf 2617319431)) (node (lf 35736342749213) (lf 963856087936163868) (lf 35736342749213) (lf 35736342749213)) (node (lf 3825541145) (lf 7379517370382741323804) (lf 3825541145) (lf 3825541145)) (node (lf 9002984002601856041108) (lf 7896125303430559924288) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 918828892453707914) (lf 3326211) (lf 675621310113693716) (lf 918828892453707914)) (node (lf 31338833174537) (lf 1144008871808360492) (lf 31338833174537) (lf 31338833174537)) (node (lf 17114341567) (lf 864777997390446622) (lf 17114341567) (lf 17114341567)) (node (lf 8265118743802991411352) (lf 666609718919331852) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 117108257235091) (lf 3178801) (lf 1062940778772611104) (lf 117108257235091)) (node (lf 97318524510351) (lf 1008922875703066708) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101460473106039095364) (lf 7084333445201925619756) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 6510338081) (lf 828753601303609382) (lf 6510338081) (lf 6510338081))) (node (node (lf 48932092846101) (lf 3440993) (lf 1044931881713664038) (lf 48932092846101)) (node (lf 99517816152213) (lf 7896026202248525037592) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027382927) (lf 8265096203806836424750) (lf 14027382927) (lf 14027382927)) (node (lf 15503777959) (lf 6789077433839769534472) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 13355901063) (lf 1144050111280234678) (lf 7674737324360576057356) (lf 13355901063)) (node (lf 53330676293657) (lf 819744752982736926) (lf 53330676293657) (lf 53330676293657)) (node (lf 516147) (lf 9371846795140289593372) (lf 516147) (lf 516147)) (node (lf 122610110881991) (lf 918844282663174216) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 1006739465) (lf 3490065) (lf 1044942875622146068) (lf 1006739465)) (node (lf 11745452171) (lf 1008905283517022260) (lf 11745452171) (lf 11745452171)) (node (lf 106115624304816) (lf 963857189192777758) (lf 106115624304816) (lf 106115624304816)) (node (lf 1827037) (lf 828747553117241358) (lf 1827037) (lf 1827037))) (node (node (lf 7822230220957683957892) (lf 3506491) (lf 1107986671322202144) (lf 7822230220957683957892)) (node (lf 1450033) (lf 1144037463741677664) (lf 1450033) (lf 1450033)) (node (lf 128106595131529) (lf 8265006130714777223212) (lf 128106595131529) (lf 128106595131529)) (node (lf 106994141370981130044981282) (lf 936849887965347896) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 119307280490633) (lf 3449251) (lf 7969930285327948841008) (lf 119307280490633)) (node (lf 65424767508519) (lf 8265060162915189489688) (lf 65424767508519) (lf 65424767508519)) (node (lf 62128917192781) (lf 8265006135112823734324) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722662957) (lf 7674584199774221926408) (lf 62129722662957) (lf 62129722662957))))) (node (node (node (node (lf 1335443) (lf 17114718383) (lf 8707754990291166740488) (lf 1335443)) (node (lf 85837127537679366701088780) (lf 900827138058944536) (lf 8707800059272789360708) (lf 85837127537679366701088780)) (node (lf 135802505322663) (lf 7822131141761518780444) (lf 135802505322663) (lf 135802505322663)) (node (lf 8929188018558074372242) (lf 7896071254737473241142) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 109961364447366) (lf 16376365244) (lf 1071934784021987342) (lf 109961364447366)) (node (lf 125905692565637) (lf 107213926793256) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575917) (lf 1008893184392364062) (lf 4362575917) (lf 4362575917)) (node (lf 5973401685) (lf 8265105231896812109908) (lf 5973401685) (lf 5973401685))) (node (node (lf 10035244966473235529736) (lf 3522845) (lf 9076590800270807924758) (lf 10035244966473235529736)) (node (lf 103915728511141) (lf 963875879145463872) (lf 103915728511141) (lf 103915728511141)) (node (lf 7822338331541218279556) (lf 1144013269854748712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843421) (lf 96760244731931) (lf 1843421) (lf 1843421))) (node (node (lf 118207768879239) (lf 3375437) (lf 135255500439584) (lf 118207768879239)) (node (lf 11879694508) (lf 711652311524687896) (lf 11879694508) (lf 11879694508)) (node (lf 100344827939109294114947140) (lf 9371954890327439704108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564549) (lf 1107999867945271376) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 11074084997) (lf 16577880275) (lf 6493920523659648335884) (lf 11074084997)) (node (lf 86441664369572614550798358) (lf 810733699330375708) (lf 1099005866386817104) (lf 86441664369572614550798358)) (node (lf 4362543159) (lf 774704905331245084) (lf 4362543159) (lf 4362543159)) (node (lf 134705007239381) (lf 963870383332311094) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 5167751181) (lf 8523620417) (lf 8781442890692871716878) (lf 5167751181)) (node (lf 127005875364007) (lf 819749701120606252) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592311) (lf 7084369466302363254814) (lf 4362592311) (lf 4362592311)) (node (lf 103971162662587912732344344) (lf 747682759421771784) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 29139004465171) (lf 3326247) (lf 936838887815544864) (lf 29139004465171)) (node (lf 61026184060967) (lf 109964249923656) (lf 61026184060967) (lf 61026184060967)) (node (lf 8486466154191170060422) (lf 1008918473160097832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843423) (lf 135250333057056) (lf 1843423) (lf 1843423))) (node (node (lf 31337759301653) (lf 3490135) (lf 7674737337554715590692) (lf 31337759301653)) (node (lf 33538930286629) (lf 7084333434206809341976) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 7822284274044454305838) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798663) (lf 7969633025762309292040) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 4764852231) (lf 8523800663) (lf 9076536751577721241612) (lf 4764852231)) (node (lf 53328528793625) (lf 89620667564060) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703129) (lf 9371765730346996776988) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426915254343) (lf 7896161332227578953792) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 3154239499) (lf 3514795) (lf 792714901499150356) (lf 3154239499)) (node (lf 31339370061833) (lf 864786796906020910) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819226783) (lf 8265042151815214858270) (lf 12819226783) (lf 12819226783)) (node (lf 1008925627771322520) (lf 747682759690207244) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 99516339658901) (lf 3473717) (lf 882802288551657504) (lf 99516339658901)) (node (lf 131403519221927) (lf 1144030864524427348) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 7084360466799689891884) (lf 110514274869385) (lf 110514274869385)) (node (lf 6510288929) (lf 127554490163238) (lf 6510288929) (lf 6510288929))) (node (node (lf 48932092846089) (lf 3162467) (lf 1044943976341749798) (lf 48932092846089)) (node (lf 134702591025317) (lf 7379562404179991855128) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040681615) (lf 963865985285799982) (lf 16040681615) (lf 16040681615)) (node (lf 128108541542600) (lf 9076473698983914684424) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 1677795335) (lf 7986913369) (lf 9002983962463372509196) (lf 1677795335)) (node (lf 352291) (lf 878307491057238046) (lf 352291) (lf 352291)) (node (lf 417819) (lf 918820093407363100) (lf 417819) (lf 417819)) (node (lf 119311441649815) (lf 954873079682203720) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 2214715401) (lf 3195157) (lf 1108013061615042580) (lf 2214715401)) (node (lf 59926403964965) (lf 864791188510081078) (lf 59926403964965) (lf 59926403964965)) (node (lf 565315) (lf 1144001175227334686) (lf 565315) (lf 565315)) (node (lf 1827027) (lf 936833944174329870) (lf 1827027) (lf 1827027))) (node (node (lf 30238247673875) (lf 3408193) (lf 1107993268392067104) (lf 30238247673875)) (node (lf 62125695688749) (lf 5829873772398985314328) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107668906121) (lf 7822320301741961707564) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876163) (lf 936856480001851419) (lf 1876163) (lf 1876163))) (node (node (lf 972861642219094152) (lf 3383707) (lf 1062977067220303920) (lf 972861642219094152)) (node (lf 93694038668630720082395158) (lf 8265096191712208519192) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7583965257) (lf 7822320306140008218676) (lf 7583965257) (lf 7583965257)) (node (lf 15906726093) (lf 6789194527430081380360) (lf 15906726093) (lf 15906726093)))))) (node (node (node (node (node (lf 1138821) (lf 1067481769849749676) (lf 9076590792574226530312) (lf 1138821)) (node (lf 237595) (lf 734173610880778264) (lf 1044943977549709368) (lf 237595)) (node (lf 101717107957927) (lf 9371909843336049639448) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206729) (lf 918833287546896436) (lf 15101206729) (lf 15101206729))) (node (node (lf 2751668233) (lf 958553) (lf 6051207674188580175886) (lf 2751668233)) (node (lf 1466531) (lf 963857187447791646) (lf 1466531) (lf 1466531)) (node (lf 1548459) (lf 8265105201110486532124) (lf 1548459) (lf 1548459)) (node (lf 135804653068487) (lf 9371954905720602493000) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 5436219407) (lf 3277079) (lf 891795194289324054) (lf 5436219407)) (node (lf 90671650296583557193433100) (lf 100066497790006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630403) (lf 918828887084204072) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 85222083526676) (lf 1663131) (lf 1663131))) (node (node (lf 47832447049751) (lf 3227973) (lf 1107994367903711264) (lf 47832447049751)) (node (lf 7583703087) (lf 8264843990133075312664) (lf 7583703087) (lf 7583703087)) (node (lf 8560262142083443769480) (lf 7822338316140471222316) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1892515) (lf 972885279906660420) (lf 1892515) (lf 1892515)))) (node (node (node (lf 1409359877) (lf 7584211025) (lf 1044953869933281288) (lf 1409359877)) (node (lf 121506572181645) (lf 1008913529116033048) (lf 1108013064836268100) (lf 121506572181645)) (node (lf 9076653869361651925142) (lf 774704900767809564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 7896107283534492270646) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 11476770955) (lf 115457101795695841518534718) (lf 7231862345302922264590) (lf 11476770955)) (node (lf 8412526040113556504708) (lf 107215269134376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 8264916051025648255006) (lf 12953559221) (lf 12953559221)) (node (lf 48934106505241) (lf 1144030862041284692) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 1543675923) (lf 3490079) (lf 1044949472826228758) (lf 1543675923)) (node (lf 130304007577741) (lf 105564055928896) (lf 130304007577741) (lf 130304007577741)) (node (lf 56630687899719) (lf 100063074762792) (lf 56630687899719) (lf 56630687899719)) (node (lf 1810637) (lf 107762541953056) (lf 1810637) (lf 1810637))) (node (node (lf 118208171532423) (lf 3244369) (lf 7674593222366639472676) (lf 118208171532423)) (node (lf 3691421747) (lf 900803493189976088) (lf 3691421747) (lf 3691421747)) (node (lf 100344827939109294114897932) (lf 8264952088618760306734) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241477) (lf 5460866824533992112136) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 11074183301) (lf 7852679221) (lf 738667307118886924) (lf 11074183301)) (node (lf 855771350710796430) (lf 878307490923020316) (lf 1108013066178445400) (lf 855771350710796430)) (node (lf 35737953542169) (lf 9371729701549977747484) (lf 35737953542169) (lf 35737953542169)) (node (lf 134705007206597) (lf 7527172407557188288576) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 95118293049477) (lf 3162371) (lf 1044943974731137038) (lf 95118293049477)) (node (lf 1035927981061849222) (lf 1008900885470511148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8523341879) (lf 819742001116659742) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509721) (lf 936833943771676680) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 83417800140907063963435012) (lf 3440941) (lf 1107975676205760544) (lf 83417800140907063963435012)) (node (lf 61026049777679) (lf 112161125695564) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933703852103) (lf 1144030862041055272) (lf 48933703852103) (lf 48933703852103)) (node (lf 14967038111) (lf 828752501791981604) (lf 14967038111) (lf 14967038111))) (node (node (lf 31337759301641) (lf 3391835) (lf 8781587017975575740452) (lf 31337759301641)) (node (lf 93091568025198314593337380) (lf 6715425574329711493144) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132620) (lf 7527172397661583638574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257863) (lf 6493920521460625080328) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 10134560903) (lf 140204310421687) (lf 7305703363693911605260) (lf 10134560903)) (node (lf 35736342732825) (lf 1144021518205829148) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565532897432) (lf 8265006121918684200988) (lf 105565532897432) (lf 105565532897432)) (node (lf 103366625961301253300994070) (lf 9371909865326282195008) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 10671480971) (lf 3293449) (lf 1062930883167911956) (lf 10671480971)) (node (lf 1400875) (lf 95668451278894) (lf 1400875) (lf 1400875)) (node (lf 4362477601) (lf 918821192918990878) (lf 4362477601) (lf 4362477601)) (node (lf 778323) (lf 127553751842828) (lf 778323) (lf 778323))) (node (node (lf 99516339626117) (lf 3424567) (lf 1062946276330831904) (lf 99516339626117)) (node (lf 131403384971407) (lf 123152819290147) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 9371756731943835041836) (lf 119310502125705) (lf 119310502125705)) (node (lf 1013431976714764496) (lf 891809493645049904) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 84122774184073) (lf 3309935) (lf 7674674293757002055728) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 864774698855563288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071971074081079438) (lf 7084369478396991160372) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906726091) (lf 882780298318970888) (lf 15906726091) (lf 15906726091))))) (node (node (node (node (lf 1138823) (lf 13503521126143666995246) (lf 1044936277746974728) (lf 1138823)) (node (lf 1286299) (lf 774708756306296856) (lf 9076861034940148318264) (lf 1286299)) (node (lf 105015777091735) (lf 711654505716105244) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 963869283820683316) (lf 5839167571) (lf 5839167571))) (node (node (lf 79791760605869319544422404) (lf 1693418338862694456) (lf 747675606019473422) (lf 79791760605869319544422404)) (node (lf 29140078338053) (lf 89620801781790) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564827) (lf 9371954881531346681884) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061571222) (lf 9371900864724097204300) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 3288604685) (lf 3473689) (lf 1107967979624333334) (lf 3288604685)) (node (lf 90673421238059478307602444) (lf 900825489529700416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 46734412161093) (lf 963865983540641832) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 127553751908372) (lf 6510321741) (lf 6510321741))) (node (node (lf 87421443301523) (lf 3162439) (lf 1107999865461932064) (lf 87421443301523)) (node (lf 4362477609) (lf 6420178589958019465240) (lf 4362477609) (lf 4362477609)) (node (lf 1925323) (lf 9371864818334892130348) (lf 1925323) (lf 1925323)) (node (lf 1990851) (lf 972886381565771846) (lf 1990851) (lf 1990851)))) (node (node (node (lf 2483134469) (lf 7584194609) (lf 9076861008551869251592) (lf 2483134469)) (node (lf 990895282651873420) (lf 1143997876692082712) (lf 9076734941847163109446) (lf 990895282651873420)) (node (lf 1515577) (lf 1144000075715117084) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400518164) (lf 7896125297933001785398) (lf 102762974726248130400518164) (lf 102762974726248130400518164))) (node (node (lf 7453250302387237781643) (lf 140203706269886) (lf 1044925283033186318) (lf 7453250302387237781643)) (node (lf 56628540203047) (lf 123158389325864) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685058221) (lf 783713204097630238) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 1144037459111051360) (lf 5973385289) (lf 5973385289))) (node (node (lf 10134659219) (lf 3260709) (lf 1108013061749260310) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 1144019866924638272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 98531217821732469624815622) (lf 1144019866924613672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338135) (lf 108859906113568) (lf 6510338135) (lf 6510338135))) (node (node (lf 7896026205551489900690) (lf 3473749) (lf 1044931881579446308) (lf 7896026205551489900690)) (node (lf 12282388627) (lf 7084324427007554584600) (lf 12282388627) (lf 12282388627)) (node (lf 130305886871749) (lf 7379517380278345973806) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676901) (lf 6789032397843495747592) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 1105927) (lf 16443662517) (lf 882782497342226444) (lf 1105927)) (node (lf 8191210140077751713934) (lf 918820090991370268) (lf 1108015266275442796) (lf 8191210140077751713934)) (node (lf 3825639449) (lf 8264952078723155656732) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406084) (lf 900825486107148352) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 774704907278172292) (lf 3260675) (lf 1062977064938602510) (lf 774704907278172292)) (node (lf 22542605918217) (lf 94565516730412) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575607) (lf 7822284265248361283614) (lf 12953575607) (lf 12953575607)) (node (lf 119311307448473) (lf 1098963530357309448) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 83418980840616371656237060) (lf 3408175) (lf 936839987327189024) (lf 83418980840616371656237060)) (node (lf 91277957943850287122169870) (lf 1144026463994478659) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 123152819290152) (lf 44535120437257) (lf 44535120437257)) (node (lf 1843297) (lf 127554355945508) (lf 1843297) (lf 1843297))) (node (node (lf 48930482233365) (lf 3318163) (lf 1062977066414997540) (lf 48930482233365)) (node (lf 101716973740197) (lf 810731503327019032) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415695) (lf 8265060175009817395246) (lf 14027415695) (lf 14027415695)) (node (lf 16040911015) (lf 9002677715489687502856) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 11208351879) (lf 135805189939383) (lf 7674674273965792755724) (lf 11208351879)) (node (lf 53330676293661) (lf 783715955963707422) (lf 53330676293661) (lf 53330676293661)) (node (lf 499755) (lf 7822320292945868685340) (lf 499755) (lf 499755)) (node (lf 119311441748167) (lf 7822338331533634011208) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 11745222791) (lf 3408145) (lf 6789194534027151147028) (lf 11745222791)) (node (lf 11745468587) (lf 900818886352986164) (lf 11745468587) (lf 11745468587)) (node (lf 869299194305118384) (lf 954849989938020382) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1007699) (lf 738675560569667598) (lf 1007699) (lf 1007699))) (node (node (lf 7822122132367603810436) (lf 3359035) (lf 936849882931986464) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 1144037459110920227) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 7527136367765052981292) (lf 114912455598217) (lf 114912455598217)) (node (lf 123709958062288) (lf 127555161251888) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 119307280507017) (lf 3539315) (lf 9076626843361478115376) (lf 119307280507017)) (node (lf 1499191) (lf 8265042148516679974936) (lf 1499191) (lf 1499191)) (node (lf 1712209) (lf 7379562419573154644020) (lf 1712209) (lf 1712209)) (node (lf 1071986469458493610) (lf 127552475889672) (lf 1071986469458493610) (lf 1071986469458493610))))) (node (node (node (node (lf 1204363) (lf 17114718439) (lf 8707745983091911983112) (lf 1204363)) (node (lf 1286173) (lf 864774695835664408) (lf 8707755023276515573828) (lf 1286173)) (node (lf 135802102669463) (lf 7084261378811794538524) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 7379562420672666271798) (lf 14295916691) (lf 14295916691))) (node (node (lf 900803497552822404) (lf 16443613373) (lf 936826793187606542) (lf 900803497552822404)) (node (lf 88255274414894044026257412) (lf 1144001175226966046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 855787295240175770) (lf 864777994169024542) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1777753) (lf 1008918474234003532) (lf 1777753) (lf 1777753))) (node (node (lf 5436088329) (lf 3440925) (lf 6494001593950499291158) (lf 5436088329)) (node (lf 95119232770189) (lf 918839882200670272) (lf 95119232770189) (lf 95119232770189)) (node (lf 97926681115941660810297348) (lf 864790088797028392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241755165) (lf 127553751924758) (lf 6241755165) (lf 6241755165))) (node (node (lf 100615985504407) (lf 3342663) (lf 129757942218784) (lf 100615985504407)) (node (lf 106114751783085) (lf 7822131139562495524888) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162629) (lf 8265105209906579554348) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852630117) (lf 127557308735568) (lf 7852630117) (lf 7852630117)))) (node (node (node (lf 4630814725) (lf 16577896691) (lf 7674485122781442850828) (lf 4630814725)) (node (lf 52229017165847) (lf 89620666974236) (lf 9076861042636729712710) (lf 52229017165847)) (node (lf 3825655861) (lf 7527046286976412385308) (lf 3825655861) (lf 3825655861)) (node (lf 134704470319301) (lf 8265096208204882935862) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 42334217674763) (lf 1040449) (lf 7674638246268285353998) (lf 42334217674763)) (node (lf 88859811120682653817520134) (lf 139646432993320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548461) (lf 8264952079822667284510) (lf 1548461) (lf 1548461)) (node (lf 53332287234073) (lf 698140414741495816) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 14161207443) (lf 3211559) (lf 828752495148040224) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 954873077803057219) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 127008023060679) (lf 109958679560232) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054815) (lf 118755510911008) (lf 6376054815) (lf 6376054815))) (node (node (lf 1253401) (lf 3408215) (lf 7674728330355460833316) (lf 1253401)) (node (lf 31339638579237) (lf 7895981166252251250712) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 9371765740242601426990) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892455) (lf 639585916024897544) (lf 1892455) (lf 1892455)))) (node (node (node (lf 4764803079) (lf 16443416757) (lf 1071933684510359564) (lf 4764803079)) (node (lf 53328528793629) (lf 1008895937198424092) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115288719541) (lf 7896026204447548293148) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 8265060184905422045248) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 918828892453707908) (lf 3350935) (lf 7969669061156398088212) (lf 918828892453707908)) (node (lf 31339370061861) (lf 1144021519279570988) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819292335) (lf 9371810767442782191646) (lf 12819292335) (lf 12819292335)) (node (lf 1008925627905638552) (lf 698140415009931276) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 99516339626131) (lf 3375413) (lf 1071947978161569824) (lf 99516339626131)) (node (lf 131403519221931) (lf 1008922871206674499) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135164195684672269221896) (lf 7379481350381815316524) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6510321697) (lf 882796796832153638) (lf 6510321697) (lf 6510321697))) (node (node (lf 31338296188937) (lf 3473761) (lf 9076590809066900946982) (lf 31338296188937)) (node (lf 134702322573461) (lf 8264961083723387158552) (lf 134702322573461) (lf 134702322573461)) (node (lf 16040845521) (lf 954858786031042606) (lf 16040845521) (lf 16040845521)) (node (lf 128108541542600) (lf 7674521149379438624776) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 13356032135) (lf 1112522164304265398) (lf 1044943974596919308) (lf 13356032135)) (node (lf 6510092321) (lf 819741998096760862) (lf 6510092321) (lf 6510092321)) (node (lf 516139) (lf 7822338307344378200092) (lf 516139) (lf 516139)) (node (lf 135804653084887) (lf 9371864833728054919240) (lf 135804653084887) (lf 135804653084887))) (node (node (lf 2214715405) (lf 3522833) (lf 1044943975133790228) (lf 2214715405)) (node (lf 15772016811) (lf 98963563241524) (lf 15772016811) (lf 15772016811)) (node (lf 106115624272048) (lf 9371909846634584522782) (lf 106115624272048) (lf 106115624272048)) (node (lf 1810643) (lf 882790748645785614) (lf 1810643) (lf 1810643))) (node (node (lf 7822230220957885309060) (lf 3522875) (lf 891820483057057824) (lf 7822230220957885309060)) (node (lf 26941189365801) (lf 139648916504688) (lf 26941189365801) (lf 26941189365801)) (node (lf 128107668971721) (lf 864785693971841068) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892581) (lf 127555698122808) (lf 1892581) (lf 1892581))) (node (node (lf 119309428007061) (lf 3187075) (lf 1044949474571059248) (lf 119309428007061)) (node (lf 65424767508503) (lf 918817894384107544) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223437) (lf 864790092018352180) (lf 6510223437) (lf 6510223437)) (node (lf 62129722466349) (lf 1044925282630533128) (lf 62129722466349) (lf 62129722466349))))) (node (node (node (node (lf 1597587) (lf 1144045712696983726) (lf 9076689871766028861448) (lf 1597587)) (node (lf 85837127663781805736280084) (lf 918817891968114712) (lf 9076734940747651481668) (lf 85837127663781805736280084)) (node (lf 135802505322647) (lf 7895918118056491204636) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981))) (node (node (lf 109961364447364) (lf 15839494332) (lf 1107963581577822222) (lf 109961364447364)) (node (lf 810742502000967812) (lf 95668450738216) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575901) (lf 86868935114782) (lf 4362575901) (lf 4362575901)) (node (lf 48934106603545) (lf 963886876006727764) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 10035389081661311385608) (lf 3359007) (lf 7674674279463350894614) (lf 10035389081661311385608)) (node (lf 97318390243469) (lf 1008911876090232867) (lf 97318390243469) (lf 97318390243469)) (node (lf 8412634141899923931268) (lf 864791188308672552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304989) (lf 96767425511456) (lf 15101304989) (lf 15101304989))) (node (node (lf 118209782161559) (lf 3391821) (lf 1108015258624950304) (lf 118209782161559)) (node (lf 105564995961004) (lf 9371657641756916432920) (lf 105564995961004) (lf 105564995961004)) (node (lf 100344237589254090412032012) (lf 1144008871808729132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852564517) (lf 127557845606488) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 13221568645) (lf 16577880243) (lf 7969660049559096819724) (lf 13221568645)) (node (lf 86441664369572614550798350) (lf 819744752848519196) (lf 1108013065641574480) (lf 86441664369572614550798350)) (node (lf 31339772715033) (lf 9371720694350722990108) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510599237781) (lf 9371909859828724056118) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 42334217805837) (lf 925793) (lf 9002803819577788989454) (lf 42334217805837)) (node (lf 127005338427527) (lf 864785697394393132) (lf 127005338427527) (lf 127005338427527)) (node (lf 4362592303) (lf 7379517371482252951582) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509781) (lf 792718755695558664) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 29139004497941) (lf 3424553) (lf 972867685371379744) (lf 29139004497941)) (node (lf 61026184060943) (lf 1144024264971190339) (lf 61026184060943) (lf 61026184060943)) (node (lf 1646665) (lf 112157702848552) (lf 1646665) (lf 1646665)) (node (lf 17114603743) (lf 135248185573408) (lf 17114603743) (lf 17114603743))) (node (node (lf 48929945346069) (lf 3539287) (lf 1044943976207532068) (lf 48929945346069)) (node (lf 31339638464533) (lf 7895990173451506008088) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 7896071250339426730030) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798631) (lf 1044913188002447368) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 2617434119) (lf 8523800631) (lf 8781397853597086302220) (lf 2617434119)) (node (lf 4362346527) (lf 85769423708188) (lf 4362346527) (lf 4362346527)) (node (lf 864792845495992472) (lf 7379562406379015110684) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 2080497671) (lf 3547567) (lf 828743699054985236) (lf 2080497671)) (node (lf 10920724719606218145828) (lf 864786790463569966) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 17114325167) (lf 900806794409476126) (lf 17114325167) (lf 17114325167)) (node (lf 778333) (lf 792718755963994124) (lf 778333) (lf 778333))) (node (node (lf 117108525703317) (lf 3506485) (lf 891809487940616224) (lf 117108525703317)) (node (lf 105015240155279) (lf 1144030862041055299) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013063) (lf 7379508371979579588652) (lf 119311039013063) (lf 119311039013063)) (node (lf 6510223393) (lf 1071947981182058534) (lf 6510223393) (lf 6510223393))) (node (node (lf 84628054252200188107210772) (lf 3309923) (lf 1044949473899970598) (lf 84628054252200188107210772)) (node (lf 134702591025301) (lf 7527136356769936703512) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040648847) (lf 9371909855430677545006) (lf 16040648847) (lf 16040648847)) (node (lf 15638249672) (lf 738665108095631368) (lf 15638249672) (lf 15638249672)))) (node (node (node (lf 2751537159) (lf 7986913337) (lf 1108013061078171660) (lf 2751537159)) (node (lf 417827) (lf 900809546275553310) (lf 417827) (lf 417827)) (node (lf 1007667) (lf 9371864809538799108124) (lf 1007667) (lf 1007667)) (node (lf 135804250415255) (lf 9371900862525073948744) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 3288457225) (lf 3227925) (lf 9076861015148939018260) (lf 3288457225)) (node (lf 26941055082509) (lf 900819985864613942) (lf 26941055082509) (lf 26941055082509)) (node (lf 581699) (lf 783720896249823272) (lf 581699) (lf 581699)) (node (lf 1827019) (lf 972862741193359374) (lf 1827019) (lf 1827019))) (node (node (lf 17044108140551) (lf 3506497) (lf 936857579513495584) (lf 17044108140551)) (node (lf 3288719401) (lf 6346382606463792283672) (lf 3288719401) (lf 3288719401)) (node (lf 8560262142083443769540) (lf 7896107278036934131756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876131) (lf 936856485035114564) (lf 1876131) (lf 1876131))) (node (node (lf 972878684850667668) (lf 3506559) (lf 1071984266475061296) (lf 972878684850667668)) (node (lf 93696104730989123407855654) (lf 954846691403137048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7584096337) (lf 8265042163909842763828) (lf 7584096337) (lf 7584096337)) (node (lf 15906726061) (lf 7231916385199915925512) (lf 15906726061) (lf 15906726061)))))))
set_option maxRecDepth 524288 in
private def p38510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ca149c279005e0c141495037825e05ca81ad03520d240dc08790b6a737029407953998e861c229cbc0a501a54e5694d8497107e0eca43cc83710b121d643a878310f14e4e26984f4a52308449488708a7234e44604826117394e4612c827319f14c2e98582651712094c5ce45a789a2169a9c7c6f50df2178a5cdc5050e321c6c291424b8e96092a3b8d30917351dbe3b886f50edd25de240898112ed259e4fa896697374e3c5c3825317354e3e12c826518414e369c6938f04ee09845c8538fa71a2e6c12f8be4a71b0964139827119a54e2e197833705e20342965c4dd259508be107822ea60f4c1c9c4c27704e609b45c05387a70e09c412f826b16f94e1e9c38b8104a62e429c3c25904ca305a834c10301ee41a29c2c0a501a14e0e10a820f01a14e0630a8842a6ff17743845035820a044408d9034a6fb0a141788020a6f73b3c43e8ec8a6f3134427753778432321a9bac0130f254dce3e0852d89fe14b29b8c4ff00c614ba9b7c3a9092d4db60828fbea6d701240b7536985061f3c3c95367a4de238a9b2c1370ce618729b1c4890e114d862ba87d6a6bf1f3c03482c4a6bb01949914fb5822604647da492d925a4d6e4fc88e492ab27dc4aa5359931e27dc471535785de0db29aac0650bc926b64fa89aca6a7320c1298ceea6a3207407985e4a69f14142b9934d807e14829a5c793107a1c229a4c5710fad4d1e646825319f14d163e187d8a687110c2298e16a68309e49588296a67f13f428a533d93ee263a99dd16522a60b2c8a053398df61c1c2e2533784f20a4a99ac067012d4cce0848117022a41a2998c06500d61792782cf051d6e06e475a4f0583960704782532f8f861f5a996c0770bc94cae2c585c4a6530c5424b53278e7a1da2992c8390e114c8e17780ab01e54c86990811301f2425a990d031020e414298fc8571139035e3a684e1115d035606a800701ad4c762fb8261024149d626c9274a6371d1443688aca6330824262818104794c5e429884d0f254c56108824aa627135439f88ad0f9612b438e889f0fca05da371c73f2621169e177839706e116862d086e30b4d4c4626a88aea61f19a4986c8d912454c2e5c4825918454c26139826d04c22df2983d307170e09ac5f2530784ca09c463352f38e4e227a966c58f0e922044457848d0fdd05de44e889f106e1eac3c9417182e200240bb44f9850200f43d983dd054913de27c848309ed027e04f800501394a8e033809ca403012428e48cd8006233446545ad815216b4069514d872e4a8a486c9f5121942568fc91eb110a4802847c4df116142163d3851a974f1ea43ed408180aa015c028804f0212042c040909522be45341ad92fd23050206084810d00a6014404091090baa4212040c10b0212043402a8051009e02048b09097229e0d6c97e918a8103042c084810d00fe01f4040805500ae014402792cd211e2e9c2ea92fd2135104e1418412974f0a0c3ea835b213615845d392f28827104c1634ba7974e0b1a982c4db11554c0e32286d6920724c40a388d391a6240a980c5610fbd4bfe33d853c8c8f18dc3238708a5fb0a0c3e482c4a5f702ac1b280f2a5f31e943ec52f7906e105c43b52f58762125a979c5070ac21f1c29e52f187521092977c12f03612e9e0cf8ba6a11f175484752ed8a0a0a040258020a5d7184c38452e98e421c22341c9f911f917462e585d10d061c22973cf030e114b963da804b0a3d4b8e4e7898aa5c327e449652df906e21da499c131092d235e46b8932815f0854057435386b20d4c24b49c393ca270a96ec71b0b1618142e2491f8baa174c1b8416382c6247a96dc7af100d0b2614182c8a5b304d40d552d7825e06aa96ac6090ed1497e38f925ea5a712d4116416393fa27420acc16902b200820aac15502c60082968c497107e21da116c72504594b3e21784f0a59b458484885d522bd4b2e3a5821101e2093295ac20f25694b263a4881d115d4b1e14187d505914b1625584f4a58712b427a52b3841e4aca960c9891203279448049e193e227824b0c8051b35237e46f8960a57f1c74259889ea57b27e44c252bb8faa0b1a95cc9d1136b27f44da52b791ea274a4a2c9fb128926f64ed89bc91b323644dc52ab841e4aaa95ac729256712ac11752b19316273c49852af8e4e1722930c72924c14ab64ad89f5122d4aae39584b9045d4aa63e287d68fc31ddc43947df8fbe1ddc3f052a78f9621ca952c25319c14a8e25484eea5431174931529f89220dca94ec0c9045d4a6e1428287092d4a661778332a52f12dc40288a0a52b07f41e88202a52712f493b48db91b623cc090491592fa23d64fd891491bb237447a5291826e092a947c3c912fa25664fd8958a51b14242858708a5171a74307862aa513183c334528787524a1617784af092d4a0e258815d24a94a0612f8cde91c323844da8668a4ff09c41358b82a4fb08bc11584b102e549ee25f84bd1b5d49e61a7847b080149de1d38400a4eb08440cb824aa4e71ec42905271925649be4fb893493bb038c84848c9919227743ba495193d625424a6c9fd129949b60978020a4d7084412652698c26194a933c97b24cb27f448f49ff93fe249e4ed8926a4c7129c2775261841e033492fc4b5045d497646e891aa4b7081c05c822124b3048492bc91513f623ba116c20f02be08b292ac20f0459) (ReplayFast.packedGroup 6 0x1f1416991ad05aa46cc3df84170cfe07c443b92df08ce06c4232883f09da04bc1f547bf8f8a0b4c8d682d523663d2c47387bf09da13ac125836306aa502a3dfc2d3235a0b548d98f4b0f7e11841d0835f27ea0e8aa05c497107e21cca448876a7eb1f1494287df107e1b2443b48e79e96102c208941d074613b424b83550497092c9cd47bf85aa46cc233846907520b4c8d68f4b082218e6a0e83a28833106402a8051234e42aca49948c8833106428ad05b021244f220cd40b237a18e420c91cb28ca469c3df827b27ea444c9ee91c1227a076404788e7139e24ec15b83f523661454a2d91c4a7eb1efc13d83fb056e24d44fb88e327e94f763e3850727b918e63e385071e96008c0158027236e43b43d3855b0a3e14842de85b10a7a18e49cc53dd8aca4f72a49c35b25f951a63c287870041502e02b8419239651948d394912226502c20c805728ca469c89e9429011e075c8d99373132a273c49d943707de51a2a48c4ff07f64fb4a1b9413a8262652a32d48d25fa0d6ca1ed0ab0ee703f489e44198f8a516420c46878b7e147a20cd1c50832469c02a8773237a27a48e08687287a44f48d981d90a2a023a343c5070f8a3d2c011802b27e246dc3d3855b0a7a147c340868728bf16f42d88708a87b27a4a1d47738832469c02a87c50ee64704a14913d03b2519404747738832469c02a94312852023c0db913d03ae072c0e091b321da444ca2f8772a5ff19fc0d8480f8c4a472220cc7c51e960a0c40791bd13d2470416282c728da105420c8421236e46cc88984fd00560774029808f11ca27e44c2943d291646b4259835293d3141c3e2856525fd203e14191c50f8a13fc02b82c5058e0fbc20a84212366444c0e3880f011e0004a1891c10cbe062c48389e51326509429791ad0f7203fc8e383692155203e19c805711d225e44cb89e9284a46b407f90ab06d2471c3f188250f72203aa12d425238e523e3dc852ca91b46b4a45c115227952263a288aea90f1f1c3ec548586aa0c5405582f8a9071f742b89472a9031e54a37547f8f3a47223dec0570f7951f6a2291c0a8f720ec24b441d8832107424b54798f8e15943eb54778f2a1f62a3ac6ff0ed951ce44091c0912f201c44b9328a8e31e8ca37c7c50fb151b63e3855b279551aea1d91b2a8c71f1c28385650a7a4f8c33d9462a81b50348e05469836e472c232913d039643b41ef946790f64722a32c02b0fb21e9c8db5463a39221ec8e5546193224dcaa2fc41727e6444aa2ec77b0fb1516e3e394598f461f62a2bc7e5100d515620a82c6a8a713f40158516a8a31f1ca27c565289b1e8c3eb542f8a0a50baa25c7a325df1f243ec47738cfe4bba28ac8e513f226143b9944b0ab646dc27e802b0a2e1454a018623288e187c2cd91c921da472c82d83df07f6010488981e9206d512e3e3944b239621f49f191c8a897511c9e591b6a893221c8e4544789fa511a3b9c05504f6239447389f9139e261449d82b70ee61efc8e587df0ab646dca23c02b0a2e500c311943d23920f7c87654459102472aa21c8f51241510617b8496a6b74d6c4c2543f8056500aa1ec02b0a2e500c30f91c90f4a21e2a1dc88d238150e611a913ca85f0124a17543784f61f0415b44138f92104aa1ac61f0c86145c8db543385060b1aa18c0230056009c87691b70c8614143d3942f8ae21482a16c1d7227950ae4ca9413056950a6474942792f2265c9b947bd89fe1ef432e852ea84b0d7497e542383f2027aa10c4e10e9a4c52a0fc005002a1ec43208520a83b0c8c1898496a837472431290eca69b4d3449e5419800a0044a0bc64507be05caa0ac87510ee1f2c3715413939e24eaa08c1b703f207cc8e090ed0cbe049c0c446798f12207a339c6790ce61c22a07c417239550360ec913ca81744f4a04c02721da04bc01591b70a0a4fc40118f4b022a03f48d690ab014a00841438285280e125c121835f2735501e19182252755501619e82b4a80713f43ce86210a2d4d364bc89970a591a4e283855d26991a4634886fd0d25500636186130d1d4ffe41b87b10f254ff69f693efa7de062a9fdc6dd0a661b5a9fcc7b10c824d3a939c50524e54fde029818b0002023a9fac08f27e7070489e53f18052009482d418989fe14bc0c493efa7ae264a9f6c7bd0cc614ba9f5c08f27d3273c473533583de4cd2215c7d100d614f2214c429091610aa9f3c039272d4f9602c823503114f8e3d287dca7c306c40048096a7bf1e3c3c193dd8cfa14f29edc009000a06aa9ecc18b12724f5e4f2890687db15f404f43e987da12141f453d58e324f4e39d8768a57701dc95d53d182be1c9432953cf8e7a1db29dbc609276d4b2626f92c8a79b15b49e5c7a70fad4f2637a93c789b622b29e2c039012a003c06953c38366437c0e99170836707440ee90e2835f06cc00881aea7833fbc8a082db22e54efe1408043053d4ef622a845117914eee2c585e4a77304bc0b653b78e321b2c3b440c3802e030c93e53b58ed615e43b6494993d625229d9c5eb0bc602b407953b185d20d3a9d7c7b5054d4eb631c8708a7570294067424d8912120c3a0824ca753039c01053a78822102c24b53a5a74a2f9c12f8b9c940f4e9c50a825f140d4e9e12c827114f14e9612c827119a94e8e26b8422a74304bc0d6539f8eee4e763bc881ea16f02f463d506989a6)) (q (ReplayFast.packedGroup 6 0x19de1ab849680f3470c03c807e86ab1e043ec4079a38a01e20a3c46507be512203ccff522264fcc4659113101e46f48d387c11fea21ec27f804f00f2470432f852f131e27dc4e0913d028e46dc8764147804e051a03cc8cb2226203c8de91a70f823fd443d804f286244f403c91cb0cc6051c876941928cd01e689e8ff5022a46b4084905b2862232c03c9113101e46f48d387c110f613fc027800500223d2c1aa865b0cee19c42978991132a27e44e789851276051c87687bf02de05cc11383d10e1223f423384eb283a162c9cb48fd84f60fbc205845705720ce41cc414789fe14bc4c989e5120e26444fc88fd024e06240c5825307de051c1da846486ab1f14407887b000a3d2c49a940706aa102c077839c86ab004c007846508ce21dc1e884eb0f12507424b835505f124d67a5893508164eac9cb872924aa13b42588468a39320dc438480f9fea203c036943c901f06dc8de88cb234e1f047fa887b09fe013c889880f2382197c297898f13ee270489e81fd236f51148e0875d0d7a221c30f91c90f4a0f7c43c480fa22606dc27f943103ee44f487681272852023c1698109235a416c40791cb0cc64fb41fd93ee901f07dc8768127227a06dc3e087c5236e24d432d86c30d8e1b240c487dd04c2203c73d49358f8a24d28dbcf4b08b6102c1d1480f8f4e1e9440791b69197232c7fa47738ee63fd249ad45d10ed21ee43d8934a36715f43ef46398cbe18e249ad1bd1fea51ac8d9804f126a01cc8d39431285a0b5420c4935a86246cc0279113126a232c8d34935838e24d295dc7a328ad1efe3df9434a52b23a44bc89970a5713fc29551c580da50f47fa463989fe0b5431c493585aa023c9b3809c919701bca1e46398f82471404ec3f3286d01fe8e1807f1fea02743e38569126a4f8c04f8099239206dc0f681f903e600fc01c9113238243b489e91b720b6232c96082e0825307d405ac03b012d027603f8ff5238646f427f887b252a0fb404e8095238215d40048023007646dc8768623016a104c09491a700c61f04297899113f2261431c8516816b01fc7fa91c310f64a5404a803b21da02742ba91b707da470488981bf01694a568e1807f1fea21ec0db81ed03f24aec04c857525294aee03f8ff5238621ec0f681f9036e00fc94ac0b5236d0f2e03183cb286d471e14192ba979b079c04d49e98ad21f7a49ad1b30f8e15a43ee87a5239224d444591c0926b47248d989e91269232e011803f280646da32cc03b0129195632a86f70cb10f2ea13893c8293184c39186508253196c32e940f036102d68e0807f1fea46f427f911300c2197c094827b0f8214bc4c889f9130a232c47e83cb012a008c01d803921da416c09386230006052405a85128797197c27f80610a5e263c4fb89c1132227e447e81f3282243b489e8127006a188c0a482570d7904a68de91c12226197c03091c300fe3fd427f91a702520a0c3e482c703e60fbc20a90ed2396049c9fe42e18062049c3118219029104a68de91c12226197c03091c300fe10bc27f91a705061f2416383ef082a472c34893ed1752264c170887d13ca25048e4890713d6062c4ae8129024e0f2c87683df179914862828520a38b504c2974bdb8e4a08aa4f3c7a528dd262e38186ff0d1521ee8d9887b0fbd25564c289f900c6518249ac87f239524164aa893491cf1f04031934c90f715f4a1d480d8f921fee2ba93ca849700d431181270a2e062c4c189f7120901fe8e1807f04961f1ca3b46878a0a0114343424b849650340db807f0f2a50b48d9913d021207040e5905b222643b409787bf008250bc0b991b707be51fa3dfc6430c8a51fc8db440f87be191442c424b80fe092ca4591ad28ca469c89e80fd021242ac82d840f238218e6a409444881f0b548d991bd00ae3d2c3df91cb11ce444c0f886390f86471c207846708ca13ac25388ab114a2f6c43d82ab23922f141e98355092d18e63ca9459290618e48e247bf8f2a1f14a3887dd238a15c431cc799236d092e8de805700fe1e54a46863927e2092c8d3913d01fa5024855911311ce51bc8e543d987b20f4424b424ba862470401591b70f92092ca4191ca8c73015c047851511d2469c4bc89972849145602b8419a852023a208c58b0bd1092e3e2805705060b1c1f78421284a444c4c789930cbe27dc4f288e3120e4fda03fc07f0a2902163f187fa80ff021403f946328f901fe20c808528da46dca3291a705a646b416a91b300fe01eca3889e9238a4704a23898b139e24ec4f3824b2879102e20584112839092e3e38f4b0c7213b4275824b06720d8c1aa91c7092e1eec3f18821081620fc40688a310e5092e9cd824b0e96177c3448417115e21d231cc9e90f8e09ec1d0833906be0d8c8e387bb28ba0ae41f7846108ce21dc31c86892529021620c9465234e0b4c8d682d523660214043807f227a03f485587bf239651cc8de91cb11ce444c7a581f12816119c23284ed09d6506c1aa849707a6519aa0dc4ff26e626444fc89851e961f7c1ce8571283a46dc1e983d12836145aa05d1bd2396239c8898f4b081f1024207941d28160d5424b84ed0745502e2078409283a0e72473c7c109fe09ec1fd866327da26544c989cf13ca24ec48382b9031a0ce4119939a8f7f01ec3e287bf11cd4fd641f849691cf1f643ef87a70b0118e67a586388f7f) (q (ReplayFast.packedGroup 6 0x1acc3ec87950f4614442cb914293eb30144fa85ff18052216a3f807928c215f4a52947f036e14fc03c913b26e6264c9eb89910f8213fc02d827b28c215d42b4857d110a07b40f990eb020a43648809449024e00d446680db031143ae888913921d6197c8a2c12727c92216a308079020a44dc4458885228a279c8a354a78f4a4d1289dd47f28c215a403c810522755296082913ea9470414899503380ce273c81954a18c46144a9e2c327278950be033942ea93f136c24b549da50e119aa4dc3270739526638e8898a92f10240d8549587be193aa17d42f0129524e4b88912a923134427949fb93f64232a47d33d26e552363a6926aa9171e7428b548986760ad2a42c4830859520e01f94818f4e147aa3fd47f0fbe42baa3fc7df28c151f62559254a8ef00d4a01547389b2091a1e5c3f307955126a24913aa8d70eac09c54678f864f8aa32c0690131518e3e291c8a8c301e40829140a7ef4fdc8da545d8f464cbaa2dc35d26bd51563a08248a89344fc32f9100a4e71934939544780d627daa22c7c30bcd50f62f387fb8f861feaa1dc74d049d50e601f8098a86f3d243844003a7ae000aa1ac74b049150c62cc933ea85f002492d5033a066423407d9046a85b1f3429e542ba8265022a14c05d28354ffe9ff9372a84f1eb428f54258dfa1c0c2f2541ba6e61f0419d93fea8331d0493554178e3e08aa819c105022240caa08c71b0ed9503e0338098a7ff265c49e82b4a7ef46bc16891a8a7c34c9c39e93eea7bb179c989c35d253b1f3c16246db8db21b6c38c93cea5271cf49dd527d8e961384935525b835a06c426c91ad8e9649aa876c25318e127f63ea853c93f7041408d90a293ef1f1c29e49f5a64e1cf49ee48978f56225a125c1bf04950626030818893e301b49f049ef841e49f24f5c4a524b5277e3e591ac93b71ee487642e1839e0b8231cc0630c71276628293f6939f00e404a49cd80ca0252465c1f7282d209641288ca939714149ff49c980c6524204ec063013906ce0eb81b2938f4c4c371421f840e087a11cc209047108fe104823e938b1ca494e429784f20a5a14ac2790529088610382208447081c111421b840e086a10ec2070439144627e85108a2713f4289451989fa14624c0c431252509061048240847b082411e423b841208ea15cc27b05710ac613d82b08a5f13fc29742b584f60ad2159c27b0565229e44888a68a6313fc298496d930225b2494c981125124764c0891c9223260448848f7930223da4d8c9db13b125e64ed89b091ab25e446a48e992f223a2468c9cf11a126564e78994934727ac4d1499b93d6266a4a0c9eb128123ce4f588f292b727d44ad493f93ea24fa47cc9fb11f1233e4fd88ce933f27ec4cf497193fa25c2096c9fd0259028e4fe80a292c727f44b149a793e2269a463c9f7118d20d64f788348eeb277c3ba46f3939a1bca4bac9c90de525ce4e586f292e3271437948f9938e1bca240c975090123ae4b98480919f25c4240412d91f204b2051c8eb0145000e4678002918f231c00148d191a2000a46ac8d500052f6e1078bdaa81b0174a47540b83ee50629eac6bf27a94f7e03a93de87db07e41f6540980c650da215c50708551ef62a587bca75f0a049d7535f85064d7a149c79b05254d962859364a6e7018c9b952018a0a48028a6c4d1229942162829084a5f701bc97d525f841e497a09cc21302710be614282f8858b0a0c16242c385060b0a114c20f045108ae107822a8463083c11842a785020a9a152c28105490a8614082a085470a0415142c185060b0228ec5050a39148e28285228a7b141c29e43b3850e0eca30ec50b0c390a7e140829e84930844124424f8422093a123c211048d147e282851e8a37141428d498f8e92263a344c7d10d11104e0398412a27b0a1489e540580de524a98dc4db26354b1e03b92c6a5cb141497252978e4e4a5a9fec05d00c642829fbc5b70a3d4fce309868aa7e3063c01052a383da4a8a19bc06905060d6c16243318662121c19b53ef8df217a29f6c6f527bb1be42f246878f5a1a1a9ecc3a1250a0e8a943c4d7250d246e48d848113b625d29e5c3b502e54eb603489e4927b25e449e5367880e125a9a6c58b0b8d472e3e587e50f2547164668990a3871c0c34a51c1850610543e982c2a37b162c2f142c785060b1c162840706a5030e39480c293cb0a0c4f249ab93f626aa8dbc91509d1416e27f905aa35b19e443846498c924eb28d3c27b068e0ad228bc4fd0a2d0ade13d82b6a27b1fa4a4251138966125a876c27b291e0d1ca1550ab804e074c04740e981d2008282dc65f0a5d3fd613d94049e9719944dcc6f3137227d44e449f9894e13d24f2c7d328a9270618d8496931f20748474985a6b6023a4b7c127037e062a05ac1f3016924d603a93dc8c6b18d438449078f8e1f5a344c50700ea1a2429e45eb8b161c222f3c5e70dfe17aa47ec53f0fbd232e18187990b3602123dfc0570376049c3df487b8b1619ca3dfc3fb0cc64f64a1b418d8f4e06323b9c73f0ed901e603c853f0fbe470a0c6c643285d051e4fe896f090101fe3d3934880f301fc03c8071215601ac3b9407980fe013c8e191bd09fe21ec03c806700d2019488991a721561f043df91b32382197c297899313ca241c89e8235038a06240c6812707de051c876480f89aa13d23dfd4392821) (ReplayFast.packedGroup 6 0x44c41df8189931a235c14a4003a492000c9018189031648dc48189cd23a24514011803f007600e491490ff2102150c31182ff270145169248189220207b4446920ea263188c28b510180ce0252843c2951a63523c49549cda49e00f40c480670006480c04c857b233e046c920490380ce000c9018fa51206474401e92c1241e0b44698490385960b5c92791e50826483a0c5c1892492000c901818b004600fc01e803b007248a48e890ff2102188c4e6890305ae027c0f6920e92070bfc9c0890301f2434a0c5c189139a503a0c4d087210200e40c4923700d6062a4fac03901310626898818921a6421c8408039249244044fa946523c927d632f80590072000c90187c1249e4f2c4c9899727ae24f44fa920f013e06dc0f9919f228a43fa9e5c65f0a5e4eb42a19253a48248a43d389d8a203493c869857b248204148cf4189a10e420401c91312492000c90180650132025429f81b72202479402f89cd246e197c3e0852f1322265c95e893d13ea483c0f990ff024e0624119939b06720ad416591d1249e13e42ba925328ee48a2880c065210e420401c8099220201944429251210e420401c80990a7e0294898924900063e94030865f0f7214bc4c892bd249e15d446987c92452474416287a1006e4cfc1b2859301a64e1425a832ea75b197c2a3852ea7031e8499b92b10a2d44064e69236a10f000c901810f233d34c692791e511a71f243d49433058a0a9494382a28a27493c170d301246d000e001908105c2434c07b919e84f31f242bd87da8007144c8f2806900720264001857b249d000e00182e10a26421c8f240038a2647940348003210200e40c5c9cd0131000e28991e5238e0fbc03488d321fe0b8486980a1005a34c42b189fd0132027c32d803f007a06dc0cf922923a244c427e827900b2049c001818a9a630b8486980fb2481144e49792492702234c87f924f1a62019c94e9229006a188c880857b0ad2490491b937313224af428b85130f2a1e842cc91d1210200f418f82a2a20334c403382e121a6026401c919f01ee4202698d24f125e49249c088d321fe44c49d6923700d61f1c2b4929d0a7a027c04c92290e86008c01e80390c461a3c8e890810c261e846989101059a483a9d6c8d321fe24bc92481bf024e4e0417090d30f82197c0c48235233d4b0603381ed012924be49792c091ab23544cb853088231d0c20853818a7e4b063ef924e91a7234c92481f5013e234c497924891a700ec4699131227f019c0f38094939b15a492748d3a33e05e434b803b05c2434c11a88d32482273491b86910cbe493c2bd9465013e47940f9920f08520fcca1a8cc2939b234c920803b00d6450a469c2e1020a434a341c06b0ad20262170c06505c248a494e924e85c301944e6853f11a6483c89f91e5258202540fc81ed249244c41708991249e15a491b87c120b50b86469920f00ca4b0404a81ed226207e492481f321fe467c4e6853f257a1a0c9c082e121014b0689f91e5139a14fc011803d0076474487f87a1249e15f42b49249246e188c4aa8516a27f501492751118e964c52469c8d322224744927803d139a15ec3d4924105460c7c8408111233d27364698065013e0264011803d007600e48e890ff21021e844e69101241e4446166924f280a4792880c1f925464924898919f0c460b849608516939b01944698099007a474404f924f280a4794166920f03f24924481c54d0a86444492048d380ca234c4819229007e15cc04c490391a62734011803d007600e48e890ff21021e84481892f8afa493a481c09f284606dc0f7920f233e44c41df8219024e240c14a48fb920224ba469c0652492440487f924f280a479494e9229006a188c4e6803d0072474484087a1275a027c0db88d3241e0efc14a892f120244fc0a748d38f42188c01a84fd04f64a8c898919f024e017c17088fb11a62404463893113124cdc05b8518a75b14fc2b4851712aa48da4e6c065013214fc4e6529d807e15d404c510180ca00ec04c853f139a48a42ba924e939b01944e6924f280a479404c85690af615f491b9249233e4a74a478983270243fc0f391310d22197c880842f08520fcc6915381806a188c28985170b261e849f3831f23a14a7692081112101450e2b18098a27f08648cf513b8c8a05ca89cc15d09621ca492a51118baa48da880c1f3241d43ae01b8517052a187c9e550a98f82018c19e93fea14300d4a5049fb8dea178a164c3690f9e0b22442c369253918fe26c84268c6b18fc31a4511a142144444290a88a23428428880790a4a179ca2d89faa0b7018482d50d988b613ba857c31b20671fa481948eb929223aa856c3a907c5429e3e982c4a14b0ec49c050a18a2251fc85293ad2142451c8a0857d110244fa852d47f214244dc8a0857d111a44fa850c10500f1423638087070bc9421e03493dca10719342915033814e0be24fac2d10139270e35c86a118091af63d193448a231444a3f86bd215a15f485746bd8a224234850947f00f21a5c3ad888521524ff444690a50d7a40cc843865f038a1dbc60146bd8f8214fc0db81ed03e6421c841865f0a5e264c4e186bd0c46429c2ba90ae910b51fc2b490ae8a2301e4a51947f28c215f403c94a5110a51fc29f807922764dcc4c892bd28c215d42b4857d285e041489c94491102451c3e2807913ea)))) (q (q (ReplayFast.packedGroup 6 0x12e444f556b8b16170aab4c4b90459559e4ad8946aabf25144ac955eaacb04ec31455638c1e1a7433455618e761db2aafc30d08f60f22aaec7ab28ad30663b6876f0e76191436c4b0f98322c3caadc8c119bd55664d6862aaaaf0aec9d1554f91a21dd286cc4cf21b13066587954d161e332c5418a7f1832271c66e4c19961e553c1368c18aa9f2c3c6658b0f2a52553667095459166337aa9bc45d09ed541627b84a92a1d2c3e12c950504be2f74aa295372a3a12d4727871f24aa04ec9308e4725a6392438986970d8e2c3c72589a90c1e553c315553784a6317a587cb13161e26d4aa695371c2d55564598e50aa6b1c7425b873f09b6227c45688af0ffe54d24d9c7ad0a41237e46f89b2aaa71c7444e55518e3e5432aa7d2d324aa39240ae884b1bdd552638f9548aa9b1a5c36386cd1c96392439b818710c24a22aa5c73f0ed5552692f9255008203040a88020aa8f07dc3b5554584c23932aa1c4c50e6e061c43082412a831004a9fc967124554f63d8851eaa771f3c161553980de0dc2940c8c1250154de25b871d1166227c72887ff09b61cfc45788ad2a6b1f2c0bb55338e7e1da2a98c617027154be16791d4aa5b24744d95527918231caa8ac333065a1ebc1525505aa2a541425495270e3a2274a6d95252a3a1b1ca9592a51c5a372c7448e8310ea31d41c3818710c24954a8781eb223954ae37184d50e7e22b43e592deaa4f43b4a93952989aa12a4a8784f4aa4f098474350ed84c243b2a87d2ab0e56543aa8ac8b32a295496254839729ed548e309868caa2b545445a8e84aa430aac1ff5515aa2a22cca8fc25318e5389e42f8e26aa3b1c74a86551b8e765466363876aaa2f01bc0105515aa0a5446a88871f0952495427b951383ee5432a88c71f0952543ca6f550d8e7a1daaa82c4a904b25434129826117062fbca8294deaa1f0c9c44f550d84b212a45f8880f11662fcaa85c95112d1542626784f4aa0f217c2005505864e1c7c44f55038e8249d2a80d32510b153fe144832ca9fb04fc10f54fb8dd2168aa7cc16b24a953de26884f4a9eb18cc38454f38e3e51f2a78c185080153be1d38146a9d31ceca7454eda3a21672a75c145044553a635f876aa9cf268c48c54e58f660a82a71c8f51215498e267845724c50a7e023829ea9c332a405f8c22a9bf1c7c95954dd8e3e08baa6dc4cf08b613ca98ec0bd01c60dec11f931d29b323cc49254d789ae4d9c1b954d580aa152c3e0808f26b214baa69c7a12891534601e82a2a99f511c2b4819f0135511e2b49446a27704bc0f58041227505d60208175041e089c384526d80da49b2a66c7c10569444e42c83a92225532e09883b2a8ef518424b42c980de0b22040c081011d24be4a7834e8007000ca3b85d9125d532639f88aca98f1f0c5d354c580560774a61c9852805522e312948a910b01bc44254c18f122162a5fc14712860c322dec0450b7a147aa5ec0270aa244c28cfc04305451ed63da919e925b24b414a47ef808e1fba875c7a121d552ee3a3926aa97320ec1d954b78f524d12a5ac9b70cc952a6022851ca8ff1ed40258522a8c31fb417c54318e924f1a939c1330c3949463c4877910b1493e1ad839ca407011c1f093fca33f012c290502f8b9619d633a866f0e11000e001924e91f723ec14a40518c864802001c003205e01449018115233d49263d09130a46f1e8499f93370b260bec9cb49d98f4e15b44ec52298096234a8f2c04924e5276602289d8a3a3268c4b950d38f3e5122840c7a729513fd63dd8ff48fdf1ea41ed82a48a5b0f04296458d8f424cfa296c79f0529144e3d0943080a3000c817805128fe4202191c58d0fdd0b861d4842680a3000c8178051004600a4a3091d080a324bc924805106464944001902f05c247943dd852d11c6023c29f9229246e1f1c2ea87db21a61ea41a391d10a260ad2296d2510f7624bc028832324de4cf415a834721a6175491b92290a590b86497924900a20c8c9288003205e501486988fd011e238c99e940d05c10146001902f00aa01448f2940521a523ee47d814ca95f188c9c052538f760ad2924c003205e52c492481d9233d4906a4788e28a27000c817802912764fa404785132453000c81792530a8a01149144939920224e2690c42907e63482907c71d113d24be49792409f4b1f1c2ad93e2925f000c8178117233d0c8e001902f1f4a24bc002924f295e420402191d1059e0b6416d91e52406483c3e482c709da0c8c1d154b38aee1f72a58c5770fbd52be001902f28ff04248cf492f925e51fc84054ad80e6234aa55c5610fb552a62ad851ea94b1f54162547f800640bc07a90d328fe493aa51c311092d51fe001902f1f4a51fc901940523ca0b3c16a91d1241e1ea415282a3063b0c7418883cf092e0d7c27583a0a8ff000c8178fa505a60b648f291d100de234a929c003205e14fc2a4854524a524be001902f125e474416791e505b2480ca3f924ea94311741d1547fa80a51de8698003205e03f48cf492f800640bc49791e505a6480c9279461863e2732497d24f0f524bba001c92f0005512601782ff266d50be01a83bf0529508e02f83f3056d503e4d68974a7fb1ecc15253e78752135c21353e58dea1a3a9eec7a90ad2241a9e5c7a9120d45160c98138a1ff00f403488d2939b1ea415149038c264e620c5c0370f42) (q (ReplayFast.packedGroup 6 0x1f0caef8489092a57dc19655f9abbe122424a832d1d961f0cafbc7af0fb157d643288acabe715ac2da95f18c82146aaf7c11902163b92af6c0570a5d4da63f29368a92b084c10786fb0e0a05bca4a816cabd71eb4a3447bd8f7a3dbaaf4c213042219f40d654b385320cb2a34c5b50a3d1ef63de8d3b27af5164aef534180ae0b6c9a0534985aa4d060ee808e9ee717144034f138ad21f6a69dc213042a51a23ded5df1dbe125424787bd1d7e34eca2c4e798c061f6a69dc7c30f920dbc9a04d15a8b21f0c2f14c378e0e1c043e187c70bc51ef63de95df186e46cc7b64c379eca00f401d8f09091212541968edf041e1bec38286970c46194468a8f692672166461b80b918ed345634b87a30e021c142bd87db0f8e1f147b38f730d16150c32e8e78932719443118d3a92df105c34547bf8f4652ca3ded5df0f463b7c025803f00923d0c75f8f090f7a25bc2b887d71e123afc10887b70f921f1c3e28f531ece3dcc02a87bf1e26264c32d8d1503e24f6c1f79409127626542985341842a084407a80f31de534567b98f531e123d0c244848f09263d8c1f18425077e0fd468a49938426123c2498211035a06d40f8842492df0124784803f1d7e008c7b681d3132625bc3e487c70f8a3d4c7b38f730cba53524c9c03f1d7e15b40868f6892df00fc75f93cd1eda3da42a982110b5a3c7a3dec7010e0a0b6c1678f631ea6279420987c928663dcc78983ef00a64d247b6868f0cc225bc9eb89930f7a3d9c2ad89f697672ecc1494c37841e30dc01d8f0904323c7a367c50d0a7e1b3c9a0933e986b30d405d8d7aa8cf52c47654d07841e30dc10c803d1a0e519c2be95d701f2044c4428efca8cf519c01e8d072bae22149905467807e00f401d9467041e30dc24486fb09261c141f586571ac205146c355e78bbe3e425d9c93127d20202367c20f186e1bec3828145027e361c5d986cf0ca1579610c8f38abc715b42f1491f892a123c7588ec50226247c76355e18cf6109aaefc48925cf1bec44f4f5fa5ce0cfc19d8f5ea5cf1c1c38086fb0e0a3bc419e92e6abbb085410880f2abb7084c10a82a305021df401055d9abb20b2c16c8ebcabb33d041698ebaabaf3d3c1658f5c8477060c11d531f8e4612cc98f528184ee4a02aeac3dd0541574e05f8220aba31eb43d5864e8fd71fac38455cf8e2253f2ae6d2ab008256820d3c1a3034e0082ae5c84f10aa1e4aae4c389010e0492ae3c4d90e8e06a498a55c58f061ddc42c55c38e2209b4adb55c18e8e066412455bf8e8e066498a55bd89b2069412355bb8e2256daadcc7b123ca1484064c0c904610c3e38186ff0d1d0c2e187846f0615470e3a191c30bd956de25280b904414a061368261182d27fe1368a4292f3486c8108545245516b694089ff12f216b412c8bdcab6b19c43844e858c1e1a7c31545ad93fe25e42d695ad04c63a12ad0c72b2b413a164608e84ab671d244564b0f893a0de458755b18e5612e444e556d8e5655b2ad7c72b250556b672688bf1c9d2f6e0af8bdaaaff12c4abf45ad92f2094c2d655a986ee2c3e174830c8b5b27fc58795a90e3e4f3c38f85ad0ec654322d6d2ab0e3e56840ad85ad0e3e083c38495a102a212e4116876b113a1b1c992861cab571c7c3b6558790da561aad4cc731182317aad3c4df115d569638f9282ab471c743b955a189724952acfc0b12aed4a9625c92a5255556464598e4eaa3f217c70b52a58b724bca4ffc4ad13fd43b626a958c9a6b0e9caa149ff93fe34d4a8f897893ff2c3c4bc89ff1a6a43b438f92552a2613dc38f925502ba04eca6f80b1045a0dd46c18d371cfa3804250884b051656044ae89492b22227a876c2611d0939ce3e982c29b03186c09c4d3593fe25e458792a521da12ac11682611b0239ec1c68e730e56495409d815d1bfe34d46c0559589a20e7269acd3505161284425958112ba564c4a495918fe20c3a739c0b1017a4ad473952a593fe4a94a95c4ad0e3a2274aa5959b0d8e54aa952cb0f12f227fcac888b3254a31d4255822d0e3e537c92a8e7f016204ec0ae8e030942536c71683a7086e212c1e495932b2a25743f884d1129255bc6e5559d80760262acdc4ad29b5566625594daab2b564c27994c103ee5652acbc6050ed156562dc876eab2712b444f559184a630d4aa3958f91663612aa3c71f0956495426a873f2a8e13caac6c4a708ba13caac5c06f0581562634489fd0849561e0cf8426ab0b135427955838e8a4c42ac0c4a1051611341e640af8b2202baabfc15d045155f63d782a2a983227444f8a1d8f56530440349ff93fe2c3c4bc957d04b22872ab9c6750bd919e63c18678983304cc524c83d0c39287650e88bf17dd2876255820f0e3e537c92a8041113a227c3d58c190b72201c3f287e72a1a4e5c39e86450bda19d436c49ffaafa22cc4bc957313fe09445268a49138e31d250cc4a709e527fe50c8a1d138e2fca453c8a713fe0902abecbf104b225e2abdd571069d55e63a49310aaef12841d3843305160f14ab3830eaaeb1ebc1505573aae62e0c12b8beeaae7094412e8c70aae3249c4a9555b894e536aa74c71929d1337623d83c6950712ac2794a7f929649741114979aab655c466e8ccb14fe2a0c4e3954c92bf0c3c4abd56707991bc61e4895712be051c4bc86f10c5555c645f8cdeaadf0ba41be830caadb) (ReplayFast.packedGroup 6 0x1ef2788c7df0af63dca11ac7070e0208d42f28ceb8af61f7a11aced703da07e40f98f39211a247c38286fb0ca21c043468f011f3e08447c88f0f1f123c5c31182350cbe33aa73cced704220244032806b1e223ce42d68ed7012201940358f111cf24232788c7010e0e3c4276bc7070e023cb4a348ed7139e0bfa535c32b14d53b5e76b8f2d0e0e1c04a34c06500d6019c78b8f118d7a17b276bcf111e5a1c1c38087051dae5294af78f17082e57a43459469013d2a767cb8a9d1f2157a67968f111dae3c5c4e795e9013e3b9c7cf8707041e1c0437d82110ac615742e287691f2e3e242cc875b18f633941288bf4abdf084c10881ab1e2d52961098211035a3c5a78ad45b0e0e1c04a5289fd06b6158c2f44ed7842608443d1946f2bde06b44e78ed70fbe15ec0888f149e233cb410982111e22019c0d681ab082e57bc79c55f9807a5172af7c7df0e021c142b4857d0d15579e45a8e9aabb71e8c40349078f46241aa34c5791dc61792796d469007600fc38086fb013e4ed49b0809f1e5a15f479c4f2d9e0e3c9c37d87050ca23cb479a85630c4606fc7988bff0bfe2ff29b0c211041e1dc2796c7010e0a05e434686fb0ca23cb479a8f2726c23c1a4c9c213042a264aaebc4890df6201c3d5889caafb084c10a878b0f1a0082a34d469012a4cc638387012661534eaeb8f6ea8d3247c04f85790af6158ca4a87050df6194438081790d1a3c3c7c48f9126c23e7aa2ec3212af94d8632f8623037e2fea9add35b21554a86244889e9f37260c19c8f9a91f71e7c1e188fa9f3749bc15a4f858f6257c27a4d271266d3c4e02285b727053bf602080ce9dd3084c10a828300ee0082772d3130bd13b8e3838701042a084407983630bc53b6e1ad806f26263b6a76ec739047d3b6e38387011a0e178a758cd2b116e354273cc91f00d6027c0fc87bc9a0f01dca524c3792fa13a2570cae1186e03d407d8ec6986f3ac40808ee495c33acc769810d1df92a9e7ae82d31edd16562ca89708c73152c31c4a538392197ca6a4a3994720bfc5298edf021203dc75f80651de5294e08a810f02063ac40328ed294730bfc78f8ed901f2042c77680651d711b3e01b87a10d9e534a3decf890f7a3e424c9c77d0efe008248fc7ad007e15bca3447bd8a863e7a17fc2ff1dce1ef40878f3885ff0bfc48f95df0e0e1254380848f0f4615ec3ed87c30f921f1c1b795dd0bd90bfeaef8a5305fe1af47cb46cfa5624cfa17fd5df13261c1c37d891f0506309c2e28a530d7a22143de8a39092a084c24482151f121664018908d0a0e008401e803b065a3d3c78782ff0f421b3c6838d7b0a9a3e7a51cca531472577a529ca531f2e1ef452981131dcd2a6e28385e294d700f4aed4a538e0e247c4c995df0e021e8c3e48f130bc5264e24a848f042a08444c98a5306de03ca529c99314d62a6caf3499389121254529832d0f7a577c4c98f5f154e3c0419d8f5c954f1c1c38092bb267251b42f249938f7a264c247849506da29ac2448a53065a083c5538ab914760bfc05f8f4915c24ce4a368f4e954f1ef44c9848f092a0db42448a53065a247caef87070df6309c2e28aa72bae33fc17f8f4e954f1c1c3808aa6984f084c10a8505007e0082553d2bb0bd1264e4c987bd020e3b4a535c489092a294c1968993123e1ef4aef811314d52a762a08f889537577c244849514a60cb448f87a3186e4aec9b0933894d7149438387011dba3b6c1658a6b26723b9c2ba945d0bc529ae5358ee30f5a00fc28f85751dcd29ae2a090a91dd24aec7734a539326247c3de95df022608541098281007a008428387070e02178c51cc6bd1dcd283624a848f042a084407985df06dd264e7ac8ee5123e1ef4109820f0df61c1410a899305960b447cb80791eea0a04976803d0fde13e40108f7f1e1a3e6c32b862514a608647984993923e577c109820f091e08541088f3113260a043d7803d00420a9451c8a6b04a2095450692a1154d264e772891f0f7a1254244832d00f20bfc4c98213042a2a6c54e80209327083c01d8f0d0432309a48fce790f7a247c4c995df1ee71c1c3808d14932757bc765491f9326149473c87bd294a57bc48f4dcd9b9a3e142a78f949b9b15442a98f7e9aaf4aa43474993ac12373473c960b1d8e3ac4afc87c70a0e1c1c10986fb0e0a08546ab828125da00842e28ec3008e58142cc8eb50aca264c7644d57abbe57e46ab87e51cf21e8c383849509121bec196946d1ee5355eb058ebd1cf23b1c75895f90f7a12541098489091e08541b78ecd067a20acb0692ed0ab60cb475d82ff1aad58367638eb10e0e1bec2e28ec30b3237426e6d60b1d7a39e47638eb12bf2577c3d187bd0e0e1254109848f0df61c1410a82d12bb23b0497687ef28f217147618eb50ca23b242cc86230d7a0dbc766833d1b99582e73c95ef0f795826afc96078f8e14fcb02d44d2bbd39e673c95f8abe315acaf84e79ac0a39e438387012c0e1f1c2f65607ac0a39e4aef87a329565802b02c4952bbe1e8c73c848f2bba4bbc1b756039e4e151479656018e0e1c042f655ff8f460d561aa8806abef1e8c40387810fad39e6aef95f71cf257e27c7cf8f0a9615147c24f8f9ef215447c74e798f46515c3e18e78abf31ef4773810b1d9557de3de95f92bee042c77355fd8b5a3ce2afdc495091e207c2ec836cabef))) (q (ReplayFast.packedGroup 6 0x1417f89072bbe1f1c2af8aa7289e01040228a6b160604647864b03808a373402a80430046024458188e5257a046403c92491f292c0e85581191f291d6e005800d09121bec3f2875b103d29ae08c8f7e8abf241c3e395df0f4652ac5818a6b120e001417f80430082011404895df0e02123c37d870528a2194408c8f7f1e1a3e545ea86230d7a157c4578f991f3a22946a34c278f4250ba5eacf7f1e1a01e47ba818b1f292c0e48395df154e2c0608c8f58954f1f1c3d194aa94d7581c48349938f8e5812483cf6f022a3ce2440cf0901fe3baa3adc1770e02123c45641558eee515a048d5df02aa02444408907046a0bfc553806f0eb5241e7b782d91e9d1d6e3ad88818122264a3adc0910eb603fc780475b9ede02460488a39046b010c53540918122512c11a455f892a123c8e0953913c908d6aec8f531e860b3c75f4155abbe0d5411a8155289651c42af875b120e22047b04907859e22047a8475b9eb60b3c7a6455f8f460c84a2e8907008651643c088072672180c3ef41558f464bbc04883550f46157c0aa8eb71d6a3b240df8ebd0e02123c249870528de1a3c2168ed107f619840fe8bd482ab02442af8eb71d7a0d5476487a3092a1c0424784930e0a34543ad946f0d1e10b476883fb0cc238f40aa8ed70d7a3b344588e3f101636c4077837282ab2c0458180910f4651bc7688355042a00143ec937b07be57140aa84648abf02442af8c270eb63456023945c984f0d543d182130e021c14108946f03d2309ca4a8005035a521c3454c2781221e8c613455f81220d543d1855f184f51bc768937b0e0e1c047d287df0d7a578a483c04b28b9157e0488eb506aa3b2437d87050ca23b0c31180911d921e8c380848f0e0a51bc76887d90d7a1f1c76688b11d8a1a2c32e88a51d4108d6aef8355012208d42af87af28ba0c8402380432baa008c02582a1076a3b2c7cf8f0f1dce3e847c481d30c461e74a5e8989120257940a7455f81223b2c0488c270abe00140378f0101ea34ec773455f8122309c1078f2d1e0203d40808ee71f2e0cde19385b901a908d60488337046a3dda19bc091066e51741908043249e3b2c78080f51dcd0d5604887070df6157c4838d150f5e51741908043009617141aa83371db6355a19bc3371d95355e383855f1a2a517400287011dc934562af8091120e1d6c76d87070e02355c68a8f769aaf157c04889070eb63b6c3838701046a345673c85650bc91d6e3ad8ebb1d7a0b3476049078abe02443838701120e355c3d18d149aaf1c1c3808c271db63b943808707265a309a69dc20f042a34ea68ad4791a29309e6138eca866f0cdc7bb455f8abe1ef6a588f388eb71d6c16d82d51e811d6e7aa82cf1e8d157e3de8d570abe0014037855d1da5157e6ab855f0eb53b4e07e81091da5355e3de875b0aee309c19083a3120e3b82613cf5d059e3d3a483c3210f5e122437d95d511391ef63ad85771325157e2af87070e023cb498985ec8eb71d6c3de89071327024476547bd8422022c2d6475b842216b43ad87bd29621f567c885451f111ef624486fb0b6a1eb4af8889c8eb70244a33433785aa3d7211acecb05b63d3a048c7070e02264c3ad806928b602443ea8f2d0bd902464c982350eb601a40488d57042216b473c87bd28b61c1c3808337286617b4034848f09263bd478a47bd850601a461387bd0a0e471c78a8ee90076027c0cf81fe9cf31f24a26475b81221d6c4c995f90fbe39e2048c75b132657e46ab87010df63d8c73c857b0ad215f43b48f73059a01e49b080911dc604147774f738df61c043b48f5926c2024477181051de13d8e6ab87010df63d8c28385670ac63ba43b4809326c13d8e4c9945b00d25804796c21504220d6c0794ef58cfa5782770c48f091213ca3adc9931aae08d4244848f1eee3b8477a875b09e60e8a3adc06504220854079820f229a1d6c9c380930fbd1d6e3ad80989dc3355c11a8993041e085407b8ee1007234ee19380ce9327355c11a899300ca34ec7b181031de934ee4c9806900ca00146ab8d3b14720414081855d1ed134ee77882d11de529f6108820f270d29ae3d7832b0545264e17f8039132634ec5358d57091e08d424484ef0426085453e80210506534c3ed875b8afa1d6a53ecd57091e08d424484ef148f083c1088a7c8eb7084c10787010df60854108857b0ed21d6c78b8021148e2a326abcf391aae512c78d4d57846a3c8c16882cd1aad3b5e109821516022c0c0104e799e9e0b347ae4d579e3257e478f42358e021c141088ed703f207b473c823505062794613868f2896355c4fe87bd2bf9355e1418213041e085410880931a760084a19845b1e7229f65238a7d04d628d2523c25304be291a3adc20f04224a022aec5b9270508d676b81ed03f21c0438282350aba1e8c2b48d57288d157673c82350a0e3b5c0fc8f390aba3e243ad856313ea1754788cee701ee3c023adcf9f04261c0437d821504221da478885ad0126008478b875b1f2d3c5e107821114ae094c5444f118a9a3e5a2aece79007e157404c42359cf2084c10a82351e223c5c48f92ed1dc6534a78bce791dae07e411a8f111e723cb404989932afa085410880f303da1c04382868d03e61254107848f0afe1764301860706de0344403839725023e7c7c88f171e1e3b9c32f93769e5b084404c85ad007e) (q (ReplayFast.packedGroup 6 0x393471f897317ba1b1caa54dcd824223b44779265133e53ec11f49739d6613546e68e4709be36e42708ccb01c6136c70b85ad0976120c0c08239124a23cc4b94eb389aa373472385f91c9d38fe26a8dcd1c8e38fc26a89c90ee6393271fc4e10b5a135466584bb09be36e40718e4b0e6e08fc49288f3090617bc4b9c973024202c405d822f18bd373626a89c91c9a2df639f871b160318143b649a7934e17a254ec0490c9226ca4e4c4d5139213842d684d5199612ec26f8db901c61ccc11f892511e6248447a848312e6048454e8c5f2b7602ec6b68e47154f20149794a9d89c216b426a8ccb0976137c6dc80e30e6608fc49288f312e6048451cc0b12555283605d8220939317fc72749a7a73601c42f1497392e60e0c1c38e4e92e737241c98db88b771384a1d43f188f612f41f884e888ff12f41bc82e909d212041f8c3f106910a9e021832b054d10162d785bb0e11100e2028475080511f623f847d12e511c6239847112e5264e09894b8920f4af497090ea910301248414693a88e1d0c2b487a70d26520c39086130bd520ae01b87a10a2d1c16390858b120519ee033812f03ce06c2300d05b2826508a2aec67b10e912567698ed901ea3bb21e1c3c305290da63d695f284df3b2caef86bd1dae3af41378ec501221c1c38085ed06d23b4447e8063042a08444e48dcd1d6e0ce403680f286d351c4aef426f8f8e4f5a011c26f11020da47638ebf0046041c759436984de220476595df00461254247836906e209bc4408a390b72264c7648091046a27642e992bb1d763b0c76282fb006e150c9c08621294e3b3a1b4c3690aba4bf413788811d95157613788811d9609bc44095df13263b240118eb31d7a016c2ae8ec51d7e28e404889d91d86150ca0d455d954e3b2a1b4ca392bbe00142ae40239472577c01180050aba09bc440802300e23b144c98ec900da3adc0378ebd0f821c04382868d009e3afc0488ec70a8e42a49d689c91d9a265c768893d0f9650241f792df110e3b3a011c99304de22047648a39012208449cd833900463b1c1b48ebd141a3b142a38ee486d3008c1b486008047264c13788811d9228e404895df041e16e42ae85d51e260354011804100863b1476182fb1d6a3aec2a194ae8c0322041378ecd13263b2475f8a3901221c1c10787011d8e178c41585071dd2008c022804100863b0c75a8ebb0a9a188c3d093810a2e0bec4c380d5134e164c3ac860091033bcc04895df0426083c10a8a9d0a7e220417f855d2706033c77885930b7e0bec5808907050600842838ef516f9241e7798215041e220417f80cf05f6577c9c185bf0b263bc454e853f0122084471f939b141a0ce477389071dd538fe44082ff1de6577c7788a9d0a7e4e0c2df8b01042a083c06782fb0b2615740488b7d9d82241c71f4881953a14fc77989932bbe1c04382806b00d20194033868d147222049c18ef10b7e2df42884a9d953a28e25bec215041e033c17d93830b26577c77880911602241c7774a9d9de62a7404c49078f42241a54ecef32bbe15749984a6b8f4200dc76d499394d6264c779806b0ace02624c9ca6b04de264c2b28eca932729ac13789931d9529ae5be826f2bbe3b2c779888116fa09bc7658a6b2bbe1c1c380935504220bfc3438a9d2bf929ae5be80910e0e1c0429f8ee10af23dbc7c88a6b1eba179477ac7070e020da42f14a6b9dea0854108806328523c0453580f29deb01a40328f5d28523c02779c00500720bfa778c20f042a0cac0674eef9ef23d5ca148ef69dd73de47728f569dcf1c1c38086fb0e0a50dc7a08ee580c63732483c037120d2c067a18f65006e2c024edc06313b53b865be826f1d953b6ea4583c303112df613787df0afa15c475f857701223b5c5be87c327ad3b5ea2595de9d833dfc0838ef69c7f01e40838eee97ab00dc3d093369543084c10a8a9f154200825becec51d8e3b347618ebd0a8242a21b4c21504220da403780f284df09bc51c95df041e08540688805019d2c0e00a937496030244aef820f042a0344067859305f60cac7a187a1120f4cfc95893369103157451c475b8ada57aa137c9072bbe001417f804504de3d943ad85450a9e15447b38f691eda1f1c3df475b920e577ca25826f0eb63d9c00289072bbe2a9c7b48101141a3bca3adc00504de577c483809100ae512c7a988810f861d6c535c3391b9922067a98f7114d6276c779455f984e07449f5893084df083c00282ff008a01042af8b012bbe241c4408b0304de1c1c38085e30b72035417d80430046024408a8f351e0e3c64a578f2684df577c483855f11022c04383870117aa178a131c26f04c62df26abc25717012f563e487be96071f2400282ff008a3e3c3df8b029603577c35e890691032204aef890717aa38fc5804bd5800a29ac07f8ef09103157c00282ff008a241c04895df055201545ea8f8f1aae38fc5358f5f1102238c9378ff5056a1f047c94881800a0bfc0208023011e03fc44081d31dfd39e6380848f115d38fe3f287c32bf620743ad4d57800a0bfc022855f17aa3e3caef89070f4601ec0488d570b024cba6e6c7c127fd2f56aef855f120e0aa45ea8119022a3cc26abc2a9000a29ac07f8efb21523c0a5eac0050e0e1c043df87c314d617b2581cb030a8a153c7c64b039ef215247bf4a6b892a123c1b795dc8abf) (ReplayFast.packedGroup 6 0x93c06c8350ac1f0604200560d82f24c52b05c0890d760792b04c739263147068e0953b258e0b04ac5960780e6470ab02d4250d19580601d83e2abfb12441f552798e9a035c75e931524d6202442d817901b249e2afdc0d7291a202406c834eabf321b445855f392922492af8c179047955ee405957aabdf0f7419755eb823a0b541a455e9941a56dc6c555e5893e127461d55e389160eacaecd3a924d557562598aa6aba746dc10d55b9ab723232ae7c8c11c81565e23784e8aa1f1d0c4fe4915916e2452a7ec18f2751504e2fc8e90922b56bc48a4dcd8bf21c4c6e646eb8a6616021fcd26501c60fe4375823e922b2454964957c9ec3024476c8c2b017634f248ac91529fa55f422c83a909663d54a0988c11bc23d847548cf912423dbaa09c4db0422065c06b84970b761fb4a0954fd922a55f4a9c845907523d542598aa7093e53f44608de11d5233e474b8f6f28862832a7ec4590752065c75d80d7110a16ea48ad50f29fa10bc7b9931f2b2e2452addd28d02ed565ea8795cf29fa12cc5538f73085e2304adc5321931e4c843e9836ea9fb543cadd950f2b2e4c7c7bc8915a592390c6478d9d1d4a12f424f84e9122a3b427b0c94511ea12cc7bc8d9b191a561c05c94fd10ae05947b055979ee6543cadd95972b9f4b2464755bba59210f47215597895e543c5538f2325923d9624f8e991eca565aadcc49f1c823a5c25e9597a36e2832a8bc85b131d543ea8b8f93226254e424f959711ea25f4a8784e8ab2f4c7c46095879b363b4475154fd8e4e1c8ca7e4f6191420fa43f88f609c6f37541558e36aafb2304757554990c23a42a8bd5172a7323046465517895e3e4c8988aa72a1e545aa98c0bb24b1545e24f84e912fa23d450688c11d2d543e460843d1c8153f624f8e8b141a3b446c554f9893e2832a69c9031d21533668880e3193952be0f89314a95706d410054a585ea125a0a7c50f0b41052e2f391c706e500060a78001029551c60b283ab28e1528e78f9286a92f0bcc24b43f9841249944a683f9028d416e39c905aa7e306549f8549580ca02629bad3751bc14cc60669330a91730840718c42a9131384a43c0d92919520e257849707c60a649be547389b64faa46dc8db1249237646e894aa8e3063ca9853a981da4ea2a34c2a90b7603641a65467899208fa074c0ef01d1516610983ab2509039607580e4a8a30a640b083e88193059c0644f6f81c613247b7544fa126562c8a5543f961e50ee4a48918a86f31645068e30a85f310c5068dcea8374e6c0029396a827039c17c540780e60b129ffc74d24e94fae3a488aea7af055c0b38020a78f05e420153af88a610f45eb53ad9772114c826538188a2114c5d5537b897e1304656537788a62f029bac0e319f14d8e0c281dea6c3124424383e481cb03940105355a62a4a440d84843875a210a9a4c3e507ce011c1515341958e2b2c3c9533996d22db43c943f986920fe411c53318e5208c27b8c86b1ee14cb60ab8020a6430dbc9588370a63b0bd41b9530f87060e2c6ac52ed80862732898c4bf22614ac60379432a4cf08bc92a8041272d493e6e08d2b06fe4244924cd2b1b82387cac5920f85560dfc8a451cba642412c8b080fb212144c625e8db2a1d704348255083875a125a82dc0e3047d3a2e6408a0d1d153e963bd877710ed3e861d683ea9537142454d4f9fa4ce13a27cec4af079e528a7ccc0450a453e5600b81b09f270e3c1c18d109f231d244544f8f80ca16ea7c6c729045e16e48b04f8980d20b027bfc0ab05f13de61c9838b1b353dde3a684e111613dd640c87929ee70e3c1c98d4e9ee3219c3c941598e4a05627b7c737047d3db6071818104713da640983229ecf136424b4f65897e12f46f192871c853c4e2588f129ec7061c39b823c9ec30a24185463f875218fa7afc4b124a93d763a185e89eb702f4ae44f5989924c7277dcef51df53bde3938ef68c031f043004f5780aa4d225d9c54b268100be0178bb28187001c0614ed38f623b4a75fc72f1d7d0f0e3cf83c29eab136cac34f5384d2573a11dc73704753d4625b950e9e9f128ca7e4081804a0202289c02f0a253d3601b93809e8f00d48984835826a525a105c05b291104b6105812c841b224c41a40a3841a028a7a1c4a51de53b6e39e8eda9d9b1cf47664e4d8e3639322c6c0370b193d0603194cc9e5b12b4ac24f198aa250fa78ac03529153c4e39294f89e1f1c74aa54f0d8082501a784c4d32831271610789c49e0f12ac11640f18e9603c2153c7af054d264e1eb899291031ec44404f03895a483a4fec07713f93c0602593ae9dff135498891cb11593bee3a680d71d7a49d43e588769def16d42d49363113d3bd626995be99bb33741834ef38e2e574a778c717236e574a777c7411dd71b343b54ee9845e57340694159a4aa08bc05281589dcf12cc0b2885707cd3b8639f93c69db7162c30285e89daf12741c584e89da7146c39495b89da31c54adb4a0d8e2e2832078c4dd01e2093a340c7d10d0214f2767c4b52a9106a60d494729d9b1c6cacb4ec7a61e08f275bc5ad09c23ada762c23f29b2048a761c737030608f2760c38d13d53afe34c92889d7b1d3427088ac9d77065c26c84229d6f49ac2d64eb386de0dc405295169c9b162c30285c69c7f17e409049c98f520cd24b9c4d51392393438e84d51392))))) (q (q (q (ReplayFast.packedGroup 6 0x334c0cac19528693c8e8d7952f20092c0e26f8b0289df0bbcaf7443f895e2a9c277927928b20f6c582843f1e464a1c1ba8f6d064e4aac8824f6d89de49e4a2c83db160a10fc79183751eda4a1496c84af2b420f5c86d52d9a4f20f6c2779459160a3c8c943843f06ea441646095b89edb137cab68f6ca1b71cac9558327114110fe93c92cb07b649e4a2c8b051e464a1c70f90db17ca334c21f8181220a019c96c5459a4f20f6c48a92c927032c0c73442bf81d20afa93cc4ef07b60e828ccc715093e417e0a0821e9edb123c2578aa7116e3d967b28c8e857f02bc40d8021057e0dca758c85f1cd513be1ed84ef1d623db482f9199250e528c7918eb905ba4e04695519989de3ac47b6905f07b6436c9d78f7322b5436e6958be52c82387a82fc2ef29660194034836c9edb13bca4183db122a56bc2778eb128b20bbc7b6929728a2319c72b80bb1a562c845928e690722412c0688eb3270a003c40d943306d93db61ed84ef25923db2758c4ef07b6122c26e84df09ae417c21f93af22b60e3c758443f87b634ac5f28e1f087e334a7b6cf6d1a55417e27784d709be122c1ed84af122a56bc6958e1f18ce3db494b83e51cae02ec220904d0656226a7b6ce6b1c3e213c220885f22ea21cc3e291728337066caab4b03916639aa277c3db144e2c0c277915b122a4e0278dcebd01ae1d343e595ba96070f6c513915b16062c169c08d2b08aa2f92581c3db144e456c58184d909b612ec25789152b5e34ac6e08e6b19a6319c071905b1242249447a88f312a22c145538e56960b283405d846f2bd52c0e5818915275d2c0e5138d2b1b82387cb26920e944f3e4c695837f1b810f867518c09191a110c359871503ca538c10e43dbaa4a0f6c68883e108ae3494261845d175610bc257931f154e350c69e8713144e0dd42758f511a9e30ac0a080bb043a244c932894d12c63db44598c9d24f23542513c4af09ea1354b0b43db87c2115c1ed84eb2ce6289ca9d958b0582587c97780732c8a091c84d80e326ea33ec4059198944f0f841ed967309d6115c22e84af1e362c0c18a8091092e4a6c1d683d3113a1bd477f800d002a289a581c3e108ba115c1ed84eb1e3655e4b3984af1136564c42783d30dea1beca4b88ad25361f2c3c98b03001a289e5728b05144e0254b234f1bace65914b3882ab1e364d148a94f1b9e3612bc553931f2c6e455cb3f8315064e125c824905f07a2436cb3c880b1d3202ec647567fa63e226c8aa83df1042436cb3ed67918112706257872b2b6255b41ef83d3138208c2b3dc4af154e55b444d83dd2715597e1ef8230879f12bc1e7965e87b70f6c961565782823a121edc3e108ae12bc246931f154e59ccb00965707b64bbc8b243dbac0245241ed8e36acaf148ca3f804506590f6eb0082fb076a45741ed9135267600dc3ef87d90f8e14fcb2b43db87ba0f6c8b5862521b957be25795ef11350f868a68f2d07c158de2578aa72c6d5856006801f02dd0f86b0b961507c159e664681411d4559166f188b31bc1417e6058bd718122fd45c3880b055602ec82f43e189ee12bc1f084f2ac6f083c39595b12ada1ffc193889707ae08c21f0c3e10916133cb1b92c72a76562c7c4964527820c84b2995928f9f1f3c40f43e1895e41a479683e0acef1d2445788ad10223dc2b3ac8172b9559ce25788551006226a1f0c3e1095e536cb38ce4311663902b22c7c92c890f861f096179aa2513e4598d4e87c30fbc27b84af289e0b0c1608f890f9201cc0fd93c107c20c8444d544fa89e585c6f1544f87de22cc2208de126ea0aaca27566f81760872b00c37f0722378221fc087030210fc88296011fc95986b308922acdb4ea4a1a566b8a6a179ab34c60f1d8d599e3a295a6a96712bc4e794b3012959961d48422acc7022435d81e2acc324340f14f8f80ce3e3ab2fc319092d597698a806d24d5596e2578167018e08a2b2cc095139e00ec1145657a29244d48ae915f26e61e844c892e1052d45a68a49091068e45a2b2ad3a9048d594e37a86f90bd959163ec84af2c8959461c3837f1a9d593e03381aaac970aac22091d2a6fb14cc3a185e289df4df425784ef1b8234ac1bf964d0752592c21387d3058a01bcade909101c6334ab25c0732c960b12b26c2c32c971f248b2537d895e13bc9be8dc0ac9300e404b537d895e13bc5928d2b06fe483c8ad8f1f2292387c16a83a908463f8c033960103224df2b23c08705563f82b22c29b0f4a0f92b21c8f3121d5906043843f1fc958deb1b8db3198a2f5c071808708aa424c7f2963f80ca58e404a5637888258dc8a582ab1782021c0c08fe5220a019c96c9600ac7b1f649a287c5115558ee03280992c73001c0795637ac2e32b2880d3db220158d630e8708ac672024abc5133ac660b6c16a9132ac673f841668fdeac63454c16a8feeac5f54b4742562d92c6244ab0bc2ab2c2d580625780672c020252a7ec74b262a53f4935560185325802b15c809115d58a63e5867910e5589e01c832cac4b0d2417396238122125aa41c023250d4df62578497290605849be562180da4c8ab0fd53b1ce622aab0ec0090361586e03490a6ac3301a4a1956178882452ab0ac4d3095e13cab09c00f01a15846229915a9c63373c1558e30a5131a7c94453c7ac2211ec1a4834b01b222949e3824eac230ff41ff8179114a) (ReplayFast.packedGroup 6 0x13544fc43f987b60fe41cf83f91eda2ee61ed807d25b2289c5dc945981aa42dc8254bb9944e12cc393889d249e459a1fcc07d08ba12cc1ed92d9085e4c7c513928707f251645dc967501720e748255459885e4a1c1fc839d28b142de85b8c3b0176362aa2cc4f51fc6412c269945901c658fc84843f9acd20e7427a8fe309a60fe45dc40ab81565182b3acb87010e30aab34c9cf0072003c0674bb99772021c6844f6d87b624541cc8f6c9d3b1acc74e564d8e56083cab68f1b0fca035ab23c7f11135538e39392f30ffa3c6a85bc0b9216d4a1e6218d59178234446ea808702823b44a719286ac833e3c04b40c98e5212c40645637991e302c0a08ea4a9e32184a7856118c361c22aecc72b0962083c26995a12b9a4a6c0ab93af8e964a34aec532d9246467e48681de81873c4c258820f0e5244e44e280c3265a3d7a819c0bd1c7d3bfeb18919f07c537363a189a680fb01f4258820f2c221cacab68dcd09c2035c94d87e51e35373677f83db073e01f4ad8956d263e584498784b1041e4aac8198dcd122a56848ad83d7293e4eba6e6c3db261e2c945908e5f1cd21d2421f8dc119a6132407187f10162373472b858b0b72269ab18c3e30f660f9ab08ceff2c2258ae9278e6aac2322dc77f88b31cd1578e26c8424a6ef1d2caf14f6787523d9a987d30f26ee3702af7c13b2b4155ee39b869f2cd14d260719348a75b4c6c6d95349aaf6416a77fc4f707b60e72240c92709012c7e1f287af269101f61ed807d1876310c1bd8eff18ce245458f4eff9e5a01f477f41558fca055440f537787060dec6ba407da6ee57bc259807d263e226c44e87f10e4e2b2c9d65377abde0f6c259807d113a1c9c06a9376abdf0f6cb0884b300fa4c7c44d889d0fe21c9c5658d9b1166367426a95eeac27038c6e6561187b635646f0838d017212cc03e931f113637543f88ed112322524185828907ca122caf7c39d09e12b2e25280b906f60ba4565954fa8760c32156c2af055a553aaf6c06d035557a622a808703c955f602293aaa6831d1c1274eb18e9222bc4088817268111be269958c80fb0f6c237807d18ce24549878b1f970e114c1cf915a80fb11bc42283db0966215c4278855073e55f405c95e92bd601f47c9915b1e3e412c9d780d509b6444c50cd03325e501f605c84a507b60e7c1da8b1f164637045f28e691d62397c97382e91ee643748258913008201f49d580e3143157ae9279380abd302e42528857096624546e08e691cbe3b4448c89492ade1fc43fb92f31cad55f61ed839f1aea24547c9961117714eb61ed80d51aea362c48a80bb27594dde1ed8dc11ab2245405c9377209928665f28eb11cbe334c3598f730e9650d448b926b02f2243426c81df0886387a3fad39b000a4eaa237cf2d143211ba051c715014518462cb858c81470504359862e80fb02e4252871502823b443598919122e23cc4a489ad023a0c34183862b0052021c03e87f5052a1bb4308892b0146231aaabc45503c54f1e15593c69433134c50c55398986132c721552f8e9649d28d6c0d923592b1e2649265129a08fc1a7872d2c5511be2378ac710ae0f6ca4e952f1dfe038c174837b094a02e4a9c8eaf1d4a1c5476889eb122624644a68949069e208c1865539a0b6248447a88b32b0d0fe6a4e83f92a5f33eca59c8b319f10fe61fc8eff991e22cc64643f985d20dec25283f912263b44ac388b31d490fe693283f920b6390a565c4a51da23a2a563cae315ca591421f957888df21544278857094e0f6c61d8acb158e329c6ac8d9101c6132438a8d9b25ce22cc6ce84d5296608fc490892511ea25443a484d5115e3bfc40492f3069e11bcaf4466990c2183c34e81870cd152ce396843f115d528ea1d8306a93b13242658cfaa907323c05c8d9ca8b3329c05c8c20a79358c48b952d9a5b24b9e1bd837f1a114b6668883891ab14a1e5e08dd50d66079293ccf5122b5493e45b957ca4931d3494650dbaa72319a7b2c5a30dda18aa7b0d3af226213a2763c8611607183c277c7371d8d10fe408967487b70f6c21f84ef1eca2c0c4028321064e0e847b0928708ce24546958c671cd2395c2fc80bb208e4144829860b0af6512c7d59049859e41227b2c4af2b420f7c86d4b03887e0f6c2578f651606119c97392869d632f947588c6696073d9421f83db095e245444d8e69095e0f4c58192e7250946be92b8124a0bf538c0f24f738e2a417a7b2c3db074213ba3dbd39b000a4e12277c7b709de10fc1ed802329392abe7b98d2b072239a23dbc43f0f6e289ead083df2b611ede21f83db09de119c51387b7100a49248d787ff10063c7c21784af113a22dc7b284db27924a6c1e7963d082a3dc499d8aaea49334ac5f28c671cae021c05d8fe32096483e4e780392c2546be3db880510060f6c5138f1f09de10fc217846722ce22dc7b284db2c7a45928b3cbe5235e319a3dbc4af11360f6c513843f09de459c25782fb076a0f7c1ee90dd065e44d41988033050a0bcc3cd8297125624c499e92e32cf6215c0068039008a572c7f1915d0f6e52f48b186dd0dae14fc32d85372bda457a8d7c3df10ae4374758c1411cbd13be21f83db122a11646958e1f1eda13bc4018e6907224594a37898f1d6245b2277c3db122a10fc22c84ef1ed944168e385ec9edb387c6958dc12492493c90780e30582)) (q (ReplayFast.packedGroup 6 0x202440b8811159624bc2648a89151a33e40bb870b0e4e3b042fc8ce49597038c9ba8a89151a05dc393872319ca1fdc5654d0985d202e44a7949d28d223bc4908d0919f63abc0718f6f206624bc0908eab1d3220242f785fd0b164df47434d0985d2253ca4e94691242416ca59494f929e3422497c2e928d224ba4a7cc2b2c6e01f44a78e1100fa23046fa5669887a37a24a7d637129e59466e095fb918237825f2c44909d1253eb28963717ca49f406c894f097e34aa4a7c42f05d202e4252930f28d223bc4a7897d02420d3c27488271cd151a605c88f527021b94adb4be5aca258dc1cf930f17c90ee605c84a5040e56dc10d86e507712f9617480b9094a084406b88092bf612fc2618b211cd2387ca348a0d0436395c09f94e317ca12140cb8ebb0b760aa406c834d129e251418383bf22b551a6afd84bf0986387c59080d710120ba405c84a50422244c48c894d12920c343fb8e5729c612148ad844f17ca065ca348ebaabf7035c40482e9017257ecadb86e52702253ca44834eabf70ba42708913129a57eab28d6372bd523ae06c81a887730efc1dc88eb060d4416250910497fb04fc0a28bfcac6f12b426995db873a13d2a9fd56f28763bcaa9cc8372b8a21caa52c72310b136cea9c8db3098e378a48dc2071812390409f83a71236086aa48c7f10fee4bcc70253ab895a13ca9c0c4a5040e23d44a288cf04360eee1dd8306a55b13144b1926507fa08e415480d906d9467e8cf8916a2cf0d8c1cf43678c2e18541d940ab86ce02aa882c9131232051c4a4847b076e0c1a82bc0431ec71ea41524efd927e23c273dc44d1c250d4660496751d5204fc7a786a920bd0d361a88477069934ee2518715028a087a582c4c51ec50f1648b895b078928660c38737080254fc11e49f9801e0be221cc4391bd2111470f4439886610e46fa4915a55a0f2243dc009002202521edc04327f90f5eb2896011a21052e00c800b01a101f61eb8a2707b60f5c03e814b2b5e2454af2887a922b135c2c443d782960f6c1eb845708b257941d189f90e4e12cc48a889c93f3052c1eb83db08ae0e8caf29458922b4c7c1ef916721ba2304b3e43d787ae0f6c1fc949110f70e8c582915a87af0f6c03e84b302960ea426b887b29b60f5a43dc6d3019e0854a5246d3808601041f145898966289c279414b80fa4b2c0a543d190be2184755414b80fa052c1e8449382023f8a1f0cc092c123aba1e8d2c92bd5052e0a58493292216241ed807d25561344259931f113a226c1f086f50df61c9c85b86d307a240ecb4b95a70d7a414a369d4412bb6414a2c4c07d2592124ca4883d307b601f4268814b2556215c1f085890da60f7c42a887b25560f6cb4b903b1432520a43dd2ab096601f41ed90b72d2258dc81d46d387b601f495584d10966564c97986fb216e125c82a83571042415a2c4c07d0a6b13444fc4493a922289c1ed84b301aa1c9c44e814b2922215c1e98855109e0f6c06a858b0e4e59a4b45807d09a212cc44f84f5066e16fc2498357034a125c0058d3a8927124c9be86d70b02162429a87d889271f7c36e8e7b2321052ead7814b2cf20f5e48a8c6707b635d405c95e50746412a0a5c14b122a59fc9c0414bab5e12cc1ed845d029608542498efc829701f4268845d096656bc1ed80d50e4e52941d583d7029600140b08039040a07ec43d81b487af0f6c03e84b32b5e134422e94a5075a4a6c06a87272d160f5c450880103490f5e1ed968b00fa21540d2414bab5e0f6c067800f275601f425984d108ba52941d6849125360354393837328661ddc1eb88a10b72052a1ebc3db00fa12ccad784d108ba52941d583ad09224a6c42b83d7019e003c9d5837328661ddc05480d502964414301874301321b4c0da81fca94b529477e4f758f5a1612409c8131ee95876b4a961d01a55a6e2f685330c155a663f385ecad2f22ccb1b43e19b36390464680b907c13bfe002816e963f12cc58f88a09dfb3bf477f5695801e001406943e1991a59d475183e10282302233bc4d10dea1bec33b9310ad17006c00680ce94335a2c4598a18ad271ce4266823cad23201ca208091289d5a3e25988570e462282b46c03928c93b762668edc82974eac067814b00360692b45c8b312c11c8693e84dd2d1613d2075c4dd01d5172639085c90e06195ab45c36301ad5a261c5915a81d759640758067048d5a1e151803d07c55a1626b9683894e5a0622b84f29cf75a0435d86b31cf55a065fe86af17dd59fe964807cacf71e0c3ec549180fa129ca485105a20a0dcab3cc07d09a25632b3acc09010e353ab18c5332c0b1d0cb0255e59ef24b6696c8d74ab0f536411c54618f121e0443b52d9871234aa943c7d310ed2ee6142828306dd2056a9f83fc85470f8cb1882a2834b205440d8792834306940d08020943302e464643f987f234241c68d4e87f30e241c88d9a80fb01f451384b307b601f496c83f908ae0e6478f845907522ee426d84971432412c85b8727250e22843fe8f7f05f24244003800f01ea02547f1528787b601f496c83f908ae0e6422c842f10ae459c94395e5097e51842744a1987b601f496c83f908ae0e6425983a91e3e2ee426d8497143203525dcc3db00fa0fe422b839908b22ee2a30c97d11ea23047b6d58719190fe603e83f91eda119a975c72125d50fe61ed839d07f2) (q (ReplayFast.packedGroup 6 0xab4af580c507f23a2cb3883a7086622cc25680c5191a366c25180b905160f1475187232b263a4644e87f1108a0c2cab383c69d1722cc25680c5191a366c25180b9089a0a2c7458e971de6246448b894912b6337418588452c8d3a2e0628d9b0516113464680b909462db45b484ad09a21c9c97987fd113a1fc4422830b1286251c4a5926512b64974ac083c704423db409f83a508ea1b7c98b8c09057a116c75d84232be233e21e2c4a3028a0f147684831901220c272bc8b32bd612b41ce83f9112201f46468e111b3637842658827272633e2702c327073d376e3928902832b4ea40ca80209bab1f449a54dcf8be604926e0c1431d092fd65fa96089b231c4c7b24d4999ca24825fac92312ce217c5fa4d09898a13347214ce585d212844674ca789564e4a5fac3a7086a583a5f2cf51073d0dbe0d2836e87c3384467c8e4118120f841d384cd10be0604aa049c592061c144c0c58f100d253e3a1969b1eb924be21a83c8908f001c00b81728903224403e8d9b1bc24dd47088cf909420ba4a4e8edd04121202396d5a12b9a05ca31bc74b041e4a6c39489c50b164a449d740c5929e0312218c4b725350ee625b8496818b0ee425b8d0921b603141dc807d125e211c2188da707062a9c03e8da7196e038c8488b670c6d10c64978f932c2e211c49783b9154e10c49bd849f0e59211e4979617077201f46538981093e211ca178917135a373c38b84491a321c8c6ea8145109605f494583a7275a376a423cd190e46211c24f84bf070623d44be8be4925f342403e8df50946329c6c88d09194e585c03e8df509c2128c72b8a0d123223cc05d8dc1290e2454734417d894605f2062c0c5191a342449740c5818a342403e8ca717ea32dc6d38df51c222d9c70280e3093e35225facca717ea0dd468480c509463644218c8c1086105f60be8d3a97eb03141dc8d0900fa2fd465b8da71bea3844071849f154e2d9c6a48e0497eb585c68480c506ea128c6538d9126f61cb65f284a312f625f493288f5141a50bc4238ce501c63dbc11c823f1d2205e439686df10da50047a78bf49b2337047348cd31cae038c05d8d49941a495c48a4d4381c63bb269ec019002603ca458c4db0e92364440888b0818b342486d8d09018a01f4688cdf51303230470840c5ac2e1d3427083b906ea342403e84a31a2203148988981194e358cae784e9074e25ec4be896311ea283498a8179033255242004ca7954e0ee24c0c4a30e9a1384108807d24fa4c540bc8ca71ec2573c4be898110b621847bb85dd11ea128c50688470e46534a653c4e10e9a597410892970e4e358c231858b26aa1c243828ca717fa437a062d5fb097e23040624d258ffe200c7b84d1989c2084494d8e8b113d03162518375089213a44be88f51a76283475180c51d2d344668496170772370473484a3154e395c05d8a0d123223cca448914818b138410880c49a130ee4a9283b9095201f45538d09185634646888d3d299a128c38b80bb0442246447989151a9d3426b0b83b900fa3ac438587231a8630ac68c8d3b028a128c48b895b135a352469283a7086e342278dc435080135263a6931b24ea35245d5884b1d093ac625484d504224a6cac98e8b8ffe3c6a71fc4d515c9387e26194ee9b2f1aa49b14d918e921e4c7b888171161362e43694009083210430d83b29ac7358cb348df49ac7112421b8e1e9ab31bd49f74c81a09a45bc089915a96cf313c05d8e049237005c00480d0922b0e1c71f4849896e2a9a423c4a31a763a2a31bc7b72095031694d80c48863390421895b88683050c64042ed817628342fc891911e646b409042eb8bb2091a156c8b31c2105f60a28914810704fc44884a316ce2dac7208e97074e217c50680bb1226246448b891b12c623cc4ad82eb05da10041ff83c902fa0d044248847023a020c15640c584221d2c393858b0e124a3494b88050c2e18dc06292ae994f18ec0b84c7b82e2050486f40cb80720342062c0cb018a0684b2a4ae5895213d24c0c97b12fa258c47a8981286d2b2e0c181de951b035c1b1927c92c320dc43943b98772253e9649616827b1c8c44e412d827a04b21dcc3b91ab2253c65380e31b364b9c5658c3b12c236745468ae3918235d2565c07d1ac630ec25190b71b1628342fc9258951b1354256807d1ac61c9c979889d10022a3449088f51a7636444268eb0951b13240718f6f047e365c39695f51d6125866ac84c900fa358c251905b124223d45068d8b0e4e22cc4b09593116e35d21dcca8d2ca2253c54683b8958f22dc70943b9873e0ee486d492f9182319a3fac4db2bf10ee69878f211e3a0ba403e80b920961fd484880e3196e334c9bd938112fa3b5c88283b8904f038c05c82e9270223bc490905b125e04844138eae951b12b44a78ae3151a296c6108a571886522c64682e91596323c26a8ac70e9223b445788ad2066205c4088c7b0e4e05da571c38d25ce3782546c0b9094a12b44a7807d151a32dc7088da701c60ba45658e1309aa2b1ca4889432add2b2e2649348951b2a346f08ae3085e3cb45654ae3951a378425694b309aa2b9457180b9094a1d2445788ad102e20440bb870b0e4e1c8cadb8dcf1baa246448b87f7028a25244ad830d08f63422a59ca8d2c8951a60a28d0990960f22565c8b31bc52a364a78d09095a13543a488af115a) (ReplayFast.packedGroup 6 0x88c1b383d1181608b4ad78f512ada56c43d594db2a4a390c6f183d71aa2571415582c30fb247521e8c27104b239ac2e48cfa86cf57ac1118d9d079a020c757838d06ce302cad78e13255602c4ad0813b2ada1fc425c94db1c8655dc6a84367a55602c4ad0813b2ada1fc4ad88845097209c412c8e6b19f641a42178a271aa20d9c70943cd84462dc45ba8083191e094c132826b19f6302c73584d31dea12b4ac684f529b613cc70983751c8610bc1d383d11aa2131c42495251d32378c1e68db301760aaca90896512d223d44a0895107f20b8c75280fd0e462274a5c9624898f088c0418c8f04d639ac1298cfb09a612b455384f487f3128c1fc4223844657aa1fcc71529d50f3600494fc86cf0a2c1e642bf873a329a111c8b3095a224404185a729b639042638827085e11746a7885f057e2124a928e971bc20f5c15582232b6255b47838f510f562164ae288370586475a111c42f1c82117470883a71a9e3784a90896511ea0aac5b68b69095a4d1c646821109a63bd4a7e874b040e128c38b80bb10ea002400294af119e088c16082e7028a418424b8ea3008a52e41b387230c9d0afe7088d4f010612b42d394db1c82366c1fc82bf090220b4ab695a125561fc409d959e905b366c2508083095a169ca6d8e41074e4d1c6468ef5017221d482e80d50e4e3a449794827895a536c72084f709e60dd426984d1268e33e46f0956d1ea24aacad782090fe2366c0588e1105d212841d394be8b4f12b49c88c0909a6099427984f5191a10bc51383752b6255b47a895a12556384442287f11b3604ec0588481079b12844af43c7878e09ac12f8c20878f319c1298cd2874b1d2cb0642ed98b2094c66242e5996e094c62742df9856094c64e42ad995a094c621428d97560994615417f988609945e040b398b209945eb4083810602ccb15417b896a4cc2059c08305da33ec7578d5107220b7c25582ad2ada21243f88e9901663c1ca9292ab29b63a946f180b11a12584a059c8491d3217e4ab687f12b621cac255820f19f635441c88b7116ea01f47098c0b010e112c05982ef072e134424b83e1074a02c4063812511da23dc4f6817b1c860ebc4188eb282f7060495640b380fa384c6a88c0b0896021c2fc84ab19f60e445b78b731bc652740718ec502461ba436f88ed11de23c4932899f121a24fc11c859d0b4605fc0bd8031016202cc4638231130604ec0f2844b0d661aec172828d0a2d0ab616f84ab01063abc6a8839100fa384c6ce956d0fe20ab460595a12556536c09d80b12aee390a156cd511b3a01f4709844b010e56c4422872b051612842558391055a02c4118813b079a25744a082e485bf020c1768cfb1d5e35441c8807d1c26323c25184ad078e212474c85f9141a02ec48c88f312820494090808701b2038c6058de305de0e5c26885a709e20db440d842f08b60aa4a19800f000a0344a7f82de878f020c75782ed105a01f47098d511b3a0a2c25682bf2906323c67d8391104e39ec82380d5051612b4251872725e622743f888450616250c4a3894b24ca24fc4ad925d05be0f1c11082a9074a11d41d386df1c8608f422d81792745209e03e8e131aa236741458cfb1d5e0e446f1839d293a3d14413482d80fa384c6a88d9d29062712176c0832c5620b42e484d3105a020c7578d51072201f47098c8f094621241768e98905b020c7578d51072201f47098d9d051620b45c383a31cad2e1e4168ca7154f4b2c1ce482d81063abcaf58d511b3a01f4709828b290612b415f882d138b0ab4605482d895a3bd4a6d8eab10ea390c4309146855b0a2c1c88087089620b2041c07d01060ab21a8c4cd20b6038c1a848eb817646bc50645c99ea2329a265c7a51135101e26991108107493c459808287c308c4901832c86df038c7624351a9b224521a0c4cb20b503ae0758bfd170d03ae09f8340810703ac6a78e69010617241a8956d2b621eac39580eb09522a9c6a7807d089a0dbc78395a124f24364a9295c503e6480c16187d91e450dbe653820f01d612a45b68b6900fa59d41f084cf09e223ac17784971076101c1b748eb99f21ce42668e971bc24dd482d8ec5124a23cc08e80b10b3208c49018881065a3ffc9ae90b486a33d44075408381d612a464684a3154e3a5c506891324ca020c9c98cf9099a33e4075905b2a4a3782041cc8d094603ac2548aa71d2e28344898963129a49946a78375072e3784265905b19f21d2c269844d010649d49e396708107353c22684a31d2e283448992650996416c67c891911e602ec38b8c092cea0d4404188eb02391726a9296008903353c1458d9a878b5394aba93bf1e020a7c2e44309ab2a13ca15fd4e52aea226a075c07d078a0ab4459956d0fe256c442295eb289e0fe46cd844d09420a2c0759671074e0f1c4ae894914720c2a075cd9b051601f4ad894e52ada12ac267848129b6133c6cd828b09422db45b487ab0fe201f4a7288450e5612ac10783f9181259d40758cf9099a27141858309016202f417382311d2e125c3fe83af07624ce48898169057d271667c8d9b1286251c932895b1d8656047548143138a3a8a075c4ab01d63f7a240c4ab041e0fe41ce8481194e0e949ba849721461fa47bf4e57ab62539489a482d905a0c2c4a3893f05c920b641682e51dfa5722240c39d194e12021e2c07d1cae)))) (q (q (ReplayFast.packedGroup 6 0x15148f94d75a40a15149034d5799e6409a6aac7770a79354625988a09a9f005c00480d29a5704cc0b7432f85020cba692c72b1141344625393789a1308447b34cfba7ae495267cc49f044133ce910854524610cbe142832e99a71c3c3868e528757186c1d54cc5a5ca146c90087b107d132b63959266993b1e943d483e499271e9c2904c8f98d602ec72d4c8d90be315a5b8cfaf1ffa044c8054b6f84da0984607428d8966572c450411196de0a34999811102363eb25b7cb7116dd170e39385c2854705bc1514c1181763042643c7af29a10eae1d5914498cf124c07f81071fd53166003800501e518f631e94f484eb1d247bb84e10d124c52131c26318b2098c5c88269182d098e13a826298b309746ab4c4f8f5a146a621c7ad1f3130ae07f80f91f552fee5fd8c2b188641424b4c6b912d1310e07a8fea985703ec0808faa984301ac604c03d01312ff60b1823c97f7425c818810d1f6d124e848849322c12f5e05e80b9183525a63508968978300f4a4a4ba38752527a5c3cba3087a2e925bacb75170e0b3416d8ffa970f4764167900e96eb46d48d482d51fed2dc65b8905102163faa5b8c11302323eaa5b7d16121d63f8a5b6c6a10d5639725b4c53d0f0618725b3c7a90f4a4e2c198832f008257f2592c2cd22692b8e05d8c32955f184c48185cb0d192a9e4af8a8c867f0cfc19d9156951b2a341bf837b1a052a366aa83891a19296e1c1838f192527b635c89ec94af130ca904a198e9e4e324f6c6ab17c1271638185ec92d31aac5fd495f87160e0c1c78cfe92bb1cbc332494b801e3e524a0c78f0f0a21da120c737030e0902467c78f0efa21623a5c4e10e951ece3918749259a226444f93170906205c4574771817e1fdca9f45a788ca13ca2afd071043243ca20dc3770835132ead8955d2ad9131e21784f289031fc4ab6441b85d20d2a201c723262e22720c7d3450f864e720bec84b02f9020e3548183265a3b0a021c0430106063c20d807d2b5e4e32041c41b0106100c26d8d6309be0e8455780430e921184ad8956d0f5647ac9a287d90f8a22a2201c0430972100a21cc25f196d100e0418043041e4a6c3a488af080622b214fd3bf053e08a2205c4ab041e4a6c3a4840a8837020c3a4804309561354107929b081722b498884039022205c1a6c20f06990ffe0c19660845b08b442c434d8e5656ea176c4d52b650b96015855e85c712acac242df80ca58e404b42c9818a125a156c60b27d9088e49f95ec832f005c1d79476831f010c04180b389c2083c25c80b2826b031c0ad822881d7105c23140c5883604d2059d29b2c99010e0418223018a02cc98383c71d7a035c3a684e124fa4c543e592752b7e0b240c780eb02fe065c2638aaf10ee4ea43bd963d0086169c23082991e45010e04180c501660f1c2708223260e03ac0bf8197098e2abc3a692751d7a035c3e595bf10ee1decb1e883724fa4c540c793a928a2010a146d3331f62043c8004197818a02cc1e38083151a0e820bfca5704d62c82075ca5b04d62c92059c0c50446020c26a84a909e6549427a842f06ea02cc156877105be536cac682ed05ca0e9c26182ab01d605fc4b483ff10b62184456874519e6094c643417f9282254417180fd069903aeb1980828167020c062822309521354279952509ea0dd42178ebd01ae1d3493e931510b6202406c8179082e03ac20580b302fe0aac1a6950b080503ae25484d509e61d3427a840b05190316111808300fa03140758481155e344425b8749089a456c0cb84db08c1065e457819722c910c68258fe301ea4242021c4e1042210c475e80d70f66010c21c91ea832f58f435e84ca8087212425b80d71d7a065c75d85bb0922010c19786bd119d010e25b88f7001a010c692833291ef4ff415287af1135233e791832d105b00e49c247b38f9613843a6882d110a108412745a783da4c52240c0eb044638fc04143d1807a0252075c083119e01f4111808309aa12a407583210f6503ae2408223072e12a404184d5018a01f442485a701d6587c2328749262222b43e5881108160f4484d937522823ce48a9929b2b760b3c71887231fde17e471b81f303f2462c87291910c1615bc311917a87a324fc2ec87b707a2462c47b83152c45102e26a88ad26221f2c2548211262a3bd477d92f7107e4ca444d40eb81061354ad9848108b6020c2d38223109212a426a807d10d61d2498888111e724a6c20595bb20a61c8c5b3817101d6439249fc017002203ca47bc33526ba3fbc0869049208d23c6946934a8f67564c44d86f50e461ecc43c88ac8903020c24088cfa5920e82463c4b7113920c63a485d326211206041822307af12a4ac242238106088caf28481260e0f1c1eb927d04223af406b874d09c202ac3e592752b7e20c426388770ef620fc24b84b308c20a844638439051646aa463cc4f04d637d2418ca8d073d20b627092b12919120611180c5074601f4af294590e4e34442409135104f5394aba8898890312041458ae28e97084494d94e28b4f1354256963d0f4a1e8c44d422381061354256822309e904d609a83d0898f34ac1358c2a87af35d41358c3a87a320fc1d942238446020a1e6c3a706cf131450c4223a5920e72041c08304462dd45b883cd2b9a5684955836701820f44605815107ae39ac12f819519f50f5e1e684b90106) (q (ReplayFast.packedGroup 6 0x1cf438d85e506c6008c94647bd917e010a1b5c93d132d0bfe3c2878b103e0bfc37a873d00861e2c3be90b72a4a201cac942ff8f0a1e2c40f85d70a0e14242f2836b06c60bfc946871d00864b0c85b45d78f0a1e2c40f8a4d0efa175c3de86070eca181494684890fae227ca2b9525148e3ce284bc5070a0a4b323eac7d51d95142e28485050a1618d431e925894cf050475247bd80861e143c5881f003e1e3c965909709a21ef451a930f041e12ac27a958d29b60d5c1d984968f7b29343c58785103e175c3de8043249e299a3dec7270f7a4a3284bd0b700852d6e3c2877d0fae3ce23b8c4a50ee1171628485050e5203342e24b3591b608fa549c8bf16952936549924f0bae29349998b3495af0e5c8794a93949a547402187dd15ae2d6c5494f318a121414b4587270b892d4628485050e4e2124b4585c495af1e2c3c28a4d103e4b2ca8e8043146a299e45a801b001a03443c5877d16f6299c5a890b50176549440391ad15ad2cf62ff85f716952cd6a8e80430fba2a4e5a088b916792936a8e8043149a2cd4130951d1526010a51ac26d04c228d25adc6032665293693e8a4d0bb24cca526cb352a3a010c3ee85ad0e9a493c1368a4c966b4ce459a86031e622d6c8c44f318f0a1df428385050bde425ca8e92ff00852cd6a8e80430fba3cc459a85ef26653cc684c933f0bb22d6e3a48f31251a54745ad8042952722fc549533f903a4264a8e80430e9249f499f8eed251a2d6e35588bf0e462d6a84cc81d2312176493e9099267f547402188bf15d141f6461907ca673547402187dd117e2cf2999c7850efa141c2829096a55f1c4495753318bde178a987c26104e628222f1c7490a0e0054284801b26a2178a97fc5ff0bf62cf2780c5ff1e014bb67b9814120bd4ba629f86dd0fb94b9e25b889ea493084492452cdac063ae2957c269255d4ae6388826d13d54ac61678078a55f1d8495b895282c7058c3b04ebb89923aea956c13f03bd0dbe264836ea51749946ce4ab3917e2aca940c71510964a2a93ccd3b2a5a18aa6bacd75201d0f9e25383e6a4eb007c00a841725fd49a627095bea4bb268c2d052598e46195a92bc3a7086e21841b3524f841e1cac94643e78752115c1f352378752115c2678422966b2cd42fa8b3ca2670fac0fb83e49e8b44cc7a24efd84d2050477e51cb82f206ec12780d9023d46d61368760a0fb22fc5954625a0fa18947524ec18bf23b02865c71d0a12142c86551ad8fee41528d5d0350b590bfe00a800d27060bfa8d4c71d2a65455e2ec876ea28b22ec59e50cb8422432a54ccb310a12142c523825f0e121d0454c4ae99526038c57451319526094c53051138e82442638e876aa20f0b2c8f0510589a652ea879c4d126ad43ae3a090df8e3e1daa7d8c79b1f61436e38e93d2a1971d0438447dd8fba003400a853f013142de85a8b2b117a2dea85ac8c5216d1f762828507216a1f74679ccf30a96154490a50b98a86405285bc8b9166142d63be87850a7e42d43eb9026a16b1df43c2853f0a0e42dc2a190b4a16f141429f87850efa1f5c80a50b58fae406a1e5c3cb22e92a6e39e8a9aa1471cf438447dd8a7e1e143ee50978fb215fa830c917135a18a282ec19f254d416e39f928c8a33189428c440d881a4d9a826c7770f02201a05ac069016941260298029038e0b6c04750358e821daa7ded0351f7a3fb407f90989f7b04540818fbca06b42e480180fd22c5366e6cd90048d9f166436740318f3200c232fd10b0eb2442232ec65d220e19848c3465d8cbe197488746538ca254f432949558a8225543084517806e145a7dbc71d1f6d36c60fc809a8ac7158c6104031806236c233dc3ef0cb619ea819d2b90ec1074602b802703a2023a800c9551e293ffe139876090fb21f4001493d927a0ae27fdd1c72bc227f27fbd295011d1f4e3e988709f8349048554dd5a8563d4a6dbc5071ba926164c294529b63166c99f49f19b6221746db43c7a5020f1a33ec5670cfa07bc4f84fb7895a22727d8c301266d30260348c089f331d9433a4f958f623bba114c4ab04510a863d4832105413e4e0a0919f1ee53db61358a0c9ed31d0426993149ecf162c97443db87ba0f6a300c2cd0c012f36033803b17992416970852c872b018c19e8ff5120a0e527b2c065012d3d8618f92ec9ebb196c7a9c7c126e13d1689b914b059e3f9214bc037052d3c760458bf09e0317ec2fb8e74858b01a41624eff80223bfa77ec21d1de74adc3b04ef1895a226a777c7190d7e49a275dcf4f28863b0a759c607264d1ece2c5874d04221ecc06b8ebd10021ff440b88f09d63137c45543238ffa0c8a757c80110a62282755c06f25f919a639b86689d4b1c5cb374ea3a06a472a5d9c0291765378612d8de0848313141204e99895641a2748c2f71ed13a2e38c8eee878700cc1e14e7b8f4a4bba4a9c4a31ea511fe4a9847e9cd31c74a604e5d806e48da5dccbb91d6533762508cdc9caf1284aaf424b89fa092a721c4a51de138de03a95888fbb1df43ee4221894a0882718c483084d384e004800529550eae0a983aa8e631cc4399872f19ed041608b81051f81378e81280fd219537862608ec29b6701cc9d04d9d81c6519a633c7430d19271637e89c49857003c00280ce886310c46158fb7021640c2621c5bf1885124e2498c671f6e046484b4d9ba3e2) (ReplayFast.packedGroup 6 0x38c84d4b018e7a2c02935d2cb09a612ac27a85c907394926255871f29ba492492a4159a4d659740ac5275916a3912936c84b0c55496643488650f25493e98f8e38a4933da47b88f08a3b302e4aa795c2a0fb134c31b4e859d0a41f476151d58a66319a00fc2ef06da4a6400f832ca38b176406b51ad8d66114c7c94d9184b61a5c6c8890b1242378471e86c51c56114c8d68c5b093e022497651adab4204ec04481e49b231a5c12d88f5133e26ac8cc8c5b2b464aacad095b12ada17bc05885b9027621143f88d911c65462639f84d51159461612c8340a2d302c492f51558e8a22a28a2c7412832003498a51319b3a44369648db4a1e7096c26090e7a65a08f2846c73f0ed61a5c36386d11c7a38ac3078f6f0a1e4232865c4b3113942de29985e4a16b1cfc38e88ad1dda22ba853c71f2a95426638a814524f1425e0c1957aa11b189c83ec9ad12453d2640b88110f250ca601482cf00aa3d2415b431986320ca424b43f787ee0fcc8eb505ba23a0fd488b50559dc64232192c325095a0e8a828c2d31fe93dc6052804100193cc69358483045d3c1603281289dfb1c743a084b924aa5374ae69419262a02940064eed8f96227c3f281768a2f1e8431185169d9f1f943e687929bc7463c84f81011fe104160828de29a2f1cec9f94bfd8e662ff43b04d0190ee2e8c4384cfb808a310c29187b111410036006926c8f6700343d94bb9801a33ea146c00d0519100e0068402834300340d04195801a06525d0c00d27e122c600688b096f70034b3641a5801a0692409c00d102510fe006843e818700340614b5b801a59525a8c00d26ed2d2e006967681d300340744b41801a4ea2072c00d01c92cf60068f7082b300340ac4b31801a2ee2595c00d26d12c4e0068ece834f00340d34ae9801a572a568c00d2a692ace0069316938f00344e34177801a05da3c9c00d0f2500860068020953b153c3084a9b864e4e5a469c04711a52a669ad94bc952749fc5ee826518bd298601f851c884f429c21382c080a700a4029808e949b04bc0f3803b120d291e1828d00946b010472e4a0580d204a24a0ca6914de0ddc53648cf8eee21c23eec13325221ef62419254843b050410e45c78b8e2a74995478585160c2a24ac495174a11245d04495889e114c68b401f801a1ebc9b4401ba2ca3fbc1699152801b233c0068785003623045bd401b916e0036006801f0036281458987dd1282010c36387bd003e12545984a09935a2682502c00d1282010c4fdc6d12a391ef639f87bc892b007c4598b2a801b007c24a801f001a1e1438e90cb153222cc00f93a4801b1cf438e87852a3a4a343b6800d212e181c00f8b41228a2c4a3c2c01b1cf21e124f2c73f1151250600f907c919f007c24a47d5a63e1b5a172c2db05c91ef645788a909b625023c7c4db115d0cfe06c833e8f17198c8af477da95e41a236ec74d26210b8626782e08a13115c9784347a2b246841a3909e867f0cfc8b4401f803e010c00d95790a111ab622b8f2c8cef12947b942e188ae0b822f0c4cd1d85005641a8496801b00540068579012d175e9fb85d705ae0b2c8ec45d7a3d60b348ea4309861213da284c8bf0bc1141e26a88aa8a0b07e40f68690803f006ca8e85070a12007c3b289fa803f006c54d8fb7095a432c2eb951d0efa1e3c3b1928d091e13cca58840f1e72547400f80150a0a1b443628579035a19dc7828a048a0b52c400a800d0b5a36c428385050fa919de13282531411180e3a085e389b24c522ebc73d249d142e0fa925489f73e7c6f043b38d5a3bf217fc45d20d1006e17f801b0766010c59e93310e4e49221d9c2ff003602de2f795a28037006c17f80b70e3a4a843c240b7816e125200dc01b0f161df440380b7092a2df417f40b78bc6006c3c5877d016e3c0c5238806816f0bfc26a95b3149a0bfc2f1801b0a16175c25684d5016e13cc25684d5003e1e3c22d845d09ea0e7446783b30cee227205bc043146a12b4b45878b0efa0054b0a86d725d21b7432d867f1e5a279405b88070c063cc205bc50709f64bcc873918520aa44348aa8a930f7a00b405b8061024e09ec8e28f52946b13543c78a351e5a1d3475e93151df649d22ebc01b0bc612b43f892f300862a4c3de87f70bad1ef645f8ad08a171ef42f1801b149a142c0488a611566010a530ca4d0a161c8cac9878b2bae291e282968b25b91ef63a482fe8bc7178c17f401b85fe006c2f1c749249d1716ad886452b41125683e804280370bfc526881d0b8a1ef4523878f09521d2426a88ad14c20054006801b09e649d404a8f690bc603cc3b2860520b6034424a8eb8948f1d2426a88ad09521df43c784f328de291c530c6c729b65052523c74909aa22b42838015001a141400d9275012a3da42f180f30c0e1d9475b87d520b51ef63de8a470f091ef686587850bc6181c5ad45c58f7a17123c2c71d20b517162e285d794c2010c17f826d001a006c2eb85e324921c9c0688b4b017641422ebc2ff103a1d24530804304da003400d85d90bae180c0688b4b017649f457490308baf1e143be860b0fae1c9c79c928c8b8b0bfc526881d2b4617643b2924920b62ba48988eec85ff17142eb85090a0e0bfc2f2873d008642642f0c8b516f50bfe17f85d70bc2493c79845c58bae0bfc2e28b50a1330bfc3c2878b103e175c28385090f7a))) (q (ReplayFast.packedGroup 6 0xa16005801906ea2ae419d832f01a104f639e871d0efe00743c8828705021dac3b6813d0d8e1b3430e828514024c5c10887090b9e0934a2a889d03d607c41f1885894030a1438e873d0ed604f436687870efe1db430387d70506002c009879105023edc54f8859013211745ba8a3704a629a2142c71d0e7a1dac09e86c70efe1db430387870fae1e4414281ef03f244dc43b85c3a33a220c8b942858f0e1cf438e876d0c0e1dac09e86c70d9a1dfc3eb828305024d1c1428a9f2b3654ac5348aad15562a8c55a84cd147d0a1614082830f0e1dfc39e871d0eda181c3eb9347154a2304558413d8e7a1c743b68607027a0a04141800b0026025c3c3877f0fae4d1c5548a0b01123fba09ec73d0e3a1db4303800b0026025c3c3877f0fae2c042e1878d05060a141438281140212b47818a9f027a201ca928d3d1e22125c275932d16ea09945054ab9850a0a041ba813d067612dc196413d850a0a04256832d02792a7e1088fc2951322dc4608b768b87002c00c80cf01a2201494b832f0efe002c009801d0f221cf42c58ecd0c0a170c32085210d8a156430e905528bd29d653a8a7904ee2a2253ac26104be2c82538c5f70bfe2d1a531caf501c6236a51dca3b14ba202c531421f893e1c5c10f4a6f8cde1872509c4af07c50c0e229843d14250c0618190470602412a536c37909d1229e10888a6947f061c7634a2d8302283a508c6a921e5283e3598f92917b22f45bb49418172086a453c4e1253508ae395822a86774cfc593838d157d04f6536813d1f92134426784d509a61e1c009801d0f2221cc19d8ad3152a2bac51f88a72a6e06aa453c28307ee117455a8a7514590cee3c88fc909aa133c3c3887314da04f426884d309760a0c009801d09ee11740d58a6f12821ce45078a9f1416217c0c0911906760cf44534a0f85060a0442f8a0f1422060488a82cb2231283e14183770556283c0c0911894df29c442f8a6e94eb0aac0c0911694df0a0c8eb911d055629bc0c08a1094e329a4505885f030244721fbca7107ee416c88d43f787f60fdc8e94a71a3de0fdc88e4a6d9f92133c26a8b0b11662c1a09ecfc909a2133c269813d14da29c453a8a6f157229a209ecfc909a2133c26a813d15f22b4c5858aeb156a2ae6141828106ee0aac14591a4947f0df45bb413d827a3f242688a3f15762d5455c4abb947e00747e484cf0026134c0d584d1003203cc26a84bb0f0e1e444398abb157a284c1bd80e304b2424255dc28301c62b641bd8abb141e09645fa4ad9a16643041fd9088947f2b647e484d10026006426980f3027a133c3bf879115b62af41bd80e3212242fc12988591e0e28fa56dc7911f921354267878710e62b6426880130032134c07980e315b60e1c1bd8acc95b7217c8604ad99f921344009801909a603cc55c8ad9099e134456d84d50f0e1e44140887310be2d741458a9e96bb42c48d88103228d2d5626784d115b62b641d384bb1422060421a8b5512ca541a5aac4cf09a22b6c21a83a7094225641e4813b027e568451d4af58e6609846ce413d9f9221147db84d5090604f444e8723116a2be44258b5c827b211457a884b027a2d527e5c6cb1d653f261428287095a008c24b432f900a12dc1974fc389a612b494d41cf8e362c020d9c1b3039e07640ed8fc8836706cc80681cd1f9506ce0d981cb21e107160e28fc30382072c86b4fc3838a3f2c0dc8fd8838b073c0ec81c51f854ce61418013003a0a1c0d695e30361280699c8a0114294ce61388265148528061358a00a62f4c5c99c8a78a68f3fbc8a982cf22814cfe1c5839315994ce61358a30a667038c5735331908a0f22879c737030643ca0a5c00b0032033c424814aa65b1e1c3bf800b002602643ed8a36a62f097c1298a42946f0a0c1408b75146d4c3e1cf904aa5ff083c25c929aa26f1e1c1418791050e108c21484db10e12c96592913693bb0dec4ee4303860a0c0c89a52b194ba2314521514ba562453a89bc283050244dc8a582cb22b52c961418281164a452278dc3a71e3521a659e930486e321a48aa401f89ae0bbc1b8820f096a125c1d783b1003e03040638020a5d302f405d8c3e86db0dc4595836ca59b003c00280d0a543134c3a0965d1ed23c2410884ad1e064b0c279913d002949de0c3843710c2131493b4ec78d3a3b1a94cc717028208742878919122e268c4d6859f0dda18a2720c4dd28310c8e17b832292af364472089572523230c710518589ba45126c8c9571c423644846c8b71c893646853871f12ae388458388b71c8a1cfc05984b92ada56c466390b5108a097c26f8db5255617143b68e390b7236447198bd90e264232898c5ef279d255e4ab8a2709ee3d44255830892af56c439584ab2262390492a89930276537c05888452ada1fc41078deb230a13cc27a8497283a10bc1ba82e71ad61284693830d0516255a8c2d29109ee13446da842f0e5612ac8988e4124aa04ec58389c71c8a49ac66391852a262f628c2c259230a248c486873d0ed61db434b860703ca0224715529189a236d4ab691311c82537c6f5872b0956495409d80b12b6221143f883751ea235ac25082e9061a251c4ad95811a4d44c69358cc704c24aac05895a102761cccad888452ada1fc425588b51c8a1354796952909ea1624898842f1ad60dd46f58e5712414a3677688aca4f3) (q (ReplayFast.packedGroup 6 0x461c2b8919514a6443c159830121d204bc02a8f3d0662238c086808f20b206dc55f8f0d274206c426c929a866346740de8ff10596156c8c382b3291d0c068ce81bd1fe20b3c8ca80551f810b2e8ce81bd1fe20b3c159802900aa1e9c79e8aa9021a416402280a50b7a148428f80210b62185c384874313ee461ca4788e31256023c55f9195031a190487483c323450ace3d385490aa6461ca3c9194837b019494e405f9e7a06f48c383011fe2017c8be80f98d26467202fc0f9213e00dc1808ff1037a461c1658f3d0662463c08990590072017c7d88bd500060bec9cb85c10b660acc8d08add0a9a46748ca8675288d0ace07c909f037a177c8c3405f81f2427c0de9187125649bc02f85df2341017e198918f01f2427c1808ff1037a461c16587bb067a2b747fa82b30a9a017c1f791950cfa443a198c0f9213e06f42ea918681f306f48c383011fe201ac07c90590072041c8a1918e860306f48c380ff213e175408c918e841751b48c341bda33a0c040de8ff10a9215148c7917d13b22baa0dec3010a7e46743e08063059606f48be80370f4215042a1918f232a0fb48ba820b126e4b84a248fb117aa14b482c800305f6468c2dc904d27c5082e7fa820b2342176484f41bda33a1e9c180853f007e148430f82cb0662463c2a39195266a0fb49fc818d221e45d48d190e90066049c0de88fa8663467403182cb123e27640019059052603e4495909f24de3fd42ec91a0860346743e0806305960dd41448adb1fe21b3c8c7857b079645f448f89d900060cc482c8301052624ac93782b5070e360a1e5d19d15b63fc4367918f0af6149416583cb149a4a8c8ba4adb8232463c56d8aeb8216416256dc029233a0b2c4ec917d0f42523c495898301fe4cdc2c6909f05f6164c56d46cfa33a0b2ca14909f00ca1b3c82c8039291e24ac4c18e5d253a45f2367c2cb21524684367917d0aea34c43e190d315cf4f8c8d14a4d8cf643a4613818b125624c48ca933d25c63d4c415865b0c3e07bc36c467b8f82018c526893713220adc33d8f528797461c16583cb07da4654348865d1a650f2e88782cb07952b7616590a9230e04647f8811320b200e4341919c95b74e5cae680d495b345b4a028de295a7043417290591ee243a2566c06d00e2197255fc1d3039243a47b8910e957b18547b34abbab4256c43228f0e957312e46924ab58f4a1e8c44c4ab188b621d24c2c02b13092ab6015855129852aae2a894c4954b002400281b0953f1d1454f4a3f898a28fa10ec71504392a8e0a292808a3300d428c4aa18a9642e254fc19f1b1527fe39989fe952b1c647e54a8f80aa414253cc03b227d29d635f8d1694e34bfc77e4a6984ce4662284c4cf0a1128162be8a0494bb1c9c75742978f420a5a521c49f1ed925fe4ab8c5a88ff25fc23f43f188da0fc251dc4ad1cd1065e109819687c312d41f0494b9296587251bc4b1177128c622194f09453110c6cb49c1841e27024ffc2611eb1229e25b8d18850f0a1c5a8479189b62d2a3c6c745211e0c8c92c47878e8a4964456433b917e0c0e45a8d52850b1d14116c4ad09aa05fa0d5c6130d8247520bfd28d2621052e4c7881d06462cf2067c37b14c500761d781912745006626f84968027007400980cf25fe006427083028033007406792ab008602c497f801314ea06ac26f801924c229c451440198026033c9558a7925fe06ac26f80191c0a34f400e8a75008612e43958ee906763e3484885ff0459033e0678013003a4b2418140cf8f0e0074009817f019e052c5218b270bfe28dc3c8414b819e34f43c3801d002605fc462814b045a297481880bb01722a82067c0cf0f0e004c95840cf8f0e004c00e817f050a002c00c81ab114e12dc1cf80cf209602e456688c5157d06ae0d58787803a010a0bfc17f04ee27fa009c01d00264bfc02184d50355004e54f84ad003a004c268929b0f0e28c478b4787802612b4268929b0f0e1dfc3ec8f38802700740218a9f002613543c68a9511722a3a3c6ca9f00261354534878d0f0e207c5188d3d15ea038c490909d11ea28ecae1814b206202ec55088b9169a21245694aa1968e21245664a6995d622e45734a3184da09845184013895a4a6c54f8d3d0016004c0488aa116de350c5344a898176298a53cd56d029528a63c888c5151e2b9c45ec38314c51e4656e8a79164e0e1c531430380860c0c45e8b268607231445c8b2c845b4ccc54741ab917e22d45bb413d8946283200ec791027a4bfc00e84df151100763c8813d097200744538a88803b08b43c8801d118228a200ec22d027a4bfc55184db0f2255b455284b90e3a230400e801303560c0c69e84e31b222a3c573818126660e0c845908908c63814b2f4aa5ab6204f2551ca890f21281e3628eb2845b04f425c822d2b611e463c88a07164e04f497f8aa30f22281c5f2813c942b0f7c2314a07827a12e497f871d0f1a1e1c00c8a9f09a213547a88d3d103e3b6c7744791827a56c438e800b003a1e44a7984f7119654323c8c13d097256c497f801d155608b43c8872d144e285459680b3140e2c945524a1591662c9a3c8c4b92b6208b450a87870f221714a748f0f163621c459686a910ba47ea116c77f0f2256941164aab964e0e1c56e8aa389be22cc5964a37817202ec55f88491629282e39f88ae940317e4197d53129f1) (ReplayFast.packedGroup 6 0xd94598868328ca02548c3853f0afa06448ca910f00c200ca017c57b13e900a684f8039231e00a401789e9230d00be8878059004a45f479e90ff228e1e843e4961907de01a401390e90a4a150401991950afa36c4017809a80671974125402f9e7a43fc8a3802721d21f248ba81ff005e15f45734029807200948be8f3d21fe451c3d087c92c3201a401390e9082645d4a6791870a82273c0f791951e8e00a40c5402f804a45f42a08f1514d600a64c182d7267a45b4a06945b2341009e013865b00523fc45029447232a29e432e40298096009c3e4802522fa01dc7f880290aee15848ca91870cba015c209940722ea00cc55592f9234500a618080771fe200948be80270cb627f48c385450f92513400182831e7a19742098073280e45d44698029006607748a3909f005e017203bc0270cb628142bd9447232a2f3432e4027804e013ea588e7b232a221c8d14027804a45f401387ef228e00dc209910f00963fc450280b5232a14fc2b4918700c214ac4c892bd28060cf2025d18f0096427ca02811922d9009e01387de80531f24a26800322ea00948be8f3d006600a48c380772a1e27f48e385d311a6172c26b91a1228e013c2a89195126a3fec9f1866f0c6a4f9c2428491075e468c0ba83c120b20cd4523404fa89a000c4108d3680531f24012917d0056151407f916d06ba2e9c8d087db228e50343d28991120a468a013d175004e461c2b2888d2329009e0138ff122ea1f2429280291d564bf4a0382c3213e443cade81c71bc615dc1018691177e038c5cc4029804e3fc402b853f22ea00948be8f3d006600a40379405110a234c8b691a1228e1ee4297810b1322416495e92e1146900a601380291bc500ce79e82db05ba451c8b68047139a3d8c1ac83d5250900a60138ff100ae14fc8ba802522fa15dc8ca852b1322265c95e88e91e322ecc8d19203228d009e53c8f3d21fe451c88780270a7e15ec2b4918f230e0184012917d0a56264495e86112896000a013c03b28c900960128ff1233a009c4069158804f009c8ce818d232a00947f885750052461c15480630f822f34887865d037a1fec1a3809f03e614c48ba899707e624f2014c0251fe23cf407c40259e7a467401491470066443c012918700ea0fb2012c027233a00a48a387ef22ea3cf40248033221e52b48ac82d5025e06348ca81dd0502152c027909f00da3dc40069059015a009404094d511c6196c937940907de06d412286490f6a15b4029c10d231d013e0149147233a3cf401380490066443ca569159031a46542a587ef22ea0b544ed91a10f864f34025c101231d00ce013919d031a465401491470fde45d40ee807b1e7a05e41018033230e1a4432e863922b2234c037804b17520b748b64033804e46740c68029228e1fbc8ca91750ab6479444591a280534674105919d00f600a416c82cf22da4564a02804e8053009c8ce818d232a152c02b8525005200cc887865d03923fda019c03322b2009c8ce818d232a01ec209917500fe468c8f2856d231e378c14194051ee23ed48b64033804e46740c691950a9600cc01487a700923cf452987c1221e014c8c789d90ada1d6c2d490590a42000c324879b05260c14017892b065206dc93783ef01ea3d0484f8339048a088a029c029004e46740c68053232900ce0148027233a06348ca87a70092420428f91870ada463c0199159059e014e529910f0202427c036816e8067009c8ce818d232a012484091871102468c03f91750f4e147c29f8413221e197402982d922da501401940538392015c94a805280ff1e7c0148bb307820b6c496405d9ee24162013c027233900b69b99158804f009c01694b100ba511403f405d8f4e51e2016c027213e1e9c8748f3d232a02147f88693007e15d49979187234213fc02e87b9029a276413c905922b2026401680a104f6019c887865d024e23520a6cf3d0d2650f2042c0270067427c03d8de313b200ca027c7c9279a378a025d09f1ec200ce07a9058804f43a4019800500da0194038806f221e3fc48c391590376049c01382cb228e012c8b689cd1ec6013c8ca8acd0a960c749ac8f52809f00147b183b5139a0beca2e80030ae2507c3da92e5298e468c30f859323421e5c410814d010a278447f404b804e049c0dd804f000a0b4c52991950ae21ed430f807f1ec61f0c1da91a1029a24e47fa4033806646542b887de80673cf4019914707da461c9149159009643a41988ff1004e152c1e5916d139a3d8c920831d9e7a3d5c18e917487db012c2ad89f721021c143da43cb8066451c1988ff11e7a48a48ac82d321d2074c01380550a961062198c5750fbd00ce874803322b250148b68331231e27642b6905902163fc401f9494867b39ec8d14331a1d200cc8ac940522da0cc408c94391fe10cc6a02916d0aea04647f840338066461c2ea816f231d00ce0de8ff1006605bc8c78331067a152c180433d859e1452198c1d3060352c48ca42cb837a3fc416780290f4e00140368071221e461c52991950ae20634a0f852121d2468c30f81bb024e23ea159d48f230d05be02f916d233a06f47f882cf00521e9c15982cb0ab615c48c3919514a6443c18090e9009204bc198865b1baa53541f781b725ae090c3a3810d0d1641643098f0d0a4618dc0b7433180be45b48ce81bd1fe20b3c01482cb0ab6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12e3a095aa808f473c8f182cf205100ce2598858806302fca1f8f42805f11349de402d89be282a015c6d11d6500a630986bf0d1d009ea9d8e731151009636293d2800300048ce400b87ba0a9a000c0011fe200a4874802b03e6027c01391590016451c02f916d00023fc401490e9005607cc47e802522fa15ec2b4918f230e4dcc4c88955257a000c2c685130b264f1482c402b805243a4005914711fa00047f8802722b200948be9175059a00b48ca802b0ad2461c300867b221d00ae0059147004e45648ba82cd005243a447e80011fe22f34015402d8016451c013915922ea0b340008ff1005243a401d88fd0afa4cd4015cd21221d00a601391590016451c47e80011fe200948be8029232a145c4c1933d0fbe15a402b4029800246cc7f8400b80023fc400591b32329002e0008ff127ba461c47e802722b200948be80290fde13e400590e8805322348ba400ba002468a000c02522fa00042a8854f232a52c48c74001804e4564012917d0052000400590e9005652dc8a3402b80aa1e841678a9880170004014800b22ea009c8ac87ef228e529c01586bd000500ae02f916d059e00948be87a10d2e01540158f3d2346188478c8aad1e9a260c4c681b703920bec182926f11ae443c82c8295025e01041da816d02e60e74112822706720d841ab864f0562125c30a83ef29950006014800b22ea009c8ac8055004a45f400080030f3200c48b6802d005e1fbc3bf87a5228e468c16786211e322ab47a6898303920c14937910f20b23dc402540318052002c8ba802722b20154012917d05a6017c54c91470fde43a2017d1a10002000c3f1802522fa1e6401391590f7600a4005917500aa00ac13d84fd1e763cfc01687ef228e0b3c01791a30c423c645568f4d130626340e4926f1192235c15a82b710660a541a28ce512ca3c6a017c02722b2002c8ba802d0fde451c1678001000600948be879900aa59ec1ef88590c3e192c4c281b72b2611a2016c02722b200a4012917d0002000c3cc90e9297a260c99e805515320b3c8a38f6120b203d484f810d00b2463a000c0290d2e002c8ba802722b200948be802d059e0b4c8a3916d0fde08d4150832121d241641da83dd0c46074c8d186551e2a26244808001017252845da402da34200a40059175004e456402a802522fa00b48a387ef21d22a64855879d11c6468c93783dd151e0a848b6402d804e45648d087bb0052002c8ba8055004a45f40158f3d00be1e848b68a9921d200b48c7802f20b203d484f85d5227a461c529910f03d200c417d8d31266d00c6036839d07460ce41af84ed056a125c49d8835132a3d72017c32700820e8c2dc839d272e134498e80d2805b00a4013915900aa00948be87a1153243a402f916d0f76043482c832700663e6c1ce4029804e4564012917d232a00a48a3805f059e45b4a58918f021a416401691a1005e51e48c38ee512aa0ce4a4d8002805f00948be87a10f46000c54e859710461f8c4c389e10ff100b68ca802722b200a48a394b1231e00948be86bd00061f7c54e85650566260a014c029221e002c8ba9195004e456402a802522fa00ac3f790e9037600bc8b682d3011e239495e8f1523460f6c5754029a32a009c8ac8029005a451c3d4802f22da2a3c9a291a0805f3d84a58805320b100b60139159126a461c005917503e200948be802b0f420b3ca0483ef08ca0ed48434029a32a24d48c3802711ce4562005c02722b20154012917d00560b54005802912764fa44ca8f57011e46540e3910f126a015a005c00b228e00948be853f0a8a4f2c8c34029804e456416a8055004a45f40158029130626344748f57011e46540e3910f126a0aca014c029230e009c8ac82d500aa01ec016804b0ba6378a016c029230e002c8a3802722b20b54012917d0baa177c8c791a10f762a3ca11916d221e3d8449a9059232a166401890a10006345487440298016451c140802722b20b5402a802522fa00ac04e8f412812443c19c83ef005a265c4748f570052023c8ca90e9036e011c097802f1682088a017c00b228e009c8ac82d500aa01ec6f1804b0aee531a016c0270059002e013915905aa0154012917d00561e8401782e521d2002c47288e3257a4b8499e8bd5052a14b41db83bd0066463c02780598baa015e9b99186809f468c3d282fb004a45f42c6859310564cf4937802722b21e8413d84fd1e763cfc84f804b28ae000c17e87f30ba6461c3e08f411ea623241a1860f12ee0832025d15923420d1c9294033804a45f42c68593004e456402f916d021a2a7482c800300822a6c080909e8017009c8ac8055004a45f401782e521d20b54217802b00f63d5c824808f232a443c0db812f126a461c019918f1bc62b4c0059339120e196c4c88f528067009c8ac802522fa1e842bb8d31052a14b41da91a327c61914ae2402f804e456416a8055004a45f4015853f0a8a15442a79187232a463c3e389350baa443c9f183f3234614b4495926f0562174c1a340298a8a0742013c04f004e463c7f8811915b1009e0149059004e427c67580fb231d009e0149059004a45f479e90ff228e1e843e4802721d25014442916d2342044c8c7857b289a000c2cd882513c64b8c9f18519234500a6012917d1e7a43fc8a387a100d24bf43e4961909ae0fbc01390e9007200bc0149405110a) (ReplayFast.packedGroup 6 0xf2e1e581cf11662d2232ec4cd0c430944761436181da0d821eac4cf2d050f2e10387170cf6188433784a907aa0f2c07682070e2e19ec310866f09520f545a987190e8219743b543d58cf603b427c866d07aa1a94354817914363da42d6852b29b62bfa337c0ed09f22b143378ac08cf703b411b84f916222c74337c6a50cd9188631091130cdd0f5644885030a021cd44dc83d48cdf1c5c103889109f2140c28083cb0e6a19b437986a5123a16b47a146218e2e081c44880ed0a06140434b865d0cda2d4c54386cd0e72288c37982510c4119b6448850309fe140439a885d1e950f2e44880ed09f22ce41e58a868cbb1a5c38b820701da3da40bc864f16a61b34950464f91221cd428c464b899e5a0231cc7130b3e2824314458d89fa13fc2aa40ed81da185c36386bf0d2e13f40e7864b0c9e16345a18a1f0aae26644d586390e3a3edc527947d108a04ec1a2458d8c9e192c07686170d8e1afc34b84fd0b1a28842ab8999133e195452894df016216843f88f028cab13f428080bb0e2e167a2c6c64b0b19193e32581cf0c2e1afc27c8b33166e163638980ed0c2e1a5c27e85030a023c0c7db87f1108a1632325c1cf09f2192c59985f91675192e2f985fd169118e638a80ed0c2e1a5c27e850306b30d6431340ed81da17bc39d843e8c6f08dc27c8b110bfa2ca2076c1cf0c2e1afc39d84f90e3a03b43b68623856a3e1444c40ed846e03b453d86170d8e285c39d84fd09fe1c743b6825922ee3c9c81740ed846e185c076867f03423af459741a1846e188a076c6370c2e1a5c11b86bf16321b1c50b84f916221cec27e9455262a03b4073848304ca155c52289990e3e49544d581a102760d144258aec8c6f08dc30b95c715fa084439d84ff0c6e2cbc42f80010aba19fc338917f28aa1d942e787088c6f508433f8ebc8c5f140c2808715292619da316c0e312290cc6261818101c60cc21e5c5f30e720f2a311c8b316510f2e38b84fd0a06140410380bb0795188648e8f428c2f1cec88445198a0613fc28c4237839e08dc4608b4884eb49f42ef82748c2b4a94ad1461189660d7a014c73b005116f60c38b05261a199a296c08528a90cc6ac38122846f0cc411b8f0e83bb12d492f80c124aa031c0ee4331916e23045bc4237916e230411b8b7884ab0c74a5a4237ab4617bc2de88c114be1c5c2968b630d2e13f428184ff0a020954584807f1dc22b3c42d80bf0b3e26744d289b5123a19ac3328cf902f208dca108a9084ab230427c85bd14be1c5c2968b63066228ac3668b590aca2a4412a8a3e86632d8c43084bd036e099c0c283310db24c7c57b455789fa13fc04485568c0313f427f92148b7b16f4366852d0d2e23045158b630ada2a442e0c4e114e116f627c852d0db2569410b88c116c6159457b84b915220d7c12f925712fd14b635f86c70d2e230427c84fd0a0613fc59d8a2b16b214b404487132b6217cc42285570c4e26ac4cc452d8a5a297a295c8a307de14aa2dcc51d0a3600146aa45b58a36313c3d888988b37503c314452d945614b45ac458d8b3a2824313456d8e6e0d749868de08acb159493e456982a205d22b2d1c52b45158624784890379156e26f81bc8aa7559492a453f840e23e2298c71f096a497c12592548a5f212c84c452d89fa140c38a814120c229a2295c87510c60002292c3a908b23d5228cc31d136e199a28bd52d1ee514564db8513935618a227cc607083110fe38e876c88331c749e74413936a26a2201c6cb0ed50fb625c81bc87ab140c27f885d0cd90f2e8e8859e8783140c27f88630cd905ae5ac816b15ed0ef638d92d4876f1cdc1ae89bf125212e40de84bb04b23b0a1b5c05f16be0d964598b5886c322cc5b1435f89b606f21aec50309fe060c3334359908a3eda1a6c4572cc90d1e253936e868b18b4370862e8687441c8e64317862e034a0f1c08703c6590c092433d81763674071838711b50cc67a7962d1e350c76280850311f10c06302929285fb1b8436f885d0cc90b963fe805885bb33ac7f642db887a110c21b8bc885b301c44fb42d78e3a2282165c74102ee4c5215bc71d056a227c44c848309661ec443c94c8856b16d46274057806e015a159c20f0fba1c22158c4ab20f90aa625c8cac80271354256872700250a8603e8dfe845f12d4117429389164a7a146c73d0c0a46f2031c06306d64dca142c285051a2e0c0a28bea851b04fc0a18c6e850b312c5e581411bf905fe3f296988027004c0bf422d802608b2141c01305090a06009878684f3004c3c6414b8026052a125c0131ee109160098868846b004c767422780263d22106c01324b1082e0098eec83bb004c8c241d1802645120dec0132169007e009801e82b3004c0ac41a780264922006c0130019069600987b28343004c51b419580260a320c8c01311e1063600984028317004c1a64189802636da0bbc013034105d6009819482df004c5d0416d802622c20a6c01316f5044e00981a481f7004c40940f9802610fa061c013018503d60098b5a81d3004c3c840e5802603a205ac0131681027600980e48137004c59e408f802656ea042c013034d02060098ae880ff004c568407780262c4a034c013139501860098ab280bf004c4e3405d802605da02cc0130f250086009802080af20ac3d0818880ab51ec44e40538dea4c52027c6350db1)) (q (ReplayFast.packedGroup 6 0x28cc45a8a650e9a0d66391822c863b22fc52f42fd8e9a004a0a5c4ff0a061cbc33389bf122224a4104856d04ba08f4582969308f21464385870f0296299452282d9149d052e12e969302962c645af8b4305b31d24009414b84ba08f426484bb2d26052c158c8bf16f1052e12e82b115fa2b7c58b84b914ba052a158d47d095604ec26381de82b31d3427084b902b109560768042834303b418e8a590342187c25c82192556310c979421989721cac67d822b0092220429187ad15710686076831d14b213f427f81a10432484c809806b0972596210cc65b0c3e0b620d0c0ed03420c745458a59043209543898b450c3e196c07682fd04e20ac459142fd81da13f436b917884ab1cd430f865b05fa095427e850309fe07040e585150ccd0bf639a889109fa140c1db851913520bf21a2c735112213f47c191790382146218ec8b504310bf60dd862885b303b436b425581da13f427f8f331e5609547924219834203b410c82d904e62a2a16cc21901da0b641398b7285b309cc07680b314b108660d0821914ca03b452c870d0e5e068451984fd0a0613fc75e885b12ba26dc46c89ab13aa18a43b08143147a12cc3a58a4f0bea297a12ac5590da908de0bc9420843313f4281872b097208643868237152e154c4d789a32ada1fc412a8b4f16f223141588b2e84ab13f42808a390b4908de386872f09fa140c27f95b12ada02cc42287ab0c4e26a44da8667030a03a453b421981da2dcc0598a8a834303b4281850104121cdc0c1835d136e26fc46c89ab1252068411e847912ea1c3402141a181da13f412e8a592b4204ecad88845068903b6076821904aa0b6411b81a106d6299438f94df28fa02c409d869304eb13f428185010c7103b610c8255034213e434b80ed0d362cfc8538a4a81db086412a80ed16ca429c52a4219834203b427c821916721abc10c825501da2d9417e81a10e2a13f4281851304e90bf611b81a101da05040a28a2321da2bca13ac21901da13e459c82d909fa13fc4cc85548433095410c873704ea0dac17e831d030628ba18ec23704aa086413a836b0e6e0bf40c3959b16190bf60d08715046e13f428184ff0cce26dc4d5835884eb1a740d0421984aa08dc27c8275167e2a043718f0904321a5c8ab42758342095411b869b05fa086612a82d9046e06842698219063a073cac68b4f15f602ec32a94e707f1086611b8f09034213fc7b481790e821c5427c84fd0a061b8c8c4827510b619ac4db89ab0c52176416c81a10c3e13e427e84ff0eda45fc908871b043252a483a431d81da4a8411b42fd80be2a5a12ac237034213f4281889106c21cd417e82070e2a0edc4d48419063a1a6c32782550c52189c0bc8863027605144228f6914ee0f9c539431d8e6a224418e89b7046e068427c8a811ed205e432783c10d3e2bfca818a1a88330d8439a889103420bf438a8207063a24841db8913046e13e411984cd0c4210642d68a1b160a34ec57f955b15dd106617e836103421c54103869b0cd90bf60e782fd06c21cd444882d9046e068430f84f909fa140c280871d1e061fc462784190d2e1a6c8d58b331e4a53b220cc2371f6e211478187f10e6a068427e850309fe140431389a9135e26d41db89a30cce08242ce81791ed22a1217ec361046e068427e84ff0e161c4c20c81cf149e51f47db813b108a0d144d489b505f910660d0871309f21a5c34d876f14964a94599436b80be08da16cc5ef083108de0d080ed046e13e428184ff0a022c4458e869b06d6285c16c8b2f11221cd42ab8a7b0e82540c57e88630cca26dc2c685ef00961db4522870b0a7d16360768237163a0b64597873506d6285c2ab8a7b2a062bf443181a109f22c4434d850309fe19944dd899b09fa15522abc209046e0b6459781a1039e2c5c389867a85b308dc0d080ed163a13e4588869b0c3e13f428184ff0a02568c2f782b70aca29ec10487372592181456f8b170b1a038c389899911f23dec7c582d91df10dae11b80ed163a0dac522820703421c540a084fd09f22c4434d85030c5226a41db8b2f036e187c36c8f0e876f140c28088910e6a25c21b5c1a101da08dc58e84f916221a6c1b589bb133618dc2ab436b81da08dc58e836b165e1cd40d084f916221a6c28184ff06ba199c53d8179030a1d042f1436b846e0dac2e08a7a86d706840768237163a13e4588869b076d068611b836b0cfa29140d08b2f15762c6233ec1a1046e0dac597873f16321c6433e8eeb142d19f611b836b03422cbc0768b1d09f22c4427e84ff0d4e19f453d942104ea0994044918122ee3fa401f93348cfb03b411b836b163a1cdc0d08b2f09f22c44353835d137e24a431084c925922b7a1b5c1a10cfa0dac02f8a650e3203b427e8683264e1b345178fb725424c7c3228641152e2bec128813f21c11a0e3418a2f0d9a5472341c5ef0d0626644cf86550d27073c5a7468389f22cfc0768b650d4e17bc2ab42558a0613fc12a467d834203b427c83cb16be551c36c90a68cdf1714a8643658ec61c7ca3e820f0dc6173431a41a183420d941e5c5c52a39068633e83cb034219bc07684f90a0613fc5288a4b14aa28cc352885d0cca26fc4da896d13e63edc98f8845147a49dc520959b1406113c447467d8796068407681a714a23a2c950466f81da1cd439c8a55034e2a1a2f1c5e315f9) (q (ReplayFast.packedGroup 6 0x230c73246a79f4a51840c446939cce217c70e46839d5a217c71e467d84d6097c60f467b874e10dc0be466d8c4e0dfc335cd2310be35322b6c56d1a1e0e446ee456d870e15b220ec41d107e4a1a333c6671b7e0e4c6ee466787060e1c732466584c217dc54446558e3e04d425a807724aa003c2b4464f8bf21402326c48327d504d625a8134801716fc0054639991a322a31bcd9d0c5f510cae146279bbe217c4f84419883233da310ce9510be38ba30dc61b017a02ec61c461b9b1202e463c46018bfe504a2fac15b018e08a22f1c3610472216c492926513ca25444bd84f9901213e21b0c4c10876060411c8925124649944a8896712f60d820eec71f03b9002e00587748b7f002c46845bd801623322d8c0bb04a614022d2c6311ecd166e7138e828b1b39344d992dc8adb0dfc6a5455985d20dec1864557a74e4b422aac0bb04ca17cc35892988aa702246e7453f813e14663ef8fee8a2b236c76e4513a592399a281c38704b202242fe83308a03038c09088ed11de49944cf94fb1b3913fe3038e4a89fb12c40b744f9ab2e0d3a240d0831a0111f62ff85f71d2511e64b486d722c511c60c08bfc8833217c661436589c2084425686dd1df602ac9fa8ebc85c353cc38f820f0e7e1b8c8c48773214e17341b28c190e110b2e1708db30a1105be38f94dd24aa010426c82cb014a506209cc4d52585014eb2d92832afe057437b80c102de014c245813902e90dae0608568856312dc0de425586ea55da0f0c74109a612b4950877d221106867bb85df0b7503b63a280ec82d71d1430987231132227c42980ed8906122414087eb115d02763d8851a80170954005826d01da095445f81a1013a05ac26a81e105fa3af442d881105022d8c5a4872f0bee0ac20f0c1e106d609520f0c16b09aa068404e81e10803204414041e184aa22fc5b182550e661a840f088bf013a03a458442b184aa1a8420c41a182d655e4076c0ed05620952076c8b504a902760b587770ef20274256818c813b095404e86ab034102760b580ed04aa13f445a88bf16f2027477887a30f5a1804418921a813b1de43bb816b095a063412a88bf16b222d45bc800b040e13f404087b115ee10040a282690eaa02747858f2d145607dc7c340ed8ef21ddc0b584ad031a09543af87530016081c07684fd116a22fc5bc847116b213542c9957908022bdc040958d2ce63bc45158acf25761eb4317860127f63e1a238c16b169212b43938801113d05ae0b582548833002c12a87110a0613fc819895c8803002c281852e87f3186442143e7915e39e4241808f0e1205363f3889e801703b4021814d116a002a1e0c4010fb1002e1e0800b08320fe21a2c4b907ce3b4c1a2822a88331cac3a4822d02d510063d287a315710f0600588b52ad21ae451786a10782288a1fcc6ab16bd0f9e02491e513662ae2005c255116a002a1a2cc431571002e0a6800b01da0d145b08b7301da1cac1418b2311822daa1d2c86d06ba1fd21a2c345029a22fc1d28b7907831c941f343a591860d140a684fd0a0614041fc8b2f16be56c41db870d108a2a5c1d2862704121ccc4d483c112e10fe61a2814d0e560f9e141816a87831cac10784fd09fe4aacad08f371e523cbc32186750b62156490043b78e8e441426992ab2b42092c98a43a58e560a0c1d28273145d0e9639582831dea098454b435d8bb61a521a2c00b16ca0d144618b1c868b053418ec72b0295055e30d81a302ae51aa13ac7450025002e005814d81da0c7452c414b8e9208b2005c00b029609d40a6956906b905360768b45068a053459143458e5613f4280947d25660f9c05889af13460d120a6c0ed168a13f41d295a102b6057c0a88219076e08247c18a8b03d605321dbc15102b603b41db8b7307821cdc54580b524f90f064da80ed09fa140c27f850112e2199c0bc814d07823ca21d2c72b09fa14044ce89a907ce0e941a243e781da13f4281813b02be18a45ab42758016052c13a95a10e5e13f428184ff0276056c0af815106ba08645a18629135226d4333817909fa140c280814d150a08241308f2912e109d6005872f09fa140c27f85010bee1c3cad0813b02be057495580b10b3e09d44ce89a113462bc44da895b08e211f44ae95b1108a220c1e443c184be2a2a1d2c0ed016202f411884b515910d76076835d16ae1c4c5a2435d8e1a1c3c5a14345890216920f0c50309fe16f20a5c00b01da010c397814b02d7230c45f8b28829755b427e8f072b424aac952813b0b7e052c0b5809d034322fc5ac416b9e521d7c7c0414b9e4a1d7c7be409d89fa140c280870d0b35002e00580ed144a22fc515400b8016060c04e8a33030a290426c83a4813b002c0c2818304aa0274461817914f62bf426c9110813b05e40c1836b09a6091c98a86f528fa4acc0208ca709a612ac107956d0b9244f41ce849702620272005c2550e5e068428184ff0cce26dc4df891102960d740b5836b09a63a64653842f06ea56c4ab680b30b921624ad092ab108a002c3f8813b0162077c0f08757068a2bc472b8ac2868b5684ad884fd0b8a19341a291b9156e2b541458afa86d722fc548416b834209541ae827302d50d861f8840082d713f4ad0816b2b622c642e2864d22f105ae27f85030e5e199c4df89112b4204ec0ef88c5088e05aa1aec14b14a20d744618a4486bb) (ReplayFast.packedGroup 6 0x31640b9433386661ebc19647ef9082125a3cfc5ff0bee34fa3c6c6c923a9176e1d3813f125d171e42485c711861fe4030c4b70e4605ac44e87ff00c20dc640b83708b8f05d4461879319a6171c3fc92c92ce61fd445f87ef19aa1fec3f945c7918605d43cf87f92636171c45f8df71cc231a433d8e208b8f1ecc98d8743041e12d439595b10e12571404791550bb61a543c685c70c224b5a3fdc73302c51e7e461879302ea1fe406b927d0bb21e7a3fcc8b5117e39b23cbc7972b6255b41b887ff01011fd606b8ebd10ca089a3f9cdc315ea33523f7c6ab1cc11f8e70d8e190a1e385a3eec39307060e3c68947db99ce22e467447c9916a3a9a3e3c6ab183a2bd462047b98bfe17dc63e41958e4e06520a6c0fb04f1023e0a6808e8f6712dc37b8619113a1b3c44f479fa4d2571c3cf428f807e509a118c2132c210066177801882f712d4010828f02b608c2066c0cd02f51e8e23182db22e1171e25a9254819b083c39480cd0b16171a3c6c19d03261e323cfc2db08c645ba1d2c74507491e761c1839317851e5e39584b501f2205c55c86f304160fe216dc2db0f2d1e6e3558dbc85b70b6c2298449178d1e66442877e8f2f0b6c5e8844f1bcd1e4e2ff85f71cb11e462218d1e8f1b0a3c955422f8d221e34038828f045d1e3637b93e48f0f184c633477f875210b23bec29907d51d76060875c8eeb17ec2fb8e768d1f1864347475d818e02123adc03b04551b564e28c6684ef067413b428f81820a3a367c80310b117d635586b918010ebe1d783b88adb110452b41f3ac5247b20bac17503e615a613682610aaf22fc6114277832600820f9c17504ee07cc3a7827304c24e4445c9529173d07ce13b84b529b617d4783875d2b5e1cacad092ab2a5222747a88151018254e427b802103ee07cc0f4869100e23ef213bc17504ee0984283c8bf19a905d628383b702ea141c245c27704e622d40598be882eb141c09a95bf091657040cc80e702ea15a46c045078a0e4e24934827704da22d463545079dea09b4139847d917e2e22205c8b517150d861bf866485d70cc4a92813105d621242b688bf0da90bae281833109a608442568ebd01ae1f2c17582ef0aae4532175cebd01ae1f2c19884d3042212b417593ff1df604e496f883f06af4ca477842eb82620d5c45387230e9e212423e86d706c2102c1758375117e352c6028e931d3e021c22a80bb02820494b2181e485d7035c75e833109a611f427b84170ada0bac8fa440b8e9e229c39183610dae0cc409883571d7a035c3e584d3042221242568877106e20fc7788497062a0c6c45f8e93017615b48354357917e3222098d5b106621cacac981311e0e4a0c1ab840b039e2872205c331026254441abd5b10e56564c3d58f072506216441b95a1095a536c4c992b3041e010c20584d109ea01541ab85070a05102e857849709aa140a098d5cd2b421cac19892b3041e12b436795932b621eac1848a2708ca133c27a839d0816010c3ad92a50ede171489d88cb081e502cae28131106e0b1c216475b8e56083c1548ee9100e029c3f294d68817140c3678331095a0c245138465099e102a367c331095a3d4427a84f7099e289c232467d966a1b7c2804611802200140b94601917e33d2281c8bf116a3ab223ec60108fa3aa21b0c9691d3a300a198c33106c2140c33e8c6504a63342281c33106c21844281833106c21b3c7328cd104b22f8cad295690eaa1854333d5b1143a55b2281c33106c2140c308c25f118233d2281c3310d9e0d84732875519a209645f195a51be655a4ad084b92b6201fc787855b1ea255b4ae28e1d0da207dc33387ab0fae10dc8f543618d9e0cc430886cf06c2140c05992ab09721d04108871d039e0aa47748d4f2d2a5154054925b0e1255a4015861d16d219e44e243618d9e0cc41b086118c2209ac4608c888c2339942b2875486c30cc4059836104e20d841b58c051176301a289d57d2ad513e6952876e8663144c30883310d9e2df427c4757888e04fcae9417d88923b440be88f508ea30da308c8c10a2739943aa833116fa1b3a1b0ce6711663992198c33106c24b2428984f88a071374538436186621b3c33385131d26377425f83611912127c52188f512fa13a445b8449087a3ab470786111c790d8639e836109f322dc7564361ab6255b43ab84b901660d7c67a8e3d01c60d8460295af0a050d8625f818106c213e411c47578892114c70795a51809144e460833089f32494932885b12a225ec27c88a886630cc473288b30a251d4e3f385e889ff004429e43319cca39542fc86cf0e3a199c6df875319a20cc463287170ee216c46b987f125cd0cc67328e5519a2038c2fc83311cce28e428a43318e3a399472a8cd109720d7c70e889f2b6217e41988df3086e13fc281cabb143a3c3cae695a12b6201dc7a880111196456a27fcdf31c3a10dc6688be3035e118c0c0850309fe447a198c4b906be38740de848d2b621cfc1078e550bf2569498f80f9109e2f8c10c88a91a02140c19887c50fa2392c03d86070b051d4e7328dbf0d9e39543a987559166399a3a9c71d0166229c63287711ae50eee2c780608523251424d84bf05d20eec672428f818e0082005c28f0522002a1b5d5a102b60dac95546f5907a04dc30e46f390061ffc02c46d59bba3224749866519e91b3e02186b1917e)))) (q (q (ReplayFast.packedGroup 6 0xa6419d87eb04ee15dc14ec4a92ce651bc3ec868b0f021bdc44e959307a6225a13bd14b1fd502be04985c7009a55e42548175015e0cec04b84f32792133cac540978122316425484eb031e025c9a3418f9f3a23da057c0930b8e0134abc84a902ea134cae381a309e6562c23282990625025eac592fb0819024e2e3804d0e8612a43a7894f0e061be404987df0a66179c2bb868b13ce2272049c04d0e9e253c2c88703012e02bc0c7860b012609dc3c6418f8b8e02bc0268ef502ea179c29985fb231502be04b85c7009a1d3c4a787030e8612a404f887b0a66179c2bc8c670d164414b2784cf082e13ca04bc5c7009a1d3c4a79579095205d438386f90676227c18a832127824d1c20682c0809b01342e384a9031e025c77a8c59015e01949ae939b053a0ccca9b82a4853b4c8c9cd832c831f01342ef85d90b8e12a404b8ef518b202bc434806526ba3b8c9cd80df031e4d1435e89c8831f1b243a1857f07ae4e7c33c85230c2606ac82e868a81bf116c22e84eb03da0c42057c04d0bb2177c04b80df0fbe02ba06fc6c90b01025e2e384a9012e037cac2818e81bf025c02685c7110a177c2ec817501be01ec04f8065012a0f4462c803f1d3215fc360829d06761fac420429d8d2e4c6c0659673053a17fc2fb879f0f722fdc7038e8d08aa128c976429d9082222a06fc04d110a177c2ec80df012e0f5c2e34097809a17640ba8097031e1fac8c540df82ea02bc2c385830d8251fc18940af82ea228204bc5c72636032cb398464809b025c2e3804d1c7e063a04bc5c70952013404b90d9015d036e0f681f92c62142a057c0af012e01342e38679254e0a7406d85d30a0a13da06dc5c7095213dc28285330a15025e02685c70952036c27b950908ca025c35e8b672689025e06d80df241e025c04f85790ba601342e384f708ca0bcc01e829b2582032cb14869085e701342e384a910c60cb206fc04d0b8e037c14ec29d009a171c25484f705e60cac1ed889a85e701342e382c11c7e0cec791837f07220ab645a8de4853b01340ba8430850322b4140867f1ee9025e02680db053a025c751429d809a208a065c4d50801025e9668743019600e42c890b7012d036e05780db0f86207c3f2956c81b702bc33c939f009a05d406d956d06562cac99d833a81bf12a4a8440db815e19e49cf8743009a171c25495b12ada1cac115823507c2082c24684f11382103c9f98858815f013471f85c680d3037c06d85be809b171c17984a902ea01a49cf8679268a3d44026831f064e4b34989833b113e226c391885908ba210a026c5c700d219e49cf82f3009a12a43a780af053a0c8444f889b0dee1c8c42c83ab0532008413b853b0f1a0ab214ec5c700d24e7c9a2867905e601342548175066a1f945958235103e1f2c19d93470a0a210a034c7430b8e013426a88ad102e20441068069053a246c98d84d509520a0cb3986fb27290a762e384a9074a0a7414d88f6874b171c254880306690c463f7878c80d31d0c03442f382ea0bcc9cf93451ea20c4418f92cd139e4c4c189d34706750c462e382f3273e4d1433c8743095205d418884d3099e13ac16092a706260c8419d889f27921bdc04f91010a661a52189c5c7099e0b04275817510860cea188c5c705e619e49cf84a906220c84279833b0122227c44d8f9d29490c462e382f3273e4d1433c8743009a12a40ba83350fca2cac11a881f0f9620cc279833b01224d1c1dc809f0622119488083d30d2a1bdc44e431188121a442bc83a485e720443a185c709aa22b410684a9263659cc2d340698952062a026c5c70952123417983150ff6013440f958d115d01362e3848d05e61fec3e78311062a0c4c17888172b1a1d0c45685c7095205d43a784f300d201341ac889b0f66279c3c6860b11433c048c5404d83da01345fd93cd268d01a63a185c7095205d43a7879f06b2226c3d989e700d201343c6860b231501360f681e90099222e45f888a809b013413b47fb86220c5417985c7095205d43a187cf114222c49cf881f268a14e43e58509220a227c37b870b27da1a5434585ef22021a5c9a387fb02c622fc68948b185e61234b3982808f9f0b0498d87ce91430c5417985c70952228440f88af913e226c39195c4914312342e384a92636169a447cbcf17122f6433d8bfe9117346c6168d270cf6351200fc39715ae0aec00f42dd833a5884aee849685ab45c48a8919105aa0b72443c72312050ece38883b2910330b410e8d4490f314dc3e286908b03161c2c087a726890b4e7f5916105a6453a436c03d08ba141415287e18ef61f82285c09f0e863a8c01c8099001e019c03593bb27da581428580ca90d358ec77a809e8bf71f7c0ba85ff0bf6337c93c8dc88fd717fc2fb95e68c33186443945e58c261fac2f2809690cb509c8f288a08fd700fc01d86508bcb019c0359522874b1d0c43285e70bca509434a83a510de1faa432c53327d90e568b0917f229e0e548c641a38e864c540d180b48eeb22d43ba4343868647e2431c48d09e9214e3db8c592a29210e8b99141059a454a420c07924120b348ef41d5a7863f147f281d51fd920ce88285c6905745bc7f582d5229d20961098932904705d42494813a59a5922160d2c72b1654ec1608e732c0d058e399816315e920362e687088fd71fac40f47fb994222e464f47f5927e) (q (ReplayFast.packedGroup 6 0x5ee461817a8d9322fc67346c1917e1adeadb8d8c80af0b5402b88b5117e4b2474d4691918631a2345c8c31aed186639195d102d50b5602b92cb00ae4b2416a80928bf72eec7a18b888beb08c439645c787121e1216ac27300ae4b240c7805725920b5422543b381760eca16ac0570e6601340d485f70e1e22d416a85788353177c26885f70b8e083cab695b10fe21eac40382f7068e22d42bb81a9117e354a2efc8b50bbd171e25688b509e615f422b85770d724aba2dfc1712075167e26b936e8b0f1cacab6904d05e515fe964844a8aa7230c66a444b91861fe216ec2dd18d5064e24a844b2779015e0c98057009a14ae1ce8138881b22fc5ce43b784ba063e45a818e85035684255820f099e0d1c412872c80af015c139809280af015c1408283917e3742140c2810e8a064c02b870f05060d64395847d009a1ae420685f70a160edc45f8dd68a1722fc622447d917e2f0a156c8a523250a0602b819c835302f41c48f5b11ba1e120cec8bf0559015e0c980570e160a0c0d440cb916a31fa02bc193009a06a498d805705061cac0ce82e906f6171c2df85db2b6e0cac48b87f112b6032c7788229108a0f5c0d1c8bf1c0d067645f8d8c80af064c0d4874526224c6c14183590e56142c02b847d032601340d4931b0e8a4c441ac82830e560354285805706f602f4174852b09aa1ae406588bf1846320c4bf84c3088606747788229108a31440b8857e833b20442fb87450fe24aec0d1819d18e60484092853301b201ec14085ba80af0dec05e82e90ee23d0c252832b12321fc44a48ef1060e211402b80f9111d015e7a188f513a6245c4ad8919134623cc05e85f70d723d6c2a98fff076e1ba471c859f07ae015a2bfc4a1074e050c76a86f08a170a0c395874506b2013428585230afe161c45f8c3c8b0f17dc05d83b68a4722fc6c943b782820ecc10e86e90dce246448b89a3135a168c291862a835322d42c3804d116a064c2fb84010126177c0d489ff0afa0edc0c741a985d219940c784d30ee2129419592b90fe2036435c959303524d04391857902f23a9c2218f928bbf22fc6cf45db917e31f22e3c8bf17ed16fe45f8e328b4f22d42c3c8bf1d3516060c0844321cd15fe45f8bba8afb22fc6484579917e39122bbc8bf1c29148e3f885228a773d0c05f954e8a5717dc4ff850b02c5148e4228ef08a171ae43558bb48a0b02f4608448b9b52254c622447f92fe3d0c6b54471889e4ab2232cca91e86308a206c0bb017a30c2200c37b070e367a1f0c04910c9058e130816287bb184c3d941d584d6280206dc67901b506ce0d981d487b7083c6ed40cb819655e21ebc4a30bb5018e3e08062868f133c1a343d18cb614aa015c71f00550bae02682ea879f01944e743b9872e34421d5c1b923950e963a18aae872b127423f433384c2298a196c2611179033e13080ce865712948ec43138e2246d2188c2511d75069639181a4831712e40c542f38966020444e42d5898a0b5216ecf431af10b5635c847085a722fc5f342a586f22eea14ec8b51b8909de45f8dc2845f4c7c6fb42298966215444d4223828237c20f4c8b517d1068e35b8553033b1c3c47788f3133e275c2d186e90ec1064e0c98a1909164e220c9c04d11861fe40bd88bf151a0e7c6bb8dc3017a27fc8258cd5016603520bdc8bf1cb105d672c838d1add03ce01c875a81bf1d0c443950081b74e7c11a40af879e0f7444d404d8b8e54940264093916a02ba026c84903d2037c29980db0b8e024c27b84a909ea133c8e084d3091a0134ac1817508ba214c19d81a3003621b499d40df81b6171c04984f7095213d426791c1009a560c0ba88690eea12a427a84d309c60bec3a7860b05a603ca06dc7430b8e024c25484f509a60134ac181e90fd6036c36485332ca617b436a833b0b2206740c9817b01bd036e0f485c7012613dc25484f5099e4704026958302ea1d3c19d860b01b60b4a0f4c5c7012612a427a84cf09a613dc026958308ca0cec51380de81e745848c6811110524e6c038839481bf22fc45a8c9119fa3a6c1b08de4815f22fc60640978c321a42049c5c706ea013425481750e8655e404980d9012e01ec43480650a6602bc77a86c926ba4e6c07993b3042a02b42f7857b01be048c476926529b613ccac584bb06760b543a88ec50fb63d4444387c70176414a0c7c8bf19f902be2e38093012e21a42998065009a55e4254809507a2316401d84d32b8e13cc232818f0afa33ac9be898b0f8a02ba0c7c5c70126025c032809518b205d40268869042255e43f5918b0b9e15e444388b50bea4642057c87312c23e8204bc0930b8e0134abc84a902ea02bc04b94050fbe1b2419d818f1e8a081419092031135063e2e384a9015e0134abc87eb02ea3bd419d80970fbe024ca028c5908ba13ac7b182770b9e0244443818e83471b2477a893f034608bc43c861923a9068e03681e9273608a20c7c6c90a661d0c3d991d50d16031416e40978126171c0578ef5009a55e425481750676536cac58097279102be04985c7009a55e42548175015e50143ef81a318b20cec3f5818f09e63d1441584cf0f5215dc11188790fb1063e04887df0a6650143a184a909d6063c13b85cf0aee221c14e84650f6625bc8ea41a38b8e02bc3ef85330126501402695790e8612a40ba821109a6571c0d184f308ca) (ReplayFast.packedGroup 6 0x2f0c1bc84bf08362e240188e430fe2112444f84b3179d106e39f871d097255b4ad8835f209a1eac40387e513ca106c1f343f18a0e0d361f888c117be2ef45d7837d0ee21fdc5c084b9086a02cc0de8b91097617e405e834c883751843388f0e87e34b2421a435d913a227c3d588070fca1d4a05bc49508362f0c5f38bf7016e148c1c184bf0e3a1cfc03f95b10166255c5ce843d01c60d74492926512a225ec1f884e92a86126c6028797179d0d760598b9d01c612dc44f87ff0f56083c7b78239180a05e410687971152037c1ee835c816f2f9c5e1852317121c5c5f384b70e3a229c44f8b9d0fe20e0c05b85b08837106c4608bde8aef181c36286ea8a4722dc6064495896e156c24a85078916303224ac4b70ab6106c5ef88bb17f1122e45b8be687770eec3234335a8fe0cd2239cb9111762e7a1d7c2ef09ae0eba20dc41b086911965c08be1028a2f22017c02f092910d646088b317d1106e25b871d00fe156c453889d083610d4ad08f51142a456c16d88c108c9106e23984b70e3a227c1ba95a30bde1fc4453855b083623045c88b8108ff1c5c2d84473896e156c03f873f0701119698f8bd117222f8451f879717c510d61c3879d17790e0620d8467004e0e044608bd12c962e9220dc8c117790e061c283811749102605e80bb16fd0d665e283870c9d0b868c4873f0dc6083c38f82e121be1dcc2e695b4869b038c33e434384e600540bd822d802a176c20486a300ae0054188834d045a1d3475e86dd0f960d6410884ad09aa1d3c36b8fa528c221dc41b883f1de2125c40382ef062a0c64b0f963d068622fc69f440980ae00541db422d8e9a08b4385835904520edc0d18f4f122e26b445f87511d190d3600a85db06223cb4217801500ae1c4420481af08361a8c1a683ab2216005402b874f0faa068a20dc2eb19c638bc06a861b0302410a204c711085e115c1db86c903461a8c1f2c18307550ede45f8e92876710d41d5c7c71e9d0dde37088e0869b06140c18cc0845312cc68486dd08ae3af43f6886b0136020411487af26c10c4600a85a685e35a3c42b87e907ca0c6496d42ad8622244a14dc447093613a2134c49d097e29b200ac8c30029091e22392ac802b007c00a82470166112a123c8bf048e0054387805718d239946bb82690e5e1a8c1564247917e005400f805718d23994397844b114e1c8c73085f70765005600f821109a612b400a8e990b9255b4ad895a1255657343d59397100e091c3f484970812264a00ac27300ae0a6c00f82f100290c464da928885e322fc17586a30e5e3af442d874d06b2035c269870f05e2320c2fb8fff13a2274c4da89ab1d7e1d440bc818518a216ec4bf888506990bc617586a30e5e1d341ac84d30e1e17dc7ff80bb13a6275c4ea88f511e624344408ea507561d6a14dc27300ae1f0414d870f0a06177c0d4872f055b3d0c47a89d30bee1d8214dc057117e1f04175872f0e1e17dc7ff89d113a623d44d581a91e9e11cc131931f0f91098e45a8576835322d42be401f803e06a418e8507117e015c00f81a9063a3994351870f0bee058c2bf8dc28353007c0d482630a0e015c45f870f18d23994351829b2592370c26483111d8637dc490931f11ea26ac730821d0c1e05042cc86288537060c35187330e1e1d849578bfd13a237dc264931f05e2370a0d4c1a904d209742ab41a980ae0ab40d488bf0e1e308c6548cf508ca538432f84a50d46246448b8949135a1d249648359195e33bc30781410c52165cad48c9e835322fc02b82ad06ee060c3518733076e0a6c98f86ad0352248447a847f1e8628fc291429b8536122a1bbc057055a22fc6448d9913863d0c05f84a5122624644a689490e924b24abc83591bba20246a58e9f09920ba420d845506ee4bb41678306855b0ab430088bf0bee197e61186a30e5e1c3c3b092af13a2274c65c88f513564c7c3c042ad917e1c3c3a78f2d05d60ab42f781830d4610bc1db848b263e115c36b81af0cbd0ede26a874925920d64456850b076e320a245c48b1226245c932890d1d861d14264813f0e634b246d4448b83061a8c26a870f1e9e1d249648359115a36a470583b790b6132458142ad83061a8c399842f0ec22ff44e9846b0992131447a83b712fe0ab47c9924e876f115ca92848a855b25fc7a78dea83534c6476184c92219007e00f82ad08960edc2fb80570a061f04398870f0ec2274493280570e62063c7619319099215e40d4819c855b1ecc00f844b00ae140cab695b10f56201c3f28789209a1cac3e0870f0f9e1d7c02b874f10e251f400093030559007e3d980570f821cc438781310bee112c3e782730ec22744932818f1d8608ec98c84c901b215e400f819c8f9f063c12e8183099a2ff23d9c0570f8217dc3d947c7827e467a3e0c6a30a051ece3988503031e1c3c12e81830ec22ff44e9846b099a23d4506857c8f5306140c18cbc8f3f133c9674799a8c23ac23c0cc2308e633ba3bac74906b11d6e043955685e326d473095171d7d00563a684e12cba508493e8211095a1b7479680ab00290a6e2178f2c82ef12bc68482f109b60ea4108949705360a6404d81771eee1e642dd4473840e183c7b9821d028211ca0b6d0a502d91d464258dc08b3f0bd42cf45958dae442a239c62908e616523a2c6a304ba2b2a381d5cd206e5682378c8611991))) (q (ReplayFast.packedGroup 6 0x4e05780530e9a003446183430026030e45f8df6815f02cc029c263001b00340f484e12b1a030c46181e9001a014c9348165015e12bca3884e12b663e9406b927d044e02d41d688510ef902be257845902ed014e93483310d421cbc25784e10422014c1368599117e035c75e967302f61e4c730881701f2089c05d83130902226c1d689d30fe20c6485788f5133e1684899862480a7014c05740c383d200349ff92690966166406b8ebd01f20df2057c8bf18d100360f480c3019208a493e80e709c2508402684a704222a94143800d1e5a1b7407c80af07d503260f480c309c2129caed40c383d2230c06180b32baa0d0c16940c38e9a13841cf8aa72cba032406180b3271203541a1904b08122f7a061caa7073e1d3c0619389263e11e2064d421154e0e7c270821100ae1c1406489ed2712458c33f95b281931d34270821100ae055c064858b0e5203d438486851d790afe42e869283d307a4461846f0ff107a620081e9057e576420542bf86220afc0d441e9918612cc0f442bfa4c20afa0f4c52f062207a230dc8490bbd100620086198622024a200c8b5080117ee1bd8508880312cc42492f30fe2177c20085088be31fc419545b190ea00044f888610c4d1666259874a82ef05dc856457d9d2a218471a4565868602cc18845318d6a1aac73f452f8e96112a291c9b10ec11426174832a84b7130412d40ab8422138406b8ebd24fa02aca1043c9889e0f2227dc3a705562c140c3881484b7096c27d42c9890a5212055c0ab0591141e87190d503923f1227ac0490a3d1256097936a89171f2c02c43858df61c041c28e78866b313c19a447382821c54b174377899a217484b41df827e077c1bb83aa83e7217c0f991ee886b115c1d48c9d0fb24bbc3e2850886cb0d9493e437786ee24221fcc1810886283a1bec81111363e9440342a3802200141514197832e27e40d643238e5612e4207416dad1e215c52e841b02d90a46259820b113e2cac978409b8e4e11641d48b1f0966137c42a809a84f32a8c46f837c832b23d4110821b0dca0a420a6c1950ffa20040a6820d109e0fe20cac7271aa23a440ca8855103209e207dd5712761026e427809b01f64bc419182bd0101026e393820b0646026a20dc7fd1002026a207c89d113e1eac07443f188a628421e5c80103290a6e223928f05350d9e2368366870b082c456429f89720a7a120c669261a09021c0c86124190df6251946882c3571497c414f8be2053a0a9c15302c2008213fc72b250655a4333427d8d86184c30c41738d864fca0aac60f0d3a14ba0a3c27d04fe051a018c031008605541c081731e123da410882808637181c1be42818e761c741ae417382e64c2c459817300be0e120b9c38129d20e040b9873b0e3e1db486f82e129e6537c1078f031f6e3d44817831b09ee0a04513940b25ae54e41ee869482e71cec38f876d29e6537c02084ab24ce353c0b9873b21be1c7c1078f030b0e40bc0bf438183c2017c1c083cb070a22cc98543859716094c5cf43818e3a1cf49e791090c0e1b621a6d4df1f6e3c0c3d5871d095a3ba48268807014e02a43c487e506990df6299938f00490a6614c802086db1a1c320889882ab010c018815506fa2f9c1b6843509c20ac21bec37d0a4610d41bec031008605541b6927d284214c4460826b17110db69d2836d08690dce33c861c86db4e1c39f871f096a495492f820f1e1e568cad88abb0c0e55b436c88030ffe1e5c1ee902f041a44ec34a4155808600c40aa836d17ce09ac5c480b30a450db6460856506da2fa20aac031008605541b6938709720dcc5f4855b17790dce1b9855b04be2e7a1b9c25f171d05560aa8bdf04be2e520aad38705520dcc451815508e62e720aac8a306720e7c152825f17ce2ebc40587f701c642f40aa90ba86e74e1c38f820f054a12e495595a11dd202c409d80a906e62e745c88b8d173e127417487f70e7e56c455d8f0f061a1c244228b970d2e251c30687132ab10dce25c8339073e097c5f38be90e7e0d7c1c042a586e60a945f34373870a0df45d7436d914610d424541bd896606f21acc38928761e12163d5c703c102fe24382f51dd102de05f94a31e8500c60218031016e5494163835917ee2e245e1805f181a3c0c3f8871d06da24841a08b9d04221d047848f6903c20d769e7835d0ed50db605d871d11ea267c09e8bcf263e4f3c5ff85ef0c0e16842878bf086b3017c1f882c7016e549439e8f030fe2017c38e93cf0ed622cc5c5871701760d645cf82111e123da40f0835d8b9e19ca163cf03016e537c19392c3099e13dca928a27034e53cca6f820f1f6e3c0c3d5805f0e3a1cf49e790df0c0e1714207913b0db21fd4a9c8679205e470a05bcfb71e061eac3f8871d100e1e243f287e706e62fdc5dd80b717860ba41638b89094a0dec29d40b780be0dcc6068bbb17ee3c0c7db87ab100e1fa43f28789209a12b438e84d1017a02dc2fd891312324994479873d25962e7476e80d906da0d741ba85ef0c0e049478e8bac816f02dca6f437380be0dcc1f8c8b317f10dce38e84ad1e0641347db87ab100e1e243f287e70fd20dcc06a84090fb2414a1b9d4df069b02dc163c1a729e6537c107873d0e12437c31a8d4f283655cc30e40b7841e134427a84f32d2a499c1638372806302dc1a68be707e22eec5fb871d2592) (q (ReplayFast.packedGroup 6 0x374070827b055e16ec00581790259052e1db814b2a5215a20a5c3b72a520edca92814b076e0bac424822d0416065c14e83b3074e1cbc45f88610d4232bc1cd856c845b052c1db884905d60ed445f92571b6a38cc693836106a5052e1db9525117e052c2ab83b705d6055412b8cee829722fc1db8849045a0bac25686a10296095c38583cb06f20f1c1ba90d887971ee40b1850a878f05546eb86651d190ede964852a876717fc2fb8ce6875f126c222838f09d10eb633083fc8737148c4b54395917e32e21c2c579117249d21bec57f003d0de60aa8bfe86db230c19f4357917e31421a9cc4518a230b44bf8353184508be2428e30830f2c1449188d9030e1cbc430956324ae08bc19f43538866132427d422388ca0d24111434f90ba21847114349827e050c6314343830a0eca134cb0524ca25ec4928951124e061c260837905d209a41ca83490dde3dac1fa875909dd0cfe45f8e60858313241604257896e1c8c207421584ae085202bc45900ad0afe45182be867b07142834335a9520cd2199c4a70869091e133824686331c8c1b6408f8dfe023a16ec5f905b90c5e38a9656862306dc2b2422d836e08b20eac39303a90c0e22595ea8427084c1d742f98026369a00fc3b5003d05f624f817c811f1be404742f389221072178c56b0c450b8e1f388a885bb094c19e42d581ca0a4a101c20304090b4e226828b0712337206fc58b01bd0b061d38d48853b1c443878c1a84f321744308c5c84eb0e9c21b8278848b2174378422989aa3cb422e8589261108563178f6e82a714145eb8ca480af0ea40cd8153002f08542cf401585ba396a007c3b5001e015c00a9525002d0056114801500ad08a602b83b52a4a003a02bc229076a003c259861900ae0ea4b4284df070a510400b85870685015e114861900ae0ed400782450b0e132c3cc424586864b240494229876a003c3a784b3263e4bcc39387fd05e60a74114844b029a206436b8eb10f8a4642114c7270966227497987f1076a003c114837509a213cc2c483d3259209d4173849701220cea114c229076a003c3a7829d0a6a005c22580b709664c7c9798727054a1ff4179814d10321b5c23c9193048a20a40d7910b0306060471e429da63e25a40a6829c84431294aa78220854b1ddc3bc83ca8523217469440c981920c4a144cd5719e62a8480d42838716342a13bc3a9094e0d4c91b427583520cac2ef4097812e1a32114c3b52596003e00f800d001e08a404984d5094e4c7cb40840d117e2f6451f8bfe84bb0dfc1994229801e129c325800d003e196c0d7800f0452060c351874f263e1652114c3d5263e196c3a786d7035e1a8c8858185041722fc6634197917e327a0b6c7490bd5003e007801791860b4a007c00f002b212400a400f88960034114801f0026005c1cd825d0966003c152834302da1d3c12e800f054a0d0c39386a309b612cc32d86d704163cd45d1889f08361ff40cb88aa84bb4c7c32d81af0e9e25a436b910b0306061c4618bd08417196c3a789690dae11e488581830549005e00680b6801f136c1d484b30cb61d3c23c8f1f0e465a3c5d187e91efe0be4848800f002e06b412e820b08360cfc20a82f084bb440c000877f0cc6341c8af42298966007c006820f0e5602dcad8956d10aa213c11484db174642bc3f4822b048a0f7c14842298cb61d3c98f86d712d206bc88581830451005600a817a8453061c4ab88c517a1032e45f868a816f22fc2a9401f816e08a4006801f0c02097412b80cb08ba56bc79681a881972e1418e8502803f0bac009800d045202dc06582750b26138c00f8c05176e22e43b88c07063a2e1213ad0ed0a05032e11480b7076e1c9c0a58502816f08a400680cb016e098413b40b78452032c0098283009a09d42c982d52b5e1324399845d094e536c27b81a90bbe0dd417487711e86129405b89130a760a2493287f1047a227c0bc86f705821e343ef884306050a0e0658229001a09de0c782758b2643b416a40cb845209dc14180cb04ae563426a85a7227206a2065c28304ee08a4009804d04ea0b8cad780cb0e22176a065c0cb0e66367449088f52b861adc45c8d8e85c709d4026845d05c60c44489926515e90c462ed87110d8109d689c8275094e186c97982e906f617c40d442d98d561ad473e4283850609da14ec6b901250a0e1148013001a0a0a143c37b27610a0e130828300ae132439987270c36564c174837b1b3a038c3f889250a1225440d4834f256a4a9440485b31b990a0e13a805684ef08a400682768407092c10142778d9209d40c742298026003435888bf0aa61d3c026868b04520f1c46187330c6e31a2114c8bf0aa655b4395804d0d16112c4ff817b0ffa0dc417941578e221c3464140f58d32061c5fe401381ea055c00990ed033907a63e9966482ef1a846ee41658d4236fa053c459075212cc107815d04562e8c1f186d3014e0c5a0abc01308fa067418e82d90685039e21392368027230c13b400d9186003400980e701eb22fc6d440e788de09da009c013001a067423e82fd002a0a0a064d2b72b85004e00688c31b460a742cc8bbd002a36ea006c0c9009a004c006821104c6138406b8ebd0f96030c25493ff1c7e508496f80c506ad030e46180c28193004c00688c304c60d9406140af817602e46b04013801a004c029c8bf179d) (ReplayFast.packedGroup 6 0x2dc65b40f5801656bc6fa40f3801610e2072d455262a120c9334097812e010a06ed4552182079c07e9006812f025c06e80dfa54a012a06ec09706d609fa067c8b31cc503161c184bf04be3e7c7b74097812e0ed40678043012a22dcad0815109725374ab4872b09c6196c1078de5196237641c9825f005603141a28dcb1ba6143c5f2915c819f025c45b80970086033c1da8095118233f2067c7370972537405884bf0e56038c1c180c984be44c459a4097812e029e0e78042812f029c0648096819722cc66a40c9aad24aacad0956d076a3814ad888a30cb657148e488b31b863984696885d0d3a0dfc22680c3a3f607dc8f74097812e030c06492b50e5251f40a88f070cb6083c06280428193498425584d52bb5030e00580970e52196c10784b9018639acab494dd2b4205440058e6b018b162c39e86050e120dcc4d340c38c2a010a05bc0e30481025e04b80a7876a010c04dd5a102a25734ad8872b1e0e543446595051475025e021956d0fe20ed4ab492ab2b4202c409d80951cc6396c736802b0c1e1c4c728869b029e28249364095aad256c4ab687ab0e56083c39f95a32b8a494442c818b264a17344f240438016010a007c213001d024e5218e0680a7162c9cc404d9932021c0a5401f85163fca00bc3db0261004e40e84df2641003e2578459002e015c1d490ad03360a62006c0e5131e207404b400b801e014c00580b70afe0032007c0530e9e0c0c10480530016098406184b3001e17bc2ff85f70afe05ec009801f10921c9c071868b073e103c9488269030d003e029800b01864c7c130800f012a05ec387804d118a13041b6809b01ba029c04992910d1603d4175409b80a6002c05d832d0189024e029800b018656c4427956d041e05ec25982fb13fe161c265904d00260bdcb338d011d610136029800b01864c7c04a817b0e1e026c065804d16da058c049409b801627fc049409580a6098400580c3001e212404a88c50d16026c06e815d045602c406780c58afe004a04dc0530d16002c061931f06da03141be409580a6002c06184b325e61fc4424931f04c2003c399833f0e1a032c06480dd02ba08ac05880cf0026053404d833116da1d8445f80948197014c06540c9819217ec3cd814d16d9025e179829280a7025c06f8053094e063caec81a904da0bfc00740978e66037c029931f0016098400795af08ba06a404b85df0c36453417587eb0b4e004c16e80f2812f037c0298261001e56bc0d48733094e002cae1891324ca2bd4009833b01220e2404b85ef0fd61c9c15292f3113a1fc4427832b02260b9c23b8347047e0e1406c8b050822140a04bc0df00a6002c130800f2b5e06a4ae1891324ca2bd4009833b07120244253845d09a213c4399931f2572032406c86970d42140c0968385098a08f40bc80970a6614c445c82d8812f1d0c36a881b012d04b60cf827681e7055c09640df80a6037c11490ed001d037e02984a70016037a04ac9d113a6499447a8b0512fe570c6b540538016098c02984a9012a002c1ca80df8e420032029c09500160e54131836505fa0c4402940958016098c96482610016004c04a884905d6068c2fb870f02590256005801315ea248447a8263012a570c18e8356812b002c45f8d6481274b24009400b8e9e002c181800b02ee186442485df06760a2c0498087076a065c0d4829f041e12b4393889d25e620041398fdf01e6025403292a501be14420cbc00b095a05dc30c8197067505de0bb92ab0162002c0d285df24c254942e487eb033a0cec12e818e834b12b40bb94db00160e1495580b12b4204ecab687f1034a134496282550675069625082fb02ee4aac058956d0fe212b400595db033a134c174837b031e0c34af98af482ef002c0bb826d035105de00581a902ee12b4005833b032e169c0d295250bbd069609e891712b624644a480bb0b8e1fc4778884505a5065e00592f310921fc42ef80b906b2570a0bbc00b03521c44256800b033a05dc2d387eb027a244c47a926512c6274c57a818f1dea41a428194db085e2ac43978385067600043b083a709860aac1d6417780164bcc42487f10bf6177a0b2cae31add052e1458fde818b1cbc062413984f218e2096c6a102c50386b0481812cc1031634c80c881570e1c1c6839119fd002e45f80c5015602cc07083312636037413682eb01ae20243459291001615fc4618dc281c322fc39780ab018a02cc06e871104da0384424817b0bee04f43508ef281c302ac345872f0156031405980dd04da230c350815501920cfc0d28792818b4b2405580c52b6255b43d5872b041e02dc13080e106620bac05b83b5118622fc3458dc313fe037c0bd40e1815602dc070884902f617dc38788c3117e1a840b18dc281c302ac062956d016e098446188bf24ae1a2c3f98dc31c4227fc49280e3099205ec4a8841b050e202498240c5a59202ac06e80b704c2031419882eb26360e7c5538f21016e082446188bf1c421a2c3f982c11b85037645f8690818b196c1308733018a21240bd85f7027a244c47a926513a62bd41898165118a05da062c8c3117e370c10a8d7681570ed426a814b04223af406b87cb284249f406284ad1e5a04e40558497227a013497b8ef08017130c1d384a3040e570c05c82e906f6244c48c8e1f129a25243778893112a0a1c1a5830701b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e438a81410cee244c48c891724ca051c4a489a3121a256c4d68edd2d2657a4051862b02561bb4306803706ea03fc083802325da168c3cf80531c6500de05c84a504420c2c23d87a1006e01a449883c90529024e1d49263099e115c4378425057a0e72018c18f006232e403b814f1bed01de0498bcf00ee00ac6284077806232e40c78093179e1c7403b8e0f0d8e40d203bc18f006232e40498bcf2a0637ac21e80770e82196c430826b07a2000470a8fa509c2568c787942101ae1b440f794af0d121f2c70082b70fae35d2049c0771c1600c465c86b308a6024c70780c301d6314424f88b71f2608dc70a40eb806232e40c784b9016605bc70a83d11bd5030e0188cb904ce314405980c28127114c03b8e0b0d66138c13881b7006232e4ae384631c16063c3d186c51c02024c62887032b42515478280891fc9024e0db821718f501de0618077179e09c40c780311972114c27184e10562508493e80d71d7a35948b380eb2d1101de0188cb91d16063a018c07718a2094c0c780311c1e024ca748e0a81db184c38e873b0ac205ac13e87090fce03b4106818d13ca1f340b94093831e1c740188e0f0e7601dc62880291bee127c26087150346385498d8deb087a28b45e786c70ece17bc0d28da90706038c27489eb12fa359447a88490125069601481a325923852018c029006238540d1c8b71bed00c639b80291bee01dc628818f0e7e00c449088f51486381ca08807718a2248447a8a431c0e18140c740319b3a1cc2005c00b0061067e00582a080fb002c03e419d801638a20cdc00b19d9065e0058e5e831f002c70841878016302a0bdc00b17dd05de0058baa82c7002c61d415f801631c20adc00b1d2d05460058e868053002c708802900be3852014c1511c1e00a45e783d12b3637aa0a8c00b1c2200a405f8bce8053002c03b8c511c2205440a08e0b152a380435d800b02a200a4491890d1242267c03b8c510282382c09d8e111e061fc40ad8e0f03061d6c68d415b8016384435f93d51d9a05242f78e070a1a02ec2d040298016384403b8c510282382c38c813b0e7a06dc32e96932c12383c0bc81bb037e37ac35f861300523bbc0d5865110de179476483ba82a301dc628815102be244c48b9265121a056c70586b32bd2346a0afcea51c0e21246b2815d894a25020adc00b1c221c6439e81b700ee314432e96931c1e05e435f93d5035638042f283a501123ad20a8c1b700ee31440b881511226245c932890d0cba5a4c70781790356380468d84552c1505460058e111d4a381c7db86451d9901de0058e110e3e054403b8bcf279e181c70080890a7d055e21d818109820e0c07185e280ef01dc0068e0e80ef002c03b8e1082a3002c708871f04b22f3c0a8951b1c1d054612c800d179d053e10881e11ed20a04784414da62a4e1a0a5cc2504d6335a09ac6c50e760ef2096c6b30b01044e39b81830d3e425c742887f21cd043630393ce820b094410e40f5893e46dc53440f380d614f206ec71f1ebd032645b8c90818722dc70a40bf8e761b1c88440b78b6e52a204dc00b1ef1025e7fe91e7021a418a04ac00b25b101de39d871f2a3100ae02180218e3e0034a8d8130801b56bc04a80430136029c015800d00861c7c32d820f097255a4ad092ab05523ba40a8969501521cf43848b690c3a27143bd883928ae0b5a006c02b012e010c04a81dd001a03d4096809700864b4c38f84b524aa497c04a865b04be01dc0fa81f7004256c4ab688752b8a4f8c15380012782217468e407780861cf404a82ef096a4b4c19a81dd0e3e196c3b4807710ea000442e88611c5a38d471d8cc90a1e1a6c12f9178805700ac02140778e7a135c38f820f096a0bbc03b92f5092e004415d80ef0c3a203414940978086025404b84ab09a253cc27981f72aa1025e021871f0cb602dc04b815f0d9a4b4c5ed8e8b0ede1dac37e865127a216dc3d880452d2a353c28f81b50ade07f204bc65b016e025c43a80bf2b6257141e08461018502fe4ab88b3017d030e21b8380817f255c4608e22816f0254021802189ae1c7c10784b92ad25684ae695b12ada05443d5885907624bd417782f5017e008427c940b0335026ea79815102b613447838f031f6e2a0ca928a1d119613e200cc8b719f9003602180950cb6083c25a8077026a0064008800c812f4b2404ac0b72b4a025c061809505c236ac7838da5034e32aca798fb72b3654e46d0885d0482036406e92a50135025604b80b72b4a030c04a8da3116e36aa061c0c901850376000876f03ea0412064c0b72b4a073c04d40c381e603241c181130cb602dca818097016621d4ad295a12ad257340a8839f0186217405a80dd0001030e7068ded0d3a218421e80c2822702dc32a80c881e702dc06480970166044a064c0f3016e569404b865b02260324ab492ab2b6255b405895c50fe24724096825f1ede24844a28b0f000221746b340c9816e569404b80c9025b22dc65d40c9816e497c0588383097e1c7c39b80e30191044ead280f59bf222cc6fb40f3816e0256ad28094816f025c05b95af05f102de05b926b012e03d405980b7812e044c05b80f28227025c089959901eb03d4ad7800b158d044e04b8113064603ce00580f31e0e56bc70440f381ea56bc0058de9196e358c079886106ce0312089c097064602dead7800b1bd2) (q (ReplayFast.packedGroup 6 0x1d9438492550ce2075414e87650d7e000492a800b04f309e414f82a10aaa0a9672d88b3006d0a860678e60853f314c42f8c6a84f3230401b88b719221554753424380860a1c121827884630a1c1218231008609e663386f72a1908c6021828b00860a1c24180b50082537401d831b01b2136427084d303320a343a382110b9e1d943848671046207565498001050209e442f827d03aa3a22118c76529ba002c044829d0002220c118429d84ca09c414cc0ed18d108c67f28a15113902d605a80430e8e17b42c8852c816b1d1c05a80430e3a08c42e793ce82cb02f40b280b918c1088e1118349189108f6018813f047907560ea8e7681eb38ac6398e4f1cfa12f407a429587260e0c45b8de485230e1c1c98dbc85174e3c9e742878e8e4c5402194190e3a08441ae4281aa3e3942133c26701e9015644e889f00aa1b3a05ec0bb017a058a0f9c80b03e506660cc827f8d8e010a13ecc75116631ca0ccc0430ede010cae081990baa319c37b951a84f338ac71281d518a909de40082e484eb2e744608b90804f1e3c013427388a61e42136c643092909a69ea80250a41098e43a826180020976335825790c20a4212ac67516d107160e2833d04aa06ec0e9910a84ab3fb40df8fd2847f1ec416b4213916634ba0adc8b319ad03b64598c6a81c325e4070854f0a82406a070d0150a924852062c6f928e900de01b8e93047e06ac74d80c51cb203841e883d51c6503861098ce701da09640054037806e185c0ad403783563a6c0628e5901da002c0ad86970d8a39d40a78ce704b2022401b8e330886038201bc0ed0016056c0628e590d7e08fc38e814f19ce0964ac987f11f6e211474684a703563a6c1f784cf0b1231f401b8d8d2a4a08a469f423f818a3964076800b02b608fc0bc8f6919ce060c0c08e931c661cec267871d1f6e564c3d582550d7e28ec42c952507ba20dc41d86951a0e10b212ac15b018a396411f817901da002c7b48ce70306185c749423f806206ac74d80ed0016056c1098ce7099a08fc63e813f09460944b49892111ea3dcc74694e91d26093e2278082847f031472c815b29e604ec0d58e9b0426339c266803101da002c227823f1d260964041423fab9a056c0628e5929e63edc38e95930f56084c076873b29d21db451d872d0bea40dc42c9525127e17342e588372385084e0ad80c5029e39620efc413251106ae0ad80c500be3962062c0ed0016056c0d58c7d03be3a4c11f8dd1097e093c0188453116e3a6c1098ce71bc20314491846d093a259c5188d8d00fe38ca127c1ab18fa126c11f8dd103be3a4c076800b088e031467388b701663a6a11fc261035631f40ad84df07d9077e13081df263638ca0efc1ab18fa03b4005827102b612e445b8e9b0ab602cc6e8815719cd06ae13081ab093e03b4005827102b64c6c71994e91d1a0fe433d8ce704d200c20d5ce9301da002c45b8e9b0356339c270821102b61cfc3548453042e09c406b8ebd10b61c7445381bd1b1a035401880b9071604fc0aa81df04ae3a340bc84bf049e37441b185dd20d618d481e41ab82b603b400588b71d361cfc22982711bc2060c12089231d1a24340d596631ce903b6076825d0062129c11f94db1c6508fe11f815b04ba00c48768e9b07a202fc749423f82b6097401895a504aa31f2076c2631d26056c12e80312b4a31f472c826b116e3a6c11f8e3301da3a3451f8ce704d313840de423f82b6097411f42639cb209840ad86c704ba00c4ad28c7d1cb209ac29280ed1d1a1c5438e84b32352085481a855b113e17bc4278ce71ba2038c1c189eb0442363212ec15b076a098c12e802104d631f2131c15b04d21cec363826321be31f2131ce5904d23bd4673825302b609a41da82631c6619eca748e8c84d33964134959b1c6509a6749826d19ce49ac63e827504d23a32136d25724ee25ac4de86691d1a3c1c1298c7c84d33a2c0ad426384ba566c72c425d80620974749815b04c6540c673849b089222dc0628e9b25923742131c25d1d26056c271802118fa38cc07682751d1909760ad84e3004231f412e8ce72a0638cc076867b1d19097612e844902b6138c0108c7d09361304274897d11ea34ec74680ed153e098645b8e9a84bb056c1c583831b1a374445b8e9b09be0ac212bc49f0ead03b672c8e3318fa4c7c018826b02b63a2c67388b724ae3a6c0768e9284ab1174253825320d2339a120c14107e108fe26d81bd006108f60188143190508de45b8ea683bf077c36f83aa845b0f540184229899e0ea4253871d2b26498c0489329073908861b886f2842b1c7486542138962537406e927d04965082106cdc90706393a105c2bf069e399a104c8c12aa906d6133849f235906ae38c8402834f18f442c416382c6069c61981ab00be30fa0d5c8b3187906a639c84cd2cc208f20d3c8c11879069602b90ac8347129453f830c831f17e4475418d831a201a06dc58b0c0a1cf406d418d8e7a44242c787890e3a3c0c256820f29be499c2e287091a9e29bc0bf40db8602036c2f441738c0a1c6c2898e4c82d730aca168300828f1c6cab540fb8992038c07d8f6e82574ba405c8c7e81ff060c0c28cc681d71964b4340c3a4c24c1a051c883000101a61c3836e80a748148ed82d123e1006e7f1914900360b3c89a90571ec631642184037899a22443598209094a) (ReplayFast.packedGroup 6 0x3bc02f8063010603ec4598bf081f703bc021805f00c60b1caa2891324ca17844598e8081df010c1da8083003603340a881710fbe4392066d4e90085026e02180730107010c05f959b0086017c021827903c216b200dc09b01de566c00d804d80e6010a00dc04300361ca404192a52ac21dbc02686d8810703ec04d80ef099e010ca79813b24d616b425584cd019a04c42638082819b010c066801a81f7026c02182e100360334031404d813649ac7898cb50036498465185ad013e0f1402640ef8036026c02182e124d616b413c80cd8e764a9421f409b805256b400d8729041e1cf430280df0b5a332c76682851ca24b244b9816d019a36e455393eb299235b4404867101f604c2037c58b0c0a1cf440e898f051a17a40778680803700a404d801b0b5a49ac727401b803600a404d8e4e803749ac02184ab0e3e026c66f812100360bec93389dd29ee372200dc09b1b06006ca928dc8803749ac04d8cdf00860b847448341124a23cc07183390242537c0588d3706fe424408e939b00ca021c0378bf12b4a006a090c09b24d6337c02182e11d12537c058871f06ea04846c183971b92038c89885148243010c17d834c8137010c014809b12e60fb204dc09b0b5a49ac104409b91664aac058956d0fe21c7ca8685c50052394473b8e7f029e17e43898ce1069a549404d8dca80ef55b4ad887ab07da136c38e873f100e413426582e3115219c4a304029918205cc6e4804300ee00840ce802917e20fb426d84e1031a055c66f407782be067409081730052010c2718849033e0cc40cc84bf041a360c0ca892112fa3dbc76b8cdf089213840de8076833f05cc6e48383033a4c6c0c6843d02e649ec0af849f005213a44be8195824221246c188f5005206547688077263e39f20cec8b71d1104860ce80430242057c45b8e890b82337a0cec8b71d1206740d54121916e067c123818d093e05cc01480431486048447a897d033212fc1c184e908a6002ca818cde848f22dc24f8029097a10f40cc838309d225f447a8a43033f06ac73b41999b9205ce96488b709c60a520b5c45f1fc904f63028173269a05ac76d40b3874207741d14073839e002a014c0290b5a138c03980b3152501ce021802104d6057a014c029116e16b40cc82a6805349fc0218021116e01cc5f94017802e1ce40218285263e22cc0148d830e3208cc2d695251b92367449088f5027a19bc0af4029846616b40144017808622cc45b8593046616b400b89211146067c0058e4f2b3602fc13c419f916608cc2d68246802f133417d82330b5a23d47a1815f053e22dcad68f0702f608cc2d6819f089e12e439285932b424aac774813b0152020c00b429f846616b447a8f4302be1c9414294f31f6e1914a864285916e5642123c5e129d23a02120c5f908fd087e6fd8d3b1cdd054609d94f30509018e741829f17e6018c0af82a11ca20a9c154849f02a2087c10d8e77109202e46c241518556380c1548151048233843548917121a091c51481790c060632155c2a902a21c7424f84b3263e227473f88450e2a58bc7b942a9827e0504154424187e2090409f82a99cfe4c7c70142a180c6057c741829f17e61aa415381510552380c09f84a3089e0a846708183010611c423a890b12b24cc47db42a9854e0f5413c42a7853e2fcc031826502bd0a7e14a82a10b5a0a7a150c1e102a10a7eacd8278852b082474440639d0600345f9807300c609e2039c5ad04e249ac728406382a21c7c1f782951ca249aca3e95991d062fcc6708183027616b469c809f08aa021c0418fd309924e8403a80731fd2018c7f0429582a23a0c25c816f19c20a540068bf2852b57bc1f8428b817a3132143c0bd18ee02e46c3427d81ea40fa0e2c1c5001506fe0df8c34833b097c45b88c100863a2413e815f00420fb400584df09b606746e4427d918222dc74492c9024304844608dc88243290c47a897d123223cc48992650176127c12f84c109c60e0c0718f6f024213a419885ef0086114c00586c721b5057ea938c5f02be017c13e419d82ae06361438e17033a06342d6926b18aa09945e98ef503c106360c68c55050e385c0ce8f030fe20a2c42495251c5638940a78daf0e2e02ec2fc809b197d0a2e0c68c551ad202e41438e17033a3edc78181cf01aa41349f19052831b0a1c70b819d1e063edc3d5828b039e0632145c19d050e385ca6f80b124d632fc02f8e2d109254947158e2506a236ba143c8c11c550a0628f8f950a3909e643a80010487166c42e88611c59004e177801281cf0ea426780e6840f1c7ca0b92552c920194126409b870e1402036d42100da49f204ac09b012902b60568634832b081c24d81948463113c0184195817206520eacc23191234d44bf41d38ef6233a0e4c71b0b16428a095c2fb025506fe17d80bd017231b207ac0f503a606fc7d440f5a07207247d340b58f76469a003c04303aa594c003950c80831acc73f400780860a341438483016a001c0ea96530bce50d407a860709b21384269819900161afc33f8041053a09e4000404189a62a4c02040f5a9ba1d7477440418016134c26c84e109ba120c000828104620104a6e80f48463137426c800b09a6138400082810f7a03d69a18209052a03d20eac28709b21384269848300860a3418d823104860a2c02180d90332002c3a382110b9e))) (q (ReplayFast.packedGroup 6 0x95c26892c283ab0dd40ca84f715624b0cacd800109a219b2006c00d026105160118375028a07e427b41458236040c08a80230d8e1b3405583750fbe3efc81084f7085e116c0fb845d1f9a051441485d9205505169a98031028a07520b9c17304be0b1a177d01903fa407a175d21f245e082481242cf859e3fba134c0450b6e4e12011c2690045044639f811109261db438d92c90f6d008e02182830d8e1b341ba82eb0e3a12dc16b82ef0ab60b4401184d700a90bae16b86c7095e003c2ad82d085cb0dd455394951782589a055c0ab05b34b2c16bc7dd025902ae96582d701560b646ad83891a250b661bd837f1a150b5e269837515c9095e2d8800106fe095a169c86110ba3912141c283071e0e441c48d7685070a0c1c683931a050a0e1418d2c85a30cc443a800104160e3c12b42cfa2f608248c142c1841609ac09c426984d200ac1604269805604b4965826885830e4c1c7826b185909a613482c107260b1e1358c22858309a40b982bf8722325a15ec7c5106e518ca398876855f22cc4608e5a855b230401b408388aa1f7c041900e855700a428d922485531aa43ad4177811602240bb42a78e9a035a14dd63f0bce159c9f0419b84ca096460d405f853633bc0cd805f116633c2150c837091506f625494da81af508406b8ebd24fa06f49bf429f956a4aa214dcccf118233ba14acc1701763332145c04303f2547205fc0bf00850a268c19191040a45ea13cc279181d093e129824e82db09ac0b6428582da097c60d428198c6097c60e427984be30a2139c03f04e6147213bc76f008509ce38c865284db47348df8205237509a612f825302e60e44614424f84d6333a123d1f123e608148fc412d848e04b41c38d0c848f04b4696424383a64aa200bc551002d022e0458016848317cc00b423f8d5e005a114c6bb002d088e2fe80168443153c00b421f8d4a005a10dc54b002d08562a48016841b151c00b42098a8a005a102c543002d07f62a0801683c314a400b41cf8a4e005a095d2e90255039e22b80e6834b11640d2409b813611920bec26b02f905762b8815c804f569c0134193836e064a047c707011d02d60db8a7c80b7016c05a41c583d609b20dfc7c50f7d03e607c81b2837b1a1437a41b3842a010a0d5c1bd0085067e7668042833b126c14d417d871605f20ccc7a709e9065602f8330831b153400b417b82f63fbc8c58101213505ee0bd90c901fa40820bdc11726d900ce44f8033113105ce634825319a905b6666825318c1057e30393ed1d65057600586cd21090226044801682a3073c1a6413f973609a204bc1150925024604b809116e104ae0958d8e815f02bc145412d871e0e441bf8dc2824308140d9800a821707f40e24105a84e08fc28f40ef8e3a010a070cd9b002d026e0db822281273d3c09f905e81230464085906e811b023422a845108822f42046c273170d020e046801680c7160c070801680830a2400b40298a1e005a00dc2ad1ee5005e01480172b5a0104728873f0e3a006c2d68eb7238a1db200dc01b02be00a400b80631c8e1c5cad680411ca2020c98f8def01221a5c36686bf17ba392c227834307ca0eac0c68ccb02f201fc2dd8d6d1c9e036476040838052005c7248093010637ba049c029002e018c72395ad0e3a0104728801b02be085442781bd0966137c26d84e1113e36e40c68ccb147e392c7278771044235b2048c029002e56b40208f0f1ca1020e01480170082394400d815f0cf605540c6931b1c95018e01480172b5a01045be8e50808300a4ac880178082005c00d815f010609940bd4041802e053c2d640178086053c0218fb700be3c0c04d809301de020c00d8091109a005c42486f300c61cec35f853914ea548c43793db27720a040a440178036057c02080ef00863c0c3f880170242017c0824121894a02e4adb85590dbe4a2c4a14105ab1e360a048c04301260104041801b02be0544752815d0122087a00bc04301260104041801b02be005c0a8815d020a02464248d7d1a76357a00bc04300be026c04980ef0036057c0488105027e380c00b8dfa820b010400d815f1d4a05746e395251af5018e00d815f00c6133400b8dfb1ce204fc12740918086017c04d809301de010400d815f1092024403184cd020a04fc4598e00820b006c0af815d1abe093c6bf409180862124781871d0082006c0af873b0d7e184c9ea8ef70b561944975813b012205746824093824203bc02080430106006c0af805f020a024c73f81410cee3a946c288491ced041600d815f00162fac4248ed11761024e266873900863edc4278f030082006c0af816d028219dc0828377025a06340b9884904ee024c6bf41738086006c0df9525045222cc69b416d916639f2090c3d501f6033413c40fb80be010a077c0831726010400d815f01de32d498f8cdb028219dc65188491d4a3362077c0831726010400d815f09463d3c09f87170436336442480b919450106021805f0082053caa6404180863edc422805f122e26b448992650106006c0af80ef263e04845f98e7f0082050438a862b0dce4c6407d412181de244c932808311660f540c6960917e103be021805f01de380c4598030823b0e1c12040fb87aa0632077c0ef122e256c02180830036057c02f8fb700c6211407d81e1031a090caa2843707ae0f345f640fb8086) (q (ReplayFast.packedGroup 6 0x4fa057c287109602ba0fec23f049d0376910923903fa48c2021c0dd0085051e0a3804286934afc0214343a932010a139c27300850a6e14d8042867f27ec021433daa3a010a037c06f008505760ae8042826b04d40214105820a010a09ec13d008501de03b80428677554c021415f82be010a0cac195008507260e48042840f081c021414f829e010a19ad56100850cb627e8042827f04fc02140c5818a010a195c3ed0085036e06d804282af055c021410d821a010a191ca0700850c762bb804282df05bc021431b8b1a010a189c56100850c46884804286170d7c02143078ab6010a15bc2b700850a36146804286030c040214025804a010a181cabb008500b6016804285ff2a5402142fda06a010a17cd1a900850bde777804285eb3acc02142f3a9e6010a170cfb700850b667cc804285a73b6c02142d1ab46010a163cf03008501fe03f80428563543402142919e1e010a142ca3b00850a069db804284d34c9c021424da76a010a124d2dd008508e639d8042844b1d8c021420b8d7e010a101c6cd008507ce365804283bb1b1402141db8e7a010a0ecc7190085075e39f804283a31d0402141bb8c12010a0d8c605008506763b68042832f1dac02141938eca010a0c7c71b008505b6913902d044248fa0b4ce4d0085059e9e7804282a3448c9138663242901062c280408267554402140df93ee0014a4040218042054402140218e5612ac44e820f0086537ca7982e1004257347a884f72586289c267873d279e1dac30386452276013c46586d92a7204cc34a40cf832e1c7406780df114e398a067ce61019e065c730816724c2394c02f802b17c2096425b807f0562156c70d84bb1b7a06040718239124a23cc8b4862c82cf017c0cb8e61096e1c7463180df1cc621242ad8e53113e36f414885f90fe211fa090c4a5031d039604482591d89037e4598e6081bb12dcaa9889f0de620dc34740d38052031e0b6828481833bfc09440b389c206aa054c1bb20890216038806280970e9c0ce40138c7649ca003c04301be00ac021800709fa02cc072804b24d6004c935808d22b5012e07280b3018e001c06e816709fa12c4a6e871f001649ac10780850182012c069894b024202a433940e5800e13f41404007800e002c93582d90086039422f80b30326456a059d26b0165039602184d914e1030655393971c81001e042926b000e4b2c55340ad840609a2003c0850086012c05680070e3e499c11280c7001649ac234808524d60e8c06040ad810a010c02580c70e3e1d04005926b049a3904798816f24aa3ba41cc96951a9e117c0d888470d7e0482025c71f0e820392003c04b00861c7c3a0876b282e04bc05680071e6102b6a6e84830e821c7c79894170422074405689ee800f1c7c3a0876b02d204342ec85d5000e1b620e6c5a9009219246494121824247a40ec8ffc8243075c0ed90028097012c02140c7818e019c53c89cf282d031e3a09455262a01942419658818303040eb81cd1f8d03067fe81cb21dd021602181f3058e00ac930800b04e2021c92f80c1018e12d438f925503a21384935802b0e8209240ee816f24c2119c0468ffd063e43ac16890110416021436286bf28aa3f54028958b201204847fc42d190ea39cc3f086c525522dd20f9c2c724be030406384b50e3e49540e884e1005649840058271096a05bc9358d1f1a5e0774686802b074234b4233808d03e50b1e93581dd09ce04b2140d26b08cd09261e78a79049106b6966891b035909061118241006d09a6134921c809f172c817804e849f093c1404269a45a08248114257855a35ba125c85d0af9080e10181fd042a405a101d217044240720eaccd1030238720c3ce530e2a31820bbd17b0442462a0b5c45903f5056e460815a829b21140d94143a476088481440cb8196335a090c3fb0fc5046e8149243043648ca08cd235244e082481640338f061ddc8268032822b0d5412e8fa2820f0b4c34140c38282050c6094097a31645ec0fe918280fb1c7c021407380e6061a009c01300fa02563038042802702541ba828300260b5a04ac043012a025c0468467021e046c08a906f079e0b1a04ac097011a119c03e82d122de04d404a4097808627ec03e4095812a002c2f782f5012e010c010810702360dd4849882d1901025e0118375012e080c0484095836e023404a81b7023617bc1ba8c81020e046c1e79092812b046408d8fe480fb095c17982f500fa002c04480950186095c23340d198c600a463040c3822a3f9204ac25708ce0252052c0291fcd025604a825700fa002c04482f505e63f9408182f704b23ee414182d703aa1d04052800b01123f94132827109ba07740a680d104d23184552824b2012048401486bf18c50256305807d85ea0bcc12b82f902ee0254061807d02d50be617a82f304ae119c30282f9022b045408d900a85f345bc08c8fe485ef04540878fae85eb095c04642f384ae027a0eac1d507260e3c64f42c7a186040c8b7409786ea025c249810302363eea04bc37500f6025a15fc01720e5095e021871d00861cf4011876a83ef433486382052189075615f8cd4828b41ec83b820520e5008e01181118da2010a011c04300460dd427b86c7001a051401180ab06ea116c0fc81d50dc64624407873f02221f2c7d2946109121d942e6819083ab116c0ea83751562) (ReplayFast.packedGroup 6 0x22cc0a540599112481202ac0bf067a0444142805901c2015409b81ef080e013e09b87df2c76025c07987cd009d015602a84f700b20a1419e80bf0326089409c8ceb22e6028c0de839c8147028cabc82ed2b0a20443e585cd1f4a12240c840a390ea028a09cc13900b2015419e8111017e038416789fd279213dc1428831073a06f42ae826081c30cf4101811101c20ad4163415d836204ba070c33d0406044402c81b7014e038209bc7df02ed03860ae812f0396023202cc055050a0cf410180bf01de0b84256814f09e6123c09c8059109e038409b4139815a0cf209bc0bf005603ecacd814f026e21d402a84f7058e03bc0b3833704f904de09c8253022b091420c40e1927e076c09b816680b30b8419e82032b8a566c05f833d01f621d402a84f7029e12b4163802b050a044418482c306420c9c02c81f52c7609f409c88830abd016643a8b7504ba41fc084902c80ab0a1419e8111040602fc22e845b0fbe016427584ed073a03bc07d82c7062a045402a4091814e090202cc33d012208940c981110fbe0a2c22e820305c20b1c96192512b8a1eac1b4848f00b24c942e5802301c1024604880bf01f62ac2048c33d02221f7c145845b017e0bb4048810704ba022c111902081230cf408887df0516080c05f81b702da02440e58fa303b60022142c4d1067a080ca92958d014e0a1208ac87502290b660468369059d03de0fb828901ee051213ed0d101ee41fa12ac6f70dfa065a121cfef2322086c8c142218e2e024a10ac7f10691081e0ee80888077081c01d8bcd1eca50d20c6c20b031906660778199113d045e08b80008413310c0f98686838707cc17a40f587b205c2054c0f504fa02a47d9414982921e1c5e680408383084406b408d811a462a094c001004604a20dcc8750f9621c441f84228333120cad9418180fa0cd2046cfef042a460a004c18f041210144d9808d0012001412a417782ee3fba094c78b220502de3088128816b03fc71e818119e902ae89285972251024691f902d042a48d2046c5af189d01b600f86d8809f35640b3402f875227f471b9664803f07cc3ef820303e6027c00f81470406013200fc203009a007c10181f3041600bc18180b504e209940449387185202ac270806d2842027c3ef8083200a11a441a93d8805f1dd400fc04f0406082c00f804d03e602240e0809f011a10bc0e187df005e0bac0488075016e21d420f93aa81231f7c7ed402f8122080c0f9809f033200bc7ed408d809e080c00f804d03e602240e081f30fbe07cc101820b009a027c1b081b905b20c62017c68902d9007e0e0804f040607cc04f820b003e022413282710b8a4e1c614808d08aa1f7c192401f840607cc04f801f263e00ba0ccc091040607cc04f820b00c6090c110401f80e6002c0ec88b7263e21245d28bc908d2209c5d7808b003d02360e88407262a1364233808d03310d867ed8325a05a403c20b88748633080c0f9809f04163f341218fd085b3191417041c1809e080c10581c1066204c4026814f04b2099460f41c190ba07020e6c13119150706101804f00e609c413282590382001c0108cd6838330940a78c6a809f080c10581f30382013c0008089011601cc42e8ba8809f0704048820303e6027c10581d904860b3c3e891c910e220f432b817703b602440f98203013e0b3c0ec8f39009d070610181f30a7d066643a901082d307640b340918c820b84048414781123fba048c09102370894318864103b23bdc1a1889d0f5a122425b89810e110246320820303e6027c0ec931f06320d0c44e8469005e0c9404840ad82221f7a023c11b028e011c0568199210a324c02281688333076408d8166828f046c023902924760854919411b808e1f7c08d81c103623e141a14143839a066209bc5cf2c6903f6011804c808f1f7c02380fd205101d60c98075038a0d740db813681fb465c07e85d5219d011e3ef8143008d042e0c781b12ad5011eaef8047033e016e0d881470b16076c0c785a50cea0822023d5df06ca172c1b38363008e221c16c90852486042c43e924c808f577c1b192e50baa174c4fe85b901be011c1b0805a86cf1f7c911436581de059a02dd1cf219e492c8f1924d21f6016c93883c286c702740ed85cb0c8d042e0d885cb0d12221c900810a86c3076c2e5864886bb076c2e58708841305a40e480450a421dec3bb84ff0c39072e005820304fe16e20e2c193044a4f7c2e581b10e12002c101936483830d74911412f8ae6298205bc229036e491c91a82ef205a082410a9227247e064c00081c1039644bc87e81c50c86012409780b713dd0bbe0db809e85d7123c24484f30169057e3e185d30f7e1f7c2ec815e84430bac1778221042a48621aacb8506aa315a1afc6131a550d76919820920510d661ae835923f90d761ac882924950d66410882f23fd0d5e077889e86ab06140c08c1e869b0034160952f06a104de09b834c84bf097c903434d8baa174492d427984f209ac1a64353a02a03f4862418d847207642f240dd831a03721a8c85d02950d361298c9685730d3487c425fa4160814902414b8296097c1298c6a83fb093c06381fd0052488211fc27f033d034e069824e841b16f449b82b8831b08fc106818d242908fe11f921a869b43d410290f6869735dc05c8c68850f41ec4469070847f0814915413f8f4e)))) (q (q (ReplayFast.packedGroup 6 0x266037888d1112220c217800903ae0be404c88a90332057c9234099801203bc17e94611f4a02649228837054221dc32687d1113e0a3417a800d07c204141478e12813303bc17a829e80df223407d92c900de0024077807f073e2a9c8fc82f50fbd01be964806f01f6136c03f832b05224e1c1cf8aa705a252c48b2406f816654bc037844f009901be07d952f09b60cac03f81d70f1e50c44338889006223046ae8c49179209941c6806e812f145c18b406f8422075c93e82d10522459c8b591650b9a1e940d3405d82f200f200ec0671166110c2298e2100ce22cc2278883006203bc1a484b3003a21bc02e87e91a12006412c806e803b12cc04b816f003a006204bc0ef0472065c063800080df03bc11c819d032e0004338886f011e06fc79c870880cf114c22a8d2e808313640f4863e807b077c18b403584b2099461240278046002436c811b012d008e031800d8512009c0268023014600340208103021e07dc0a281b11059009e17780408047018c020803504be009c011809e806b0a2c04f402781ba0cc403180cb085e0ae40139231244207840e7803504da0384495926f00c6037402080cb07420ce401e968d06b603da01ed23100de3d048f04035a44200d40208c09007a47841d083a31782026413d8339063e07dc0338145014244ac09383f3041903861df829705f60e8a013c02701bb018c02080db80aa027a069c0090099031e00480c68197018c12340c7853a013200cc0cb02b60062057c8b31182229c64740ad91820592051c0dd012f002436d4091806e088401840799966060c6f940758f520752038c575013d01be12f826d059a47848ee820523b501b611e804c80c7002403640598f5a08d2028c0950535007612c8000802700742f78012803b014400e809523ed007600e81b100aa007411f83310012087c8fa401d803a008c004825504e5007605f800900a2091c215801d03da4252028c7df0af6004a011c1e70039004e13b800981de059c0d88225015a00240f595a101de044402a8023040609fc0db82f10026025c108952f0382071416088750231004e1678f3900e900463d58837239203a443b400982221f7c08880510012016479c805504fe0cc40c9820300a60d74008800100260d3c46081068027014479c8009032609fc101811100b2018c44f889d0f56172c1128023264a0d74009816b10b1018e4fe819309120b24008835c80a7174c112805280b301440118111059e0444101805880a3015413f8009066208940118111012e54bca109435262a0d3443a85d5090604640c9811104060ad444f40098012044404840098222008c13f80512316018c91f806f031e044402a827f06620d340eb81a1001101be0db827f04060444011805500a2018c91f918b0396486c0158331069a068406940638fa214f4038817a80a3029c915811100aa09fc19881cf0406408403187b52952313c28d807920f2011c3ca830500de48fc7d283ef0652477c20a80a704060444031851b04fe01bc91f8fa5189e011c3da8079295241e418290212456015419881cf0f2a0fbc19491df084201440fd406f8406044403180a7013a48f4915805504fe0cc4331912703e221fc904402383de0072004cf97040609fc01180090b71008e02a802b04fe3e5c101833102e6486c069810b26560724008923f06a201bc702802280231a040088a48812f080c0538055005600e496480d3056e40541a981090f6e41ca011c023044647da029c78f03ae064c2e585d300a5016605380ef0b69014e4548e790d4d013e2fc80bb235e3a92013c21f0661007601380f106ca02541b281b1003900e602a8096803b0d9402a80bf066200ac01381db2592013c0298311040607d40fc8193025e007401e8039014621d40e9805923925714007803280b300ac1f4805920a6466c46380ae80b300ac02a80c7049e034c02c82aa803b076c01392c9017e0c440fc80db10ea007415d8098803b21d426b93a3003a06e416a40db83b6013c05f8311040604bc0fc805300aa0cc401580a38b860154069815080a702fc013836503b627f4079806b285a1754149856306221ddc3c18365040607d40fc8193006612dc19d8a1310b1013e6758364804f038401381d9031e013c0298111032604bc051405381c2009c145827703fe014c02a828b04ee00ac070804f04f2009c0c781d907424d7c67585d7067e1ed40fe404f804e063c0ec80e1017e013c13b80db0ba633ac19f8a610511036e05f80e1004e013c13b828b03fe014e04a959d2c7601acb29404f831e07640888193025e013a013c0e101b6075c0ce8ceb004e01541d0828b22e64594272812c804f075c0cb8203033a33ac126805507420a2c015827902e6009c9af815d00a606c4069402784f2075c01383590bae0ad464380531092034a06dc2b101c201541d0828b017e00ac10181110fbe58ec094961b13be074c9a780fd04f205cc029835901b6034a07ec1b701fa4592094c11103ea080c1458129045e10a41628c090f061ddc8568859067504a608887df01c201541d0828b017e00ac7c481390bae30840948097812e05ca094c05502520cc209cc27904c5038602a83a1051602fc0e8952f28424c54a1a8f8909061234077824d0fbe0b945e0887507ee175c68f88b71a51028e120802b00aa034c3ef921a812f) (q (ReplayFast.packedGroup 6 0x242029c6f3044e02ac02981028243077400481b10016022413780d7059d046629c811882370afc83d411981de174402141178fbe003a089c2271f21010e0ed80428223076c171410f83b60aca085c1db02fd04260ed8abc820f076c0c5410583b60622081c1db276504060ed824c81ff076c99240fd83b61c2207bc7df22f503ce34b82f5045103c604a82d081d7076c00483108197032c01140e983b6063c0dd819c81cb076c14040e185b2090a019c0ef0065037e135832e81bb015416540d7832640ba00dc2510035032e1058148818f00ac38140bf80561cb205ec1dd23a902d607788a681570254b3540a38262322204ec0ef25cd026e00482fc80e309c40ab405d87be06ca017c343001656c419d8291096e00b606a805d1166230404d802d00e203ec72980ad005d01c606a812b1d1e00be0f98070805b026c02e88b3001a1a5c01680fb029e363c63f8ce9094a006c97682071d2900b630f88c10fe206dc0c382af015a318412b8175005a05040178dba8137017446088b3001a1fc406a81b7017a17e404e861f002e019c0b181dd071a028c635930f005b035426f802d03564aec0b8809b2081028e05e869701f6053c0e68c250306078c617409d80ba2304459809d03e6028c04380ab01f6351a055ce6318c635c43b892c91b79028e05180fb18c602846b840a3990a3654050c38d0241027605e80d500e1017606a8037017a0174038d5f720a5019e30f8029189e413a02ec037001a03bc3f880d503ba07cc02e8c8302c632240338c9103ae03ec1898c69093a0e2c12d80d71845019e45b837718d2053c611405d83e6077405e800d00ba3a7c6c984a51e86244c48c9265129215646eb92c91d4e22dc2f08e61029e33ba02ec71703e6077434b8141043a244c48b9265121a26b40f2801702020144307819506623ab40a78edd19e90146936862b029a00c200bc21d122e26b448c89a30e2e168c3768697036e05043158845036616fa009c05525920e7c553802b01aa004c7d68edf001241ac0eb8095002e086c832906720da050c1b1908505ee017200bc00901aa2a9c1cf801320d6005c7d6400380121b62000c8750006000402b805500a206140c1826500423052028c13104ca0d52001c0a710ea01540d780510006008402b819b0001014604a80570452018c8964003a25e21d402a81af22521f7c02a81af00ae019c2fc8071000657fc35e952500a1019e43a8055035e015c04e80a1020e17e405380668143045c7ee409d90ea44a47eb808704b9026675383931cc5021610581b7011208a40c6806f8fbe409a00dc73703061aa40a08715022611ac04b8f9310fe006a033c24b0c41000e43a8037016a041c055800280cb190404e405d833e037a02bc0550099014e0328084809f3a9c7368a69192101061ff823a807f367c1c58e6c803b00fcb20400f80a6009a006c00d019a003c00e803d80120a4200ec04d001e03ec2218453001a003c98d8e2105b603bc0d580b3069212ec26f8cbd0fe236b40718387003a0c8c2f782590112039409186e90dbe23bc0d8899f1c321f8c2ce401d804a1f7c111808921920b7c810400f801a08e4007803d003a015402684550886349a01ec00f001a08e4459803d003b00740698310807b01540398455088634a2017c2e90172068a007c02f001e22cc02a8073085e133c5418455185e0034017800f11660154039844f08aa00f409a822300aa01cc0448d1d0666027c0d89020807b133c21784ad09e2571c02a8073150600d401c8d4100aa01cc0448375009e050468e931f1a8d00e60778322805f003c459800d003a02fc039400f801e0034017801d017e2f9a017c00d00aa571c0268455193e0154026842f099e2a0c22a8c2d00aa0134227803124c60dd41d484a7001a571c21784cf15064c2c22a800f005e0ccc163931f0fe235140a087150072344c8a68d0b054602e433b80eb0346244c1739265068e5a4c0e38eca80730ce41a0839d1242212447a8ea5006d00be736805500e611546a9400f88a2230445b8d52801b01bc006800f087a2304846400f807a01bc00780d3001a03bc0178e21009a399421b802b05fa00c40b98019263e28fc730402f807a01bc00780d3001a03bc45987551c4601cc21b802b05fa37e400c8039263e28fc731400f801a00f403784530886019c4598e20801b01bc01e8889110610bc006800f08a6019c1188e650e6a4c7c0d98e61109e00bc00c825906ed00be732832d00820174634400f801a01bc01e80ef111a220c21780d3009a00aca978331003200e401788b7099a31a404c800f00621134696400f87523b9c1a484b3001e06947308057160605e464382008133370c07182f5033e090401b80bb05ae1452017c00d00de00f473684511aa50036037803d01de10bc45988c100ce399c0698073005654bc63580190e6e02642268df907523b9c1a480a7055e0b746e282f509ae003cafb802f198a003204cc03d00de2304109403d80de2224441842f00aa013422a8443089e02642678a83045a053c4598055009a353461788b31a3a328498f8737030600f46a3409980aa013404c8e45006238f44bf8735029e4c7c07f803d1c7102664598d2880df03ec0378099014210f422988c117b10286037809905b606ac25d931f0166220c02684431c3a32f470d8259212d) (ReplayFast.packedGroup 6 0x56c425c832b06160c1c01887f1108a12ec4bf8a5b195e126c01284e9074e04ec4bd897d0456258c4a280b11462156409880611951001e001800f002e03bcab695b10f56213c0038019002203e40898371026619c408840118006005c00780070032029c10c84b3060e0c2c05995b1109e55b43d580f90226518400882bd0b0e1f44011809500a5003e00b80050006006c00788c10166308a00dc003182e31a405980ec802f000c00280170036305c4608c22804b000c13884b9000a0064460832b06160c1c4bf84bb14b6012a00dc20f014e03bc00d95b12ada57149288a1d0de6041c07f8f910b9a059a00dc0030032005e0778017018e02fca1a810f0b9e031200bc21101de0a9c00ac0050532003e46080c8801b4b2c1cf400580360054006800f0662001413288b31182009400b80e51cc6055404b814d1bf1005e00288b3118235e405c800d01de099410b805501aa17e43fb82ff05ea005c7314025800a230400d800d001e0cc413284b70676211404b82ff019d006e00a800f0662001413284990946127c25288b306ae0cec6fc8d79108a215c40280cf00aa11cc533401581e2003613280890a3206dc1328005014e03bc10b8813042e1f7c00188c120a6003414a400f807202241328046801b02bc0564005800a0994006800f1cc2005448588f514ce212401b4015801e09940028e6102821accaf48d2c801f0034077800504ca114c00a803100361c540da8a690d660554425809302f2245c1988089121a26b40ee800f0085006e001805f016a08da00ac003001a001445b884903660d2401b8845109e1c5c52186f3122e24344d6800f00be02cc753400f88a609940da86b3028218ac18b8179001e183419881dd0a6e319a006c00301de00141328217036e003400a8cd51cc20d2c6bb82110e2a1acc0a0821d094a4bb448b8a0f00f602244d6817900a2183430780fd066207741878c67026a009429b930101aa023c14380a90906121c07a4015801a001410b849f116e0054753804f007e367c1338919017205f423b8949006208541864015800a099410b81b725920e7c4af801502e201b486e401584ca085c1a480a7005a0a42007c2290035001617f8169011208a413281b1263e019a001c33d0012000c00a823301de003c46088b3000a4e1c5c080a718d6059c01780951f0a045c04280d101ed001600788b301de0cf40048003002a03ec170807304b20014191820b190a029c032802918fd001600788b3067a002407d807304b20b1c34b8003001a00540e6873701220224111804100d203646239525000a00b2007c0ef067a002434b8003001a0054119804d2616003c07d8c9100b2028c0c183770352320c17f808880b3000c19e800904664c2c026832300f1003e19e8009009a03bc001801518d2059c45b809519221f7c964800f188a4c6c038897e808f06dc29f4003800617140994029813e02240524003808e00ac0268259014e00a409987df2ada0d1425c833b0056000c03b8371030204843ff8081016e5682014c0a700560134099802100aa0d941208089045255b425c833b0f561fc4107800d0006035c95595a1016204ec0f2890b121e267c479811f024a036408588070b4200a406788b7013101561578036808f01f4086401b8112079200ac01b01220052002c18f027a06c418082d3285a0014615806b04920c6c570810900b10056053801500aa002c10b8253058e00b419e40158482094c00a80470982094c00688c1259200dc5538e4301be038c6ad4047842e03540b2804725924c3a023d2c9154d005604e828304a6085c0b28241002a22cc01b8d771e8624644798125011634b200ac21702ca090406a8e5b1cda35e400a87f70142246403d80891346011c06985a12bee143408d409d84a6130404e88b7001a230401b8e431b3d027645b803f807e0e4c1c68d78812302541b2401b814e006a03cc0890a7d019e1188090804f02241208fea80370d9400d802700aa002c044822904a600f406d806300dd00f6163806705c21f7c01e80d70231019e02a800b0112027c137403d80aa027c0704027803612dc01e8253042e009c16887df013a0cec3ff880300ce0a440708009001e063400580cf018205048724067862603bc2e985cb020a3e42013c0eb007a12dc00d836501de094c10b8233001608a404482a50e2e02ec19d82b11f0a003404980271f560294067931f041601e40d68fd2804f03bc15884b7067602744098ed900ce033c3ef820b0c660d74013401b81de00f404a82d105ea00240f981dd001602ac16395250fe2006c07981031bbe3a5408e8eac8207002c0a08253116600dc6ee8ea528860d02079cea111663a7a00dc2530036060c0798925124623cc48682a90206038c0918e8f1d4e02ec48a4123803622cc6a241039bb222cc6eb40f38bc23dbc6ec40ab819e006c198403d815603c4055809d0ffe12dc19d830700fe03cc27182530fbe040c0ca803d06e2002c040845308c645ca081cf6f160a23046da40f3924223d452182ac8157130412980ab055a22dc460931f148600c447a897d075e354a055c0ab001203bc15688b71182027413482f50176290c75387f10bde2464014925c815703bc129800b015603cc229849f116e23040b38ea7012a022497640ab81de002c079845304a6070c04488c1263e))) (q (ReplayFast.packedGroup 4 0x340a340158006001400782f3001a029c04a815301123eaa008c015000a053c001805f000a003c179800d0022005c00d8c13181e212c0438fcf02c23f3200dc003002e1acc007800d04ca438c7e28089010e077464a81551935005e0018005001e0bcc061401187aa0012007c00f036e00440b8801583b2007c158401180420012007c00500420174007801101d206dc00284a720d2003c00882ff1dfe4e8400a83b901ce03ec0004015801e004417f8005094e41a407d82e1006600048e480dc8023018c008400f80060014253800d001e022400a83df010641a43ef8c0f04ca3fba00ac2e1000900460448229001a01ba007c2ff001a06dc00784950639003e006800f00920c72007c1b706be02f2006c2ef01de0402000c00100060452003c8b300690016003800f002a0564008800f002a001c00281b7045202243ef8017003600346348223204e045c810400d836e001c0078015002e006c044800504e202d40b1838b001a3f8a00dc7df003a3e3c065942d08563dda00bc0cd000d005600a8011011208a40078007036e00ec78984b902de0b6c23185c52019003e007801185fe001a007c0030032000c0078005182e001c7898cb3089e021425c81b706161f7c2318075035e4482007c8c10006114c1388007000a308c00c931f2ada) (q (ReplayFast.packedGroup 3 0x605380010015000e0008003000a00345c880090522001a006c001000a000c0068275118200ac611400d8002013446080a7000600dc05d8a4311ea25f40068cc70012001c13b807f00250036001849f04d6001c25e843d09d24b2452d400780060064002c057000300140a78005001e0bcc0db8001261600740034001802a0cf400680170002077404481371d72011409f8209004e016c04640018022001400e8000802f025419e94b1002d005619e8015000a006c008801d000207741b288490079007607d80048037001400782f3036e006a00ac005001e0bcc0db801500374c2c45980fb0069005600a8364802f) (ReplayFast.packedGroup 0 0xc00080ef0135)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38510 : (runProg 6 (evenMask 217) (s38510,get4 s38510 0) p38510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h80 h84 h103 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38510 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2777 126),Z6821,(R u1 Z5 1)⟩,⟨Z615,Z4050,(R Z7676 u52 52),Z615⟩,⟨Z1383,Z5041,Z1383,Z1383⟩,⟨(R Z2051 u39 39),(R Z5613 u120 120),(R Z2051 u39 39),(R Z2051 u39 39)⟩⟩,⟨⟨(R u8 Z148 8),(R u64 (R u60 Z3058 60) 64),Z7029,(R u8 Z148 8)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4215,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1483 29),Z5173,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2229,(R Z5775 u120 120),Z2229,Z2229⟩⟩,⟨⟨(R u8 Z360 8),Z3417,(R Z7293 u80 80),(R u8 Z360 8)⟩,⟨Z1108,Z4490,Z1108,Z1108⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2321 109),(R Z6146 u52 52),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z518,Z3620,(R Z7454 u80 80),Z518⟩,⟨Z1208,Z4910,Z1208,Z1208⟩,⟨Z1866,Z5468,Z1866,Z1866⟩,⟨(R u113 Z2511 113),Z6539,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z2842 64),(R Z6857 u52 52),(R u65 Z34 65)⟩,⟨Z695,Z4095,(R Z7748 u52 52),Z695⟩,⟨Z1406,Z5068,Z1406,Z1406⟩,⟨Z2150,(R Z5659 u120 120),Z2150,Z2150⟩⟩,⟨⟨(R u1 Z195 1),(R u126 (R Z3209 u125 125) 126),Z7082,(R u1 Z195 1)⟩,⟨(R Z931 u84 84),(R Z4260 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1505 29),(R Z5207 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 Z2248 60),Z5842,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨(R u8 Z377 8),Z3462,(R Z7347 u52 52),(R u8 Z377 8)⟩,⟨Z1134,Z4534,Z1134,Z1134⟩,⟨Z1762,(R Z5353 u84 84),Z1762,Z1762⟩,⟨(R u109 Z2360 109),(R Z6303 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z550,Z3674,(R Z7484 u80 80),Z550⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4939 u84 84),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1947,Z5509,Z1947,Z1947⟩,⟨(R u49 Z2532 49),(R Z6662 u52 52),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u113 Z2939 113),(R Z6911 u52 52),(R u65 Z66 65)⟩,⟨Z750,Z4143,Z7810,Z750⟩,⟨(R u60 Z1422 60),Z5108,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2176,(R Z5698 u120 120),Z2176,Z2176⟩⟩,⟨⟨Z281,(R u64 (R u60 Z3282 60) 64),Z7116,Z281⟩,⟨(R Z983 u84 84),Z4331,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1556 29),Z5249,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2270,Z5986,Z2270,Z2270⟩⟩,⟨⟨Z472,Z3512,(R (R Z7405 u52 52) u80 80),Z472⟩,⟨Z1160,Z4588,Z1160,Z1160⟩,⟨Z1819,(R Z5389 u84 84),Z1819,Z1819⟩,⟨(R u109 Z2412 109),Z6350,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z570,Z3725,Z7539,Z570⟩,⟨Z1322,Z4974,Z1322,Z1322⟩,⟨Z1970,Z5537,Z1970,Z1970⟩,⟨(R u49 Z2591 49),Z6746,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z3009 60),Z6969,(R u1 Z103 1)⟩,⟨(R u8 Z786 8),(R Z4176 u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5139,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2199,(R Z5734 u120 120),Z2199,Z2199⟩⟩,⟨⟨(R u8 Z306 8),Z3341,(R Z7192 u80 80),(R u8 Z306 8)⟩,⟨(R Z1013 u52 52),Z4386,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u93 Z1595 93),Z5276,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2298 45),Z6058,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z499,Z3570,(R Z7426 u80 80),Z499⟩,⟨Z1183,Z4675,Z1183,Z1183⟩,⟨Z1850,Z5434,Z1850,Z1850⟩,⟨Z2457,Z6442,Z2457,Z2457⟩⟩,⟨⟨Z589,Z3813,(R Z7612 u52 52),Z589⟩,⟨Z1353,Z5005,Z1353,Z1353⟩,⟨(R u103 Z2023 103),(R Z5577 u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6780 u80 80),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2787,Z6829,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4056,(R Z7706 u52 52),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1389,(R Z5047 u120 120),Z1389,Z1389⟩,⟨Z2067,Z5633,Z2067,Z2067⟩⟩,⟨⟨(R u8 Z159 8),(R u64 (R u60 Z3065 60) 64),Z7056,(R u8 Z159 8)⟩,⟨Z883,Z4234,Z883,Z883⟩,⟨(R u93 Z1487 93),(R Z5179 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2235,(R Z5785 u120 120),Z2235,Z2235⟩⟩,⟨⟨(R u8 Z364 8),Z3432,(R Z7299 u80 80),(R u8 Z364 8)⟩,⟨Z1117,(R Z4499 u120 120),Z1117,Z1117⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6186,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z534,Z3637,(R Z7461 u80 80),Z534⟩,⟨(R u8 Z1213 8),(R Z4917 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1870,Z5475,Z1870,Z1870⟩,⟨(R u113 Z2515 113),(R Z6546 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z2849 64),(R Z6869 u52 52),(R u1 Z38 1)⟩,⟨(R Z718 u80 80),(R Z4106 u120 120),Z7761,(R Z718 u80 80)⟩,⟨Z1410,(R Z5077 u84 84),Z1410,Z1410⟩,⟨Z2158,Z5667,Z2158,Z2158⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3258 u125 125) u128 128),Z7086,(R u65 Z227 65)⟩,⟨Z936,(R Z4274 u84 84),Z936,Z936⟩,⟨(R u93 Z1528 93),(R Z5218 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2252 60),(R Z5853 u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨(R u1 Z420 1),Z3467,Z7375,(R u1 Z420 1)⟩,⟨Z1139,(R Z4539 u120 120),Z1139,Z1139⟩,⟨Z1774,(R Z5362 u84 84),Z1774,Z1774⟩,⟨(R u109 Z2364 109),(R Z6311 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z557,Z3707,(R Z7495 u52 52),Z557⟩,⟨(R u93 Z1281 93),(R Z4946 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1951,(R Z5517 u120 120),Z1951,Z1951⟩,⟨(R u113 Z2552 113),Z6715,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z2961 60),(R Z6933 u80 80),(R u65 Z70 65)⟩,⟨(R Z772 u80 80),Z4150,Z7825,(R Z772 u80 80)⟩,⟨(R u60 Z1426 60),Z5116,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2180,Z5710,Z2180,Z2180⟩⟩,⟨⟨Z291,Z3318,(R Z7146 u52 52),Z291⟩,⟨Z988,Z4351,Z988,Z988⟩,⟨(R u29 Z1567 29),Z5257,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2277,Z6002,Z2277,Z2277⟩⟩,⟨⟨Z481,Z3531,(R Z7411 u80 80),Z481⟩,⟨Z1169,(R Z4607 u120 120),Z1169,Z1169⟩,⟨Z1825,(R Z5403 u84 84),Z1825,Z1825⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6366,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z574,Z3737,Z7543,Z574⟩,⟨Z1330,Z4980,Z1330,Z1330⟩,⟨Z1975,(R Z5547 u120 120),Z1975,Z1975⟩,⟨(R u113 Z2605 113),Z6753,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3042,Z6974,(R u65 Z117 65)⟩,⟨Z790,(R Z4190 u84 84),Z790,Z790⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5144 u120 120),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2212,(R Z5743 u120 120),Z2212,Z2212⟩⟩,⟨⟨(R u103 Z342 103),Z3359,(R Z7200 u80 80),(R u103 Z342 103)⟩,⟨(R u29 Z1044 29),(R Z4408 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1627,Z5284,Z1627,Z1627⟩,⟨(R u45 Z2303 45),Z6086,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z503,Z3577,(R Z7430 u80 80),Z503⟩,⟨Z1193,(R Z4694 u120 120),Z1193,Z1193⟩,⟨Z1854,Z5444,Z1854,Z1854⟩,⟨(R Z2483 u80 80),Z6462,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z594,Z3825,Z7636,Z594⟩,⟨Z1357,Z5011,Z1357,Z1357⟩,⟨(R u103 Z2027 103),Z5593,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2714 113),(R Z6784 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u103 Z2827 103),Z6837,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4066,Z7733,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1393,Z5058,Z1393,Z1393⟩,⟨(R u45 Z2090 45),(R Z5643 u120 120),(R u45 Z2090 45),(R u45 Z2090 45)⟩⟩,⟨⟨Z176,(R u45 (R u29 Z3121 29) 45),(R Z7070 u80 80),Z176⟩,⟨Z901,(R Z4239 u120 120),Z901,Z901⟩,⟨(R u93 Z1493 93),(R Z5189 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2239,Z5802,Z2239,Z2239⟩⟩,⟨⟨(R u8 Z368 8),Z3439,Z7310,(R u8 Z368 8)⟩,⟨Z1122,Z4515,Z1122,Z1122⟩,⟨Z1733,(R Z5335 u84 84),Z1733,Z1733⟩,⟨(R u45 Z2333 45),(R Z6234 u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z541,Z3644,(R (R Z7468 u52 52) u80 80),Z541⟩,⟨(R u8 Z1220 8),Z4926,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5489,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2519 113),(R Z6578 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2863 u52 52),(R Z6886 u80 80),(R u1 Z42 1)⟩,⟨Z722,Z4122,(R Z7776 u52 52),Z722⟩,⟨Z1414,Z5088,Z1414,Z1414⟩,⟨Z2164,Z5675,Z2164,Z2164⟩⟩,⟨⟨Z247,(R Z3263 u125 125),Z7093,Z247⟩,⟨Z957,(R (R Z4298 u84 84) u120 120),Z957,Z957⟩,⟨(R u93 Z1532 93),Z5234,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2257,Z5954,Z2257,Z2257⟩⟩,⟨⟨(R u65 Z440 65),Z3495,Z7390,(R u65 Z440 65)⟩,⟨Z1144,Z4552,Z1144,Z1144⟩,⟨(R Z1791 u39 39),(R Z5375 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u45 Z2385 45),(R Z6318 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z562,Z3713,Z7510,Z562⟩,⟨(R u93 Z1293 93),Z4956,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1957,Z5526,Z1957,Z1957⟩,⟨(R u113 Z2556 113),Z6723,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2982,(R Z6938 u80 80),(R u1 Z89 1)⟩,⟨Z778,Z4163,Z7844,Z778⟩,⟨(R u60 Z1431 60),(R Z5123 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2184,Z5716,Z2184,Z2184⟩⟩,⟨⟨(R Z295 u72 72),Z3325,(R Z7161 u52 52),(R Z295 u72 72)⟩,⟨Z994,(R Z4356 u120 120),Z994,Z994⟩,⟨(R u93 Z1581 93),Z5262,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2286,Z6022,Z2286,Z2286⟩⟩,⟨⟨Z486,Z3540,(R Z7416 u80 80),Z486⟩,⟨Z1173,Z4620,Z1173,Z1173⟩,⟨Z1833,(R Z5411 u84 84),Z1833,Z1833⟩,⟨(R u64 Z2441 64),Z6394,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z579,Z3758,Z7559,Z579⟩,⟨Z1336,Z4991,Z1336,Z1336⟩,⟨(R u103 Z2008 103),(R Z5555 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2615 113),Z6762,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3046 u124 124),(R Z6986 u52 52),(R u65 Z127 65)⟩,⟨(R u8 Z794 8),Z4202,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u29 Z1471 29),Z5152,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2218,Z5755,Z2218,Z2218⟩⟩,⟨⟨(R u103 Z346 103),Z3394,Z7241,(R u103 Z346 103)⟩,⟨(R u93 Z1076 93),Z4443,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1654 u128 128),Z5297,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2308 45),Z6118,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z508,Z3591,(R Z7437 u80 80),Z508⟩,⟨Z1198,Z4706,Z1198,Z1198⟩,⟨Z1858,Z5457,Z1858,Z1858⟩,⟨(R (R Z2487 u80 80) u128 128),Z6478,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z601,Z3854,(R Z7646 u52 52),Z601⟩,⟨Z1362,(R Z5017 u120 120),Z1362,Z1362⟩,⟨Z2042,Z5601,Z2042,Z2042⟩,⟨Z2734,(R Z6791 u80 80),Z2734,Z2734⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z2831,Z6846,(R u65 Z29 65)⟩,⟨Z682,Z4082,Z7739,Z682⟩,⟨Z1401,Z5063,Z1401,Z1401⟩,⟨(R u109 Z2121 109),Z5654,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7075 u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z926,Z4252,Z926,Z926⟩,⟨Z1500,(R Z5198 u84 84),Z1500,Z1500⟩,⟨Z2243,Z5810,Z2243,Z2243⟩⟩,⟨⟨(R u8 Z372 8),Z3455,Z7330,(R u8 Z372 8)⟩,⟨Z1128,Z4527,Z1128,Z1128⟩,⟨Z1737,(R Z5347 u84 84),Z1737,Z1737⟩,⟨(R u109 Z2356 109),(R Z6294 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z545,Z3653,(R (R Z7475 u52 52) u80 80),Z545⟩,⟨(R (R Z1248 u72 72) u84 84),Z4931,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1937,(R Z5495 u120 120),Z1937,Z1937⟩,⟨(R u49 Z2528 49),Z6614,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2927 113),Z6901,(R u65 Z62 65)⟩,⟨Z745,(R Z4128 u84 84),(R Z7797 u52 52),Z745⟩,⟨Z1418,Z5096,Z1418,Z1418⟩,⟨Z2171,(R Z5689 u120 120),Z2171,Z2171⟩⟩,⟨⟨(R u8 Z261 8),(R u64 Z3272 64),Z7111,(R u8 Z261 8)⟩,⟨Z962,Z4314,Z962,Z962⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5243 u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u60 Z2261 60),(R Z5970 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z455,Z3503,(R Z7401 u80 80),Z455⟩,⟨Z1148,Z4567,Z1148,Z1148⟩,⟨(R u103 Z1808 103),(R Z5381 u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u45 Z2398 45),(R (R Z6326 u52 52) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z566,Z3719,Z7524,Z566⟩,⟨Z1310,Z4961,Z1310,Z1310⟩,⟨Z1966,Z5532,Z1966,Z1966⟩,⟨(R u49 Z2587 49),Z6737,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2996 u124 124),(R Z6944 u80 80),(R u1 Z99 1)⟩,⟨(R u8 Z782 8),Z4171,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1442,Z5133,Z1442,Z1442⟩,⟨Z2188,(R Z5721 u120 120),Z2188,Z2188⟩⟩,⟨⟨Z300,Z3333,(R Z7188 u80 80),Z300⟩,⟨Z1001,Z4370,Z1001,Z1001⟩,⟨(R u93 Z1591 93),Z5268,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2292 u124 124),(R Z6042 u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z492,Z3564,(R Z7421 u80 80),Z492⟩,⟨Z1179,(R Z4659 u120 120),Z1179,Z1179⟩,⟨Z1846,Z5426,Z1846,Z1846⟩,⟨(R u64 Z2452 64),Z6418,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z583,Z3762,(R Z7582 u52 52),Z583⟩,⟨Z1345,(R Z4998 u120 120),Z1345,Z1345⟩,⟨(R u103 Z2013 103),Z5571,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6772,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z139,(R Z3050 u124 124),(R Z7010 u52 52),Z139⟩,⟨(R u49 (R u1 Z840 1) 49),Z4210,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1476 29),Z5159,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2222,Z5768,Z2222,Z2222⟩⟩,⟨⟨(R u8 Z356 8),Z3401,(R Z7272 u52 52),(R u8 Z356 8)⟩,⟨Z1091,Z4466,Z1091,Z1091⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5303 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u109 Z2315 109),Z6131,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z512,Z3613,(R Z7446 u80 80),Z512⟩,⟨Z1203,(R Z4719 u120 120),Z1203,Z1203⟩,⟨Z1862,Z5463,Z1862,Z1862⟩,⟨(R u113 Z2507 113),Z6534,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z611,Z3868,(R Z7667 u52 52),Z611⟩,⟨Z1374,Z5028,Z1374,Z1374⟩,⟨(R u8 Z2046 8),Z5607,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2755 u62 62),Z6807,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z2778 126),Z6822,(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4051,Z7680,(R Z616 u80 80)⟩,⟨Z1384,Z5042,Z1384,Z1384⟩,⟨(R u103 Z2057 103),Z5616,(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨(R u8 Z152 8),(R u64 (R u60 Z3059 60) 64),Z7039,(R u8 Z152 8)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1484 93),(R Z5174 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z5778,Z2230,Z2230⟩⟩,⟨⟨(R u8 Z361 8),Z3418,(R Z7295 u80 80),(R u8 Z361 8)⟩,⟨Z1111,Z4492,Z1111,Z1111⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5316 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2322 109),Z6154,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z519,Z3632,(R (R Z7455 u52 52) u80 80),Z519⟩,⟨(R u8 Z1209 8),Z4911,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1867,(R Z5469 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2512 113),Z6541,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩⟩,⟨⟨⟨Z35,Z2843,Z6858,Z35⟩,⟨Z696,Z4099,(R Z7754 u52 52),Z696⟩,⟨Z1407,(R Z5069 u120 120),Z1407,Z1407⟩,⟨Z2151,Z5662,Z2151,Z2151⟩⟩,⟨⟨Z218,Z3211,Z7083,Z218⟩,⟨(R Z932 u84 84),(R Z4266 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1506 29),Z5212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2249,(R Z5843 u120 120),Z2249,Z2249⟩⟩,⟨⟨(R u8 Z378 8),Z3463,(R Z7356 u52 52),(R u8 Z378 8)⟩,⟨Z1135,Z4535,Z1135,Z1135⟩,⟨Z1763,(R Z5357 u84 84),Z1763,Z1763⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6306 u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z551,Z3675,(R Z7486 u80 80),Z551⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4940 u84 84),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1948,Z5510,Z1948,Z1948⟩,⟨(R u113 Z2549 113),(R Z6666 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2942 u125 125),(R Z6917 u80 80),(R u65 Z67 65)⟩,⟨Z767,Z4146,(R Z7818 u52 52),Z767⟩,⟨(R u60 Z1423 60),Z5110,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2177,Z5701,Z2177,Z2177⟩⟩,⟨⟨Z282,(R u64 (R u60 Z3283 60) 64),Z7120,Z282⟩,⟨(R Z984 u84 84),Z4343,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),Z5252,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2272,Z5990,Z2272,Z2272⟩⟩,⟨⟨Z475,Z3527,(R Z7406 u80 80),Z475⟩,⟨Z1165,Z4595,Z1165,Z1165⟩,⟨Z1820,(R Z5398 u84 84),Z1820,Z1820⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6354,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z571,Z3729,(R Z7540 u52 52),Z571⟩,⟨Z1327,(R Z4975 u120 120),Z1327,Z1327⟩,⟨Z1971,(R Z5538 u120 120),Z1971,Z1971⟩,⟨(R u113 Z2602 113),Z6748,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3018,Z6971,(R u1 Z104 1)⟩,⟨Z787,Z4186,Z787,Z787⟩,⟨(R Z1462 u124 124),Z5141,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2209,Z5737,Z2209,Z2209⟩⟩,⟨⟨(R u8 Z308 8),Z3351,(R Z7195 u80 80),(R u8 Z308 8)⟩,⟨(R Z1014 u52 52),Z4402,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1606,Z5279,Z1606,Z1606⟩,⟨(R u45 Z2299 45),Z6062,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z500,Z3572,(R Z7427 u80 80),Z500⟩,⟨Z1184,(R Z4679 u120 120),Z1184,Z1184⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨Z2466,Z6450,Z2466,Z2466⟩⟩,⟨⟨Z590,Z3816,(R Z7618 u52 52),Z590⟩,⟨Z1354,Z5006,Z1354,Z1354⟩,⟨(R u103 Z2024 103),Z5580,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u49 Z2682 49),(R Z6781 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2796,Z6831,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4058 u84 84),(R Z7712 u52 52),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1390,Z5050,Z1390,Z1390⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5634 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩⟩,⟨⟨(R u8 Z160 8),(R u60 Z3068 60),Z7057,(R u8 Z160 8)⟩,⟨Z894,Z4235,Z894,Z894⟩,⟨(R u93 Z1489 93),Z5182,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2236,Z5797,Z2236,Z2236⟩⟩,⟨⟨(R u8 Z365 8),Z3433,(R Z7300 u80 80),(R u8 Z365 8)⟩,⟨Z1118,Z4510,Z1118,Z1118⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5323 u84 84) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,Z6195,Z2329,Z2329⟩⟩,⟨⟨Z536,Z3639,(R (R Z7462 u52 52) u80 80),Z536⟩,⟨(R u8 Z1215 8),Z4920,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5476,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2516 113),(R Z6547 u52 52),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2850,(R Z6870 u52 52),(R u1 Z39 1)⟩,⟨(R Z719 u80 80),(R Z4107 u120 120),(R Z7770 u52 52),(R Z719 u80 80)⟩,⟨Z1411,(R Z5083 u84 84),Z1411,Z1411⟩,⟨Z2159,(R Z5668 u120 120),Z2159,Z2159⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z3259 u125 125) u128 128),Z7087,(R u65 Z232 65)⟩,⟨Z941,(R Z4286 u84 84),Z941,Z941⟩,⟨(R u93 Z1529 93),Z5222,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2254 60),Z5856,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨(R u1 Z421 1),Z3488,(R Z7377 u52 52),(R u1 Z421 1)⟩,⟨Z1140,(R Z4540 u120 120),Z1140,Z1140⟩,⟨(R Z1787 u39 39),(R Z5368 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6313 u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z559,Z3708,Z7501,Z559⟩,⟨(R u93 Z1286 93),(R Z4947 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1953,Z5520,Z1953,Z1953⟩,⟨(R u113 Z2553 113),(R Z6716 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u60 Z2962 60),(R Z6934 u80 80),(R u65 Z71 65)⟩,⟨(R Z773 u80 80),Z4151,(R Z7833 u52 52),(R Z773 u80 80)⟩,⟨Z1427,Z5117,Z1427,Z1427⟩,⟨Z2181,Z5711,Z2181,Z2181⟩⟩,⟨⟨Z292,Z3319,Z7150,Z292⟩,⟨Z990,Z4352,Z990,Z990⟩,⟨(R u29 Z1568 29),Z5258,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2279,(R Z6006 u52 52),Z2279,Z2279⟩⟩,⟨⟨Z482,Z3533,(R Z7412 u80 80),Z482⟩,⟨Z1170,(R Z4608 u120 120),Z1170,Z1170⟩,⟨Z1827,(R (R Z5404 u84 84) u120 120),Z1827,Z1827⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6370,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z576,Z3738,Z7544,Z576⟩,⟨Z1331,Z4981,Z1331,Z1331⟩,⟨(R u103 Z2004 103),Z5550,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2612 113),Z6757,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3043,Z6975,(R u65 Z118 65)⟩,⟨(R u8 Z791 8),(R Z4192 u84 84),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u29 Z1468 29),Z5147,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2213,Z5746,Z2213,Z2213⟩⟩,⟨⟨Z343,Z3361,Z7205,Z343⟩,⟨(R u29 Z1056 29),Z4418,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1637,Z5292,Z1637,Z1637⟩,⟨(R u45 Z2304 45),Z6102,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z504,Z3578,(R Z7431 u80 80),Z504⟩,⟨Z1194,(R Z4695 u120 120),Z1194,Z1194⟩,⟨Z1855,(R Z5450 u120 120),Z1855,Z1855⟩,⟨(R (R Z2484 u80 80) u128 128),Z6463,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z595,Z3830,(R Z7637 u52 52),Z595⟩,⟨Z1358,Z5014,Z1358,Z1358⟩,⟨(R u103 Z2028 103),(R Z5594 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2719 113),(R Z6785 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2828,Z6841,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4074,Z7734,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R u109 Z2110 109),Z5646,(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z182,(R u45 (R u29 Z3124 29) 45),(R Z7071 u80 80),Z182⟩,⟨Z906,(R Z4240 u120 120),Z906,Z906⟩,⟨(R u93 Z1494 93),(R Z5194 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2240,(R Z5803 u120 120),Z2240,Z2240⟩⟩,⟨⟨(R u8 Z369 8),Z3451,Z7312,(R u8 Z369 8)⟩,⟨Z1124,Z4516,Z1124,Z1124⟩,⟨Z1734,(R (R Z5336 u84 84) u120 120),Z1734,Z1734⟩,⟨(R u45 Z2334 45),Z6246,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z542,Z3647,(R Z7470 u80 80),Z542⟩,⟨(R u8 Z1221 8),Z4927,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1924,(R Z5490 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u49 Z2902 49),Z6887,(R u1 Z43 1)⟩,⟨Z724,Z4123,(R Z7782 u52 52),Z724⟩,⟨Z1415,Z5091,Z1415,Z1415⟩,⟨Z2165,(R Z5676 u120 120),Z2165,Z2165⟩⟩,⟨⟨(R u8 Z251 8),(R u64 (R u60 Z3269 60) 64),Z7095,(R u8 Z251 8)⟩,⟨Z958,(R (R Z4300 u84 84) u120 120),Z958,Z958⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5236,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u60 Z2258 60),Z5958,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3496,(R Z7398 u80 80),(R u65 Z441 65)⟩,⟨Z1145,Z4555,Z1145,Z1145⟩,⟨(R u103 Z1796 103),(R Z5376 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u45 Z2386 45),(R Z6321 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z563,Z3715,Z7514,Z563⟩,⟨Z1304,Z4957,Z1304,Z1304⟩,⟨Z1960,Z5527,Z1960,Z1960⟩,⟨(R u113 Z2557 113),Z6724,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z2989 126),(R (R Z6940 u52 52) u80 80),(R u1 Z90 1)⟩,⟨(R u8 Z779 8),Z4164,Z7846,(R u8 Z779 8)⟩,⟨(R u60 Z1432 60),Z5127,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2185,Z5718,Z2185,Z2185⟩⟩,⟨⟨(R Z296 u72 72),Z3326,Z7165,(R Z296 u72 72)⟩,⟨Z995,Z4366,Z995,Z995⟩,⟨(R u93 Z1582 93),Z5263,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2289 u124 124),Z6030,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z488,Z3542,(R (R Z7417 u52 52) u80 80),Z488⟩,⟨Z1175,Z4651,Z1175,Z1175⟩,⟨Z1836,(R (R Z5414 u84 84) u120 120),Z1836,Z1836⟩,⟨(R u64 Z2443 64),Z6402,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z580,Z3759,Z7567,Z580⟩,⟨Z1337,Z4992,Z1337,Z1337⟩,⟨(R u103 Z2009 103),Z5558,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2616 113),(R Z6764 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3047 u124 124),(R Z6995 u52 52),(R u65 Z128 65)⟩,⟨(R u8 Z795 8),Z4203,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u29 Z1472 29),(R Z5153 u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2219,Z5756,Z2219,Z2219⟩⟩,⟨⟨(R Z347 u72 72),Z3395,(R Z7242 u52 52),(R Z347 u72 72)⟩,⟨(R u93 Z1077 93),Z4447,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5298,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z509,Z3594,(R (R Z7438 u52 52) u80 80),Z509⟩,⟨Z1200,Z4707,Z1200,Z1200⟩,⟨Z1859,Z5458,Z1859,Z1859⟩,⟨(R u49 Z2497 49),Z6486,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z605,Z3858,(R Z7654 u52 52),Z605⟩,⟨Z1368,Z5020,Z1368,Z1368⟩,⟨(R u8 Z2043 8),Z5602,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2744,Z6795,Z2744,Z2744⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u103 Z2832 103),(R Z6850 u52 52),(R u65 Z30 65)⟩,⟨Z692,Z4083,(R Z7742 u52 52),Z692⟩,⟨Z1402,Z5064,Z1402,Z1402⟩,⟨(R u109 Z2122 109),Z5656,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R Z191 u84 84),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7076 u52 52) u80 80),(R Z191 u84 84)⟩,⟨Z927,(R Z4254 u84 84),Z927,Z927⟩,⟨(R u29 Z1501 29),(R Z5202 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2244,(R Z5813 u120 120),Z2244,Z2244⟩⟩,⟨⟨(R u8 Z373 8),Z3456,Z7332,(R u8 Z373 8)⟩,⟨Z1131,Z4530,Z1131,Z1131⟩,⟨Z1759,(R (R Z5348 u84 84) u120 120),Z1759,Z1759⟩,⟨(R u109 Z2357 109),(R Z6298 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z546,Z3656,(R (R Z7476 u52 52) u80 80),Z546⟩,⟨(R (R Z1249 u84 84) u120 120),Z4932,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1943,(R Z5499 u120 120),Z1943,Z1943⟩,⟨(R u49 Z2529 49),Z6618,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u113 Z2928 113),(R Z6902 u80 80),(R u65 Z63 65)⟩,⟨Z746,Z4134,(R Z7803 u52 52),Z746⟩,⟨Z1419,Z5097,Z1419,Z1419⟩,⟨Z2172,Z5692,Z2172,Z2172⟩⟩,⟨⟨(R u8 Z262 8),(R u64 Z3273 64),Z7113,(R u8 Z262 8)⟩,⟨Z979,Z4318,Z979,Z979⟩,⟨Z1553,Z5246,Z1553,Z1553⟩,⟨(R u60 Z2262 60),Z5974,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z459,Z3505,(R Z7402 u80 80),Z459⟩,⟨Z1154,(R Z4575 u120 120),Z1154,Z1154⟩,⟨(R u103 Z1809 103),(R Z5383 u84 84),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 Z2409 109),(R Z6341 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z567,Z3721,(R Z7525 u52 52),Z567⟩,⟨Z1315,(R Z4962 u120 120),Z1315,Z1315⟩,⟨Z1967,Z5533,Z1967,Z1967⟩,⟨(R u49 Z2588 49),Z6740,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2999,Z6951,(R u1 Z100 1)⟩,⟨Z783,Z4172,Z783,Z783⟩,⟨Z1445,(R Z5134 u120 120),Z1445,Z1445⟩,⟨Z2189,Z5724,Z2189,Z2189⟩⟩,⟨⟨(R u8 Z302 8),Z3335,(R Z7189 u80 80),(R u8 Z302 8)⟩,⟨Z1003,Z4374,Z1003,Z1003⟩,⟨(R u93 Z1592 93),Z5270,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2293 u124 124),Z6046,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z496,Z3566,(R Z7423 u80 80),Z496⟩,⟨Z1180,(R Z4660 u120 120),Z1180,Z1180⟩,⟨Z1847,(R Z5427 u120 120),Z1847,Z1847⟩,⟨Z2453,Z6422,Z2453,Z2453⟩⟩,⟨⟨Z584,Z3763,(R Z7591 u52 52),Z584⟩,⟨Z1347,Z5001,Z1347,Z1347⟩,⟨(R u103 Z2015 103),Z5572,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6773 u52 52),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨Z141,(R u64 (R u60 Z3053 60) 64),(R Z7016 u52 52),Z141⟩,⟨(R u49 (R u1 Z846 1) 49),Z4211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1477 29),Z5160,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,Z5769,Z2223,Z2223⟩⟩,⟨⟨(R u8 Z357 8),Z3412,(R Z7278 u52 52),(R u8 Z357 8)⟩,⟨Z1095,Z4467,Z1095,Z1095⟩,⟨Z1659,Z5306,Z1659,Z1659⟩,⟨(R u109 Z2317 109),Z6134,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z513,Z3614,(R (R Z7447 u52 52) u80 80),Z513⟩,⟨(R u8 Z1204 8),(R Z4720 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1863,Z5464,Z1863,Z1863⟩,⟨(R u113 Z2508 113),Z6535,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3875,Z7671,(R Z612 u80 80)⟩,⟨Z1380,Z5036,Z1380,Z1380⟩,⟨(R u8 Z2048 8),Z5608,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2757,(R Z6812 u52 52),Z2757,Z2757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z2780 126),(R Z6823 u52 52),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4052,(R Z7691 u52 52),(R Z617 u80 80)⟩,⟨Z1385,(R Z5043 u120 120),Z1385,Z1385⟩,⟨(R u103 Z2058 103),Z5620,(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨(R u8 Z153 8),(R u60 Z3062 60),(R Z7053 u80 80),(R u8 Z153 8)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4219,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1485 93),Z5177,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,(R Z5779 u120 120),Z2231,Z2231⟩⟩,⟨⟨(R u8 Z362 8),Z3422,(R Z7296 u80 80),(R u8 Z362 8)⟩,⟨Z1114,Z4496,Z1114,Z1114⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5317 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2324 109),Z6170,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z522,Z3633,(R Z7456 u80 80),Z522⟩,⟨Z1210,Z4915,Z1210,Z1210⟩,⟨Z1868,Z5472,Z1868,Z1868⟩,⟨(R u113 Z2513 113),Z6542,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2844,Z6861,(R u1 Z36 1)⟩,⟨Z714,Z4103,(R Z7756 u52 52),Z714⟩,⟨Z1408,Z5072,Z1408,Z1408⟩,⟨Z2156,Z5663,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3216 64),Z7084,(R u65 Z221 65)⟩,⟨(R Z933 u84 84),(R Z4270 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1508 29),Z5213,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u60 Z2250 60),Z5846,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨(R u8 Z379 8),Z3464,Z7360,(R u8 Z379 8)⟩,⟨Z1136,Z4536,Z1136,Z1136⟩,⟨Z1765,(R Z5358 u84 84),Z1765,Z1765⟩,⟨(R u109 Z2362 109),(R Z6309 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z555,Z3679,Z7489,Z555⟩,⟨Z1254,(R Z4941 u84 84),Z1254,Z1254⟩,⟨Z1949,Z5514,Z1949,Z1949⟩,⟨(R u113 Z2550 113),Z6682,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2946,Z6925,(R u65 Z68 65)⟩,⟨Z768,Z4147,(R Z7820 u52 52),Z768⟩,⟨Z1424,(R Z5111 u120 120),Z1424,Z1424⟩,⟨Z2178,(R Z5704 u120 120),Z2178,Z2178⟩⟩,⟨⟨Z283,(R u64 Z3284 64),(R Z7131 u52 52),Z283⟩,⟨(R Z985 u84 84),Z4347,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1565 29),Z5253,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2273,Z5994,Z2273,Z2273⟩⟩,⟨⟨Z478,Z3528,(R Z7408 u80 80),Z478⟩,⟨Z1166,Z4603,Z1166,Z1166⟩,⟨Z1822,(R (R Z5399 u84 84) u120 120),Z1822,Z1822⟩,⟨(R u109 Z2420 109),Z6355,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z572,Z3733,Z7541,Z572⟩,⟨Z1328,Z4978,Z1328,Z1328⟩,⟨Z1972,Z5541,Z1972,Z1972⟩,⟨(R u113 Z2603 113),(R Z6749 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3037,Z6972,(R u65 Z115 65)⟩,⟨(R u8 Z788 8),Z4187,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5142,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2210,(R Z5739 u120 120),Z2210,Z2210⟩⟩,⟨⟨Z340,Z3352,(R (R Z7196 u52 52) u80 80),Z340⟩,⟨(R Z1015 u52 52),Z4404,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u64 Z1624 64),Z5280,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2300 45),Z6070,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z501,Z3574,(R (R Z7428 u52 52) u80 80),Z501⟩,⟨Z1186,Z4691,Z1186,Z1186⟩,⟨Z1852,(R Z5439 u120 120),Z1852,Z1852⟩,⟨Z2472,Z6454,Z2472,Z2472⟩⟩,⟨⟨Z591,Z3823,Z7625,Z591⟩,⟨Z1355,Z5007,Z1355,Z1355⟩,⟨(R u103 Z2025 103),(R Z5583 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2708 113),(R Z6782 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2809,Z6832,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R Z4060 u84 84),(R Z7721 u52 52),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1391,(R Z5053 u120 120),Z1391,Z1391⟩,⟨Z2083,Z5637,Z2083,Z2083⟩⟩,⟨⟨Z161,(R u64 (R u60 Z3071 60) 64),(R Z7068 u80 80),Z161⟩,⟨Z898,Z4236,Z898,Z898⟩,⟨(R u93 Z1490 93),(R Z5183 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2237,(R Z5798 u120 120),Z2237,Z2237⟩⟩,⟨⟨(R u8 Z366 8),Z3434,(R Z7302 u80 80),(R u8 Z366 8)⟩,⟨Z1119,Z4511,Z1119,Z1119⟩,⟨Z1712,(R Z5329 u84 84),Z1712,Z1712⟩,⟨(R u45 Z2330 45),Z6202,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z537,Z3641,(R Z7464 u80 80),Z537⟩,⟨(R u8 Z1217 8),Z4922,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z1905 109),(R Z5477 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2517 113),Z6570,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z2854 64),(R Z6872 u52 52),(R u1 Z40 1)⟩,⟨(R Z720 u80 80),Z4118,Z7771,(R Z720 u80 80)⟩,⟨Z1412,(R (R Z5084 u84 84) u120 120),Z1412,Z1412⟩,⟨Z2160,Z5671,Z2160,Z2160⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3260 u125 125) u128 128),Z7088,(R u65 Z233 65)⟩,⟨Z953,(R Z4290 u84 84),Z953,Z953⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5230,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2255,(R Z5859 u120 120),Z2255,Z2255⟩⟩,⟨⟨Z429,Z3489,Z7381,Z429⟩,⟨Z1142,Z4550,Z1142,Z1142⟩,⟨(R Z1788 u39 39),(R (R Z5369 u84 84) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2382,(R Z6314 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z560,Z3710,Z7504,Z560⟩,⟨(R u93 Z1287 93),(R (R Z4948 u84 84) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1954,Z5521,Z1954,Z1954⟩,⟨(R u113 Z2554 113),Z6719,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨Z87,(R u126 Z2978 126),(R Z6935 u80 80),Z87⟩,⟨(R Z774 u80 80),Z4152,(R Z7834 u52 52),(R Z774 u80 80)⟩,⟨(R u60 Z1428 60),Z5118,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2182,Z5712,Z2182,Z2182⟩⟩,⟨⟨Z293,Z3320,(R Z7152 u52 52),Z293⟩,⟨Z991,(R Z4354 u120 120),Z991,Z991⟩,⟨(R u29 Z1569 29),Z5259,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2281,Z6014,Z2281,Z2281⟩⟩,⟨⟨Z483,Z3536,(R Z7414 u80 80),Z483⟩,⟨Z1171,Z4618,Z1171,Z1171⟩,⟨Z1829,(R Z5407 u84 84),Z1829,Z1829⟩,⟨(R u109 Z2424 109),Z6374,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z577,Z3741,(R Z7546 u52 52),Z577⟩,⟨Z1333,Z4985,Z1333,Z1333⟩,⟨(R u103 Z2006 103),Z5552,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2613 113),(R Z6758 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3044,(R Z6976 u52 52),(R u65 Z125 65)⟩,⟨(R u8 Z792 8),Z4194,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u29 Z1469 29),Z5148,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2215,(R Z5749 u120 120),Z2215,Z2215⟩⟩,⟨⟨(R u103 Z344 103),Z3392,Z7207,(R u103 Z344 103)⟩,⟨(R u29 Z1057 29),Z4427,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1643,Z5293,Z1643,Z1643⟩,⟨(R u45 Z2306 45),(R Z6110 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z506,Z3579,(R Z7432 u80 80),Z506⟩,⟨Z1195,(R Z4696 u120 120),Z1195,Z1195⟩,⟨Z1856,Z5454,Z1856,Z1856⟩,⟨(R (R Z2485 u80 80) u128 128),Z6466,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z599,Z3832,Z7639,Z599⟩,⟨Z1359,Z5015,Z1359,Z1359⟩,⟨(R u103 Z2029 103),Z5597,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2720 113),(R Z6786 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u103 Z2829 103),(R Z6842 u52 52),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4078,(R Z7735 u52 52),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1395,Z5061,Z1395,Z1395⟩,⟨(R u109 Z2115 109),(R Z5649 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R u45 (R u29 Z3125 29) 45),(R Z7073 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z907,Z4250,Z907,Z907⟩,⟨(R u93 Z1496 93),(R Z5195 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2241,Z5806,Z2241,Z2241⟩⟩,⟨⟨(R u8 Z370 8),Z3452,Z7318,(R u8 Z370 8)⟩,⟨Z1125,Z4518,Z1125,Z1125⟩,⟨Z1735,(R Z5340 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2336 45),Z6262,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z543,Z3649,(R Z7472 u80 80),Z543⟩,⟨Z1223,Z4928,Z1223,Z1223⟩,⟨Z1931,Z5493,Z1931,Z1931⟩,⟨Z2522,Z6602,Z2522,Z2522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2916,Z6889,(R u1 Z44 1)⟩,⟨Z729,Z4124,(R Z7785 u52 52),Z729⟩,⟨Z1416,Z5092,Z1416,Z1416⟩,⟨Z2166,Z5679,Z2166,Z2166⟩⟩,⟨⟨Z256,(R u64 (R u60 Z3270 60) 64),Z7108,Z256⟩,⟨Z959,(R Z4310 u84 84),Z959,Z959⟩,⟨(R u93 Z1534 93),Z5237,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u60 Z2259 60),Z5962,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3498,(R Z7399 u80 80),(R u65 Z446 65)⟩,⟨Z1146,Z4556,Z1146,Z1146⟩,⟨(R u103 Z1797 103),(R Z5377 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u45 Z2394 45),(R Z6322 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z564,Z3716,(R Z7516 u52 52),Z564⟩,⟨Z1307,Z4959,Z1307,Z1307⟩,⟨Z1962,(R Z5528 u120 120),Z1962,Z1962⟩,⟨(R u113 Z2558 113),Z6729,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z2990 126),(R Z6941 u80 80),(R u1 Z91 1)⟩,⟨Z780,Z4167,Z780,Z780⟩,⟨(R u60 Z1433 60),Z5128,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2186,Z5719,Z2186,Z2186⟩⟩,⟨⟨(R Z297 u72 72),Z3327,(R Z7173 u80 80),(R Z297 u72 72)⟩,⟨Z997,Z4367,Z997,Z997⟩,⟨(R u93 Z1583 93),(R Z5264 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2290,Z6035,Z2290,Z2290⟩⟩,⟨⟨Z489,Z3545,(R Z7418 u80 80),Z489⟩,⟨Z1177,Z4654,Z1177,Z1177⟩,⟨(R Z1839 u52 52),Z5420,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u64 Z2445 64),Z6406,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z581,Z3760,(R Z7572 u52 52),Z581⟩,⟨Z1341,Z4996,Z1341,Z1341⟩,⟨(R u103 Z2010 103),Z5567,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2617 113),Z6768,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3048 u124 124),Z7001,(R u65 Z129 65)⟩,⟨Z796,Z4206,Z796,Z796⟩,⟨(R u29 Z1473 29),Z5156,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2220,(R Z5757 u120 120),Z2220,Z2220⟩⟩,⟨⟨(R u8 Z354 8),Z3397,(R Z7251 u52 52),(R u8 Z354 8)⟩,⟨(R u93 Z1082 93),Z4450,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5299 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2313 109),Z6126,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z510,Z3595,(R Z7442 u80 80),Z510⟩,⟨Z1201,Z4708,Z1201,Z1201⟩,⟨Z1860,Z5459,Z1860,Z1860⟩,⟨(R u49 Z2505 49),Z6502,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z606,Z3861,Z7660,Z606⟩,⟨Z1369,Z5024,Z1369,Z1369⟩,⟨Z2044,Z5603,Z2044,Z2044⟩,⟨Z2747,Z6798,Z2747,Z2747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u103 Z2833 103),Z6851,(R u65 Z31 65)⟩,⟨Z693,Z4084,Z7743,Z693⟩,⟨Z1404,Z5066,Z1404,Z1404⟩,⟨Z2133,Z5657,Z2133,Z2133⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7078 u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z928,(R Z4256 u84 84),Z928,Z928⟩,⟨(R u29 Z1502 29),(R Z5203 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2245 60),Z5838,(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨(R u8 Z374 8),Z3458,Z7341,(R u8 Z374 8)⟩,⟨Z1132,Z4531,Z1132,Z1132⟩,⟨Z1760,(R Z5351 u84 84),Z1760,Z1760⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6301 u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z547,Z3671,(R (R Z7477 u52 52) u80 80),Z547⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4933 u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1945,Z5502,Z1945,Z1945⟩,⟨(R u49 Z2530 49),Z6622,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u113 Z2933 113),Z6905,(R u65 Z64 65)⟩,⟨Z747,Z4139,(R Z7805 u52 52),Z747⟩,⟨(R u60 Z1420 60),(R Z5098 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2174,(R Z5694 u120 120),Z2174,Z2174⟩⟩,⟨⟨(R u8 Z263 8),(R u64 Z3274 64),Z7114,(R u8 Z263 8)⟩,⟨Z980,Z4322,Z980,Z980⟩,⟨(R u29 Z1554 29),Z5247,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2264,Z5978,Z2264,Z2264⟩⟩,⟨⟨Z465,Z3506,(R Z7403 u80 80),Z465⟩,⟨Z1155,(R Z4576 u120 120),Z1155,Z1155⟩,⟨Z1815,(R Z5385 u84 84),Z1815,Z1815⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6342 u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z568,Z3722,Z7531,Z568⟩,⟨Z1318,Z4968,Z1318,Z1318⟩,⟨Z1968,Z5535,Z1968,Z1968⟩,⟨(R u49 Z2589 49),Z6741,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u60 Z3005 60),Z6957,(R u1 Z101 1)⟩,⟨Z784,(R Z4174 u120 120),Z784,Z784⟩,⟨Z1451,Z5137,Z1451,Z1451⟩,⟨Z2197,Z5732,Z2197,Z2197⟩⟩,⟨⟨(R u8 Z303 8),Z3337,(R Z7190 u80 80),(R u8 Z303 8)⟩,⟨Z1006,Z4378,Z1006,Z1006⟩,⟨(R u93 Z1593 93),Z5272,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2294 u124 124),Z6050,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z497,Z3568,(R Z7424 u80 80),Z497⟩,⟨Z1181,Z4670,Z1181,Z1181⟩,⟨Z1848,Z5432,Z1848,Z1848⟩,⟨(R u64 Z2454 64),(R Z6426 u52 52),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z585,Z3765,(R Z7599 u52 52),Z585⟩,⟨Z1348,Z5002,Z1348,Z1348⟩,⟨(R u103 Z2019 103),(R Z5573 u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6777,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),(R u60 Z3055 60),Z7019,(R u8 Z146 8)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1478 29),(R Z5161 u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2224,(R Z5770 u120 120),Z2224,Z2224⟩⟩,⟨⟨(R u8 Z358 8),Z3413,(R Z7281 u52 52),(R u8 Z358 8)⟩,⟨Z1102,Z4471,Z1102,Z1102⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5309 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2318 109),Z6138,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z515,Z3615,(R Z7451 u80 80),Z515⟩,⟨Z1205,Z4904,Z1205,Z1205⟩,⟨Z1864,Z5466,Z1864,Z1864⟩,⟨(R u113 Z2509 113),Z6537,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3881,(R Z7673 u52 52),(R Z613 u80 80)⟩,⟨Z1381,Z5037,Z1381,Z1381⟩,⟨(R u8 Z2049 8),Z5610,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u126 Z2768 126),Z6818,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z2783 u120 120),Z6827,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4054,(R Z7699 u52 52),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨(R u103 Z2061 103),(R Z5621 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨(R u8 Z158 8),(R u64 (R u60 Z3064 60) 64),Z7054,(R u8 Z158 8)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4231,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1486 93),Z5178,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2232,Z5782,Z2232,Z2232⟩⟩,⟨⟨(R u8 Z363 8),Z3427,(R Z7298 u80 80),(R u8 Z363 8)⟩,⟨Z1116,(R Z4498 u120 120),Z1116,Z1116⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5318 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2326 109),(R Z6174 u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z531,Z3635,(R Z7459 u80 80),Z531⟩,⟨(R u8 Z1211 8),Z4916,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1869,Z5474,Z1869,Z1869⟩,⟨(R u113 Z2514 113),Z6543,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z2848 64),(R Z6863 u52 52),(R u1 Z37 1)⟩,⟨Z715,Z4104,(R Z7757 u52 52),Z715⟩,⟨Z1409,(R Z5073 u84 84),Z1409,Z1409⟩,⟨Z2157,Z5666,Z2157,Z2157⟩⟩,⟨⟨(R u65 Z226 65),Z3237,Z7085,(R u65 Z226 65)⟩,⟨Z934,(R Z4272 u84 84),Z934,Z934⟩,⟨(R u93 Z1527 93),Z5217,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2251,(R Z5849 u120 120),Z2251,Z2251⟩⟩,⟨⟨(R u1 Z408 1),Z3465,(R Z7371 u52 52),(R u1 Z408 1)⟩,⟨Z1137,(R Z4538 u120 120),Z1137,Z1137⟩,⟨Z1773,(R (R Z5359 u84 84) u120 120),Z1773,Z1773⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6310 u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z556,Z3691,Z7493,Z556⟩,⟨(R u29 Z1255 29),(R Z4942 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1950,Z5516,Z1950,Z1950⟩,⟨(R u113 Z2551 113),Z6714,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u60 Z2950 60),(R Z6932 u80 80),(R u65 Z69 65)⟩,⟨(R Z771 u80 80),Z4148,(R Z7821 u52 52),(R Z771 u80 80)⟩,⟨Z1425,Z5114,Z1425,Z1425⟩,⟨Z2179,Z5708,Z2179,Z2179⟩⟩,⟨⟨Z290,Z3317,(R Z7139 u52 52),Z290⟩,⟨(R Z986 u84 84),Z4350,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1566 29),(R Z5254 u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2275,Z5998,Z2275,Z2275⟩⟩,⟨⟨Z480,Z3530,(R Z7409 u80 80),Z480⟩,⟨Z1167,(R Z4606 u120 120),Z1167,Z1167⟩,⟨Z1823,(R Z5402 u84 84),Z1823,Z1823⟩,⟨(R u109 Z2421 109),Z6358,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z573,Z3735,Z7542,Z573⟩,⟨Z1329,Z4979,Z1329,Z1329⟩,⟨Z1974,Z5542,Z1974,Z1974⟩,⟨(R u113 Z2604 113),Z6752,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3038,Z6973,(R u65 Z116 65)⟩,⟨Z789,Z4188,Z789,Z789⟩,⟨(R (R Z1464 u84 84) u124 124),Z5143,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2211,Z5742,Z2211,Z2211⟩⟩,⟨⟨(R u103 Z341 103),Z3357,(R Z7197 u80 80),(R u103 Z341 103)⟩,⟨Z1042,(R Z4406 u120 120),Z1042,Z1042⟩,⟨(R u64 Z1626 64),(R Z5281 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 Z2302 45),(R Z6078 u52 52),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z502,Z3575,(R Z7429 u80 80),Z502⟩,⟨Z1190,(R Z4693 u120 120),Z1190,Z1190⟩,⟨Z1853,Z5442,Z1853,Z1853⟩,⟨(R Z2482 u128 128),Z6458,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z593,Z3824,Z7635,Z593⟩,⟨Z1356,(R Z5008 u120 120),Z1356,Z1356⟩,⟨(R u103 Z2026 103),Z5587,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2713 113),(R Z6783 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2810 u39 39),(R Z6833 u52 52),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4062,Z7725,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1392,(R Z5057 u84 84),Z1392,Z1392⟩,⟨(R u45 Z2084 45),(R Z5639 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z165,(R u60 (R Z3076 u52 52) 60),(R Z7069 u80 80),Z165⟩,⟨Z900,(R Z4238 u120 120),Z900,Z900⟩,⟨(R u93 Z1491 93),Z5186,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2238,Z5801,Z2238,Z2238⟩⟩,⟨⟨(R u8 Z367 8),Z3436,(R Z7305 u80 80),(R u8 Z367 8)⟩,⟨Z1121,Z4514,Z1121,Z1121⟩,⟨Z1723,(R Z5334 u84 84),Z1723,Z1723⟩,⟨(R u45 Z2331 45),(R Z6210 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z539,Z3642,(R Z7466 u80 80),Z539⟩,⟨(R u8 Z1218 8),Z4923,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5480,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2518 113),Z6574,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z2855 64),Z6876,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),Z4119,Z7774,(R Z721 u80 80)⟩,⟨Z1413,(R Z5087 u84 84),Z1413,Z1413⟩,⟨Z2162,Z5674,Z2162,Z2162⟩⟩,⟨⟨Z244,(R (R Z3261 u125 125) u128 128),(R Z7089 u52 52),Z244⟩,⟨Z954,(R Z4296 u84 84),Z954,Z954⟩,⟨(R u93 Z1531 93),(R Z5231 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2256 60),(R Z5865 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3493,(R Z7386 u52 52),(R u65 Z434 65)⟩,⟨Z1143,Z4551,Z1143,Z1143⟩,⟨Z1789,(R Z5372 u84 84),Z1789,Z1789⟩,⟨(R u45 Z2383 45),(R Z6315 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z561,Z3712,(R Z7506 u52 52),Z561⟩,⟨(R u93 Z1292 93),Z4955,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1956,Z5522,Z1956,Z1956⟩,⟨(R u113 Z2555 113),Z6720,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨Z88,(R u126 Z2979 126),(R Z6936 u80 80),Z88⟩,⟨Z776,Z4155,(R Z7835 u52 52),Z776⟩,⟨(R u60 Z1429 60),Z5122,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2183,(R Z5713 u120 120),Z2183,Z2183⟩⟩,⟨⟨(R Z294 u72 72),Z3323,(R Z7158 u52 52),(R Z294 u72 72)⟩,⟨Z992,(R Z4355 u120 120),Z992,Z992⟩,⟨(R u93 Z1580 93),Z5261,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2283,Z6018,Z2283,Z2283⟩⟩,⟨⟨Z485,Z3538,(R Z7415 u80 80),Z485⟩,⟨Z1172,Z4619,Z1172,Z1172⟩,⟨Z1831,(R (R Z5408 u84 84) u120 120),Z1831,Z1831⟩,⟨Z2435,(R Z6378 u52 52),Z2435,Z2435⟩⟩,⟨⟨Z578,Z3756,(R Z7552 u52 52),Z578⟩,⟨Z1335,(R Z4987 u120 120),Z1335,Z1335⟩,⟨(R u103 Z2007 103),Z5554,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2614 113),Z6761,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3045,Z6984,(R u65 Z126 65)⟩,⟨Z793,Z4198,Z793,Z793⟩,⟨(R u29 Z1470 29),Z5150,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2217,Z5754,Z2217,Z2217⟩⟩,⟨⟨(R u103 Z345 103),Z3393,Z7227,(R u103 Z345 103)⟩,⟨(R u93 Z1070 93),Z4431,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1653 u80 80),(R Z5294 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2307 45),Z6114,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z507,Z3589,(R Z7436 u80 80),Z507⟩,⟨Z1196,Z4705,Z1196,Z1196⟩,⟨Z1857,Z5455,Z1857,Z1857⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6470 u52 52),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z600,Z3841,Z7641,Z600⟩,⟨Z1360,Z5016,Z1360,Z1360⟩,⟨Z2030,Z5598,Z2030,Z2030⟩,⟨(R Z2731 u125 125),(R (R Z6787 u52 52) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u103 Z2830 103),Z6843,(R u65 Z28 65)⟩,⟨Z671,Z4079,Z7736,Z671⟩,⟨Z1396,Z5062,Z1396,Z1396⟩,⟨(R u109 Z2116 109),Z5653,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨(R Z189 u72 72),(R u126 Z3202 126),(R Z7074 u80 80),(R Z189 u72 72)⟩,⟨Z908,Z4251,Z908,Z908⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5197 u84 84),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2242,(R Z5807 u120 120),Z2242,Z2242⟩⟩,⟨⟨(R u8 Z371 8),Z3454,Z7320,(R u8 Z371 8)⟩,⟨Z1127,Z4519,Z1127,Z1127⟩,⟨Z1736,(R Z5341 u84 84),Z1736,Z1736⟩,⟨(R u45 Z2338 45),(R Z6270 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z544,Z3651,(R (R Z7474 u52 52) u80 80),Z544⟩,⟨Z1229,Z4930,Z1229,Z1229⟩,⟨Z1936,Z5494,Z1936,Z1936⟩,⟨(R u49 Z2527 49),(R Z6606 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2921 113),Z6893,(R u1 Z45 1)⟩,⟨Z731,(R Z4126 u84 84),Z7789,Z731⟩,⟨(R u60 Z1417 60),Z5093,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2170,Z5688,Z2170,Z2170⟩⟩,⟨⟨Z257,(R u64 (R u60 Z3271 60) 64),Z7110,Z257⟩,⟨Z960,(R Z4311 u84 84),Z960,Z960⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5242,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2260,Z5966,Z2260,Z2260⟩⟩,⟨⟨(R u65 Z447 65),Z3500,(R Z7400 u80 80),(R u65 Z447 65)⟩,⟨Z1147,Z4563,Z1147,Z1147⟩,⟨Z1799,(R (R Z5378 u84 84) u120 120),Z1799,Z1799⟩,⟨(R u45 Z2395 45),(R Z6323 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z565,Z3718,Z7523,Z565⟩,⟨Z1309,Z4960,Z1309,Z1309⟩,⟨Z1963,Z5531,Z1963,Z1963⟩,⟨Z2575,(R Z6733 u80 80),Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 Z2991 126),(R Z6942 u80 80),(R u1 Z92 1)⟩,⟨Z781,Z4170,Z781,Z781⟩,⟨Z1440,Z5132,Z1440,Z1440⟩,⟨Z2187,Z5720,Z2187,Z2187⟩⟩,⟨⟨(R Z299 u72 72),Z3328,Z7181,(R Z299 u72 72)⟩,⟨Z1000,Z4368,Z1000,Z1000⟩,⟨(R u93 Z1590 93),Z5267,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2291 u124 124),Z6038,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z491,Z3563,(R Z7419 u80 80),Z491⟩,⟨Z1178,Z4655,Z1178,Z1178⟩,⟨Z1840,Z5421,Z1840,Z1840⟩,⟨(R u64 Z2451 64),Z6410,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z582,Z3761,Z7576,Z582⟩,⟨Z1343,Z4997,Z1343,Z1343⟩,⟨(R u103 Z2011 103),(R Z5568 u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6771,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3049 u124 124),(R Z7003 u52 52),(R u65 Z130 65)⟩,⟨(R u8 Z797 8),Z4207,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u29 Z1474 29),Z5158,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2221,Z5760,Z2221,Z2221⟩⟩,⟨⟨(R u8 Z355 8),Z3399,(R Z7259 u52 52),(R u8 Z355 8)⟩,⟨(R u93 Z1083 93),(R Z4455 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5302,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u109 Z2314 109),Z6130,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z511,Z3596,(R Z7444 u80 80),Z511⟩,⟨Z1202,(R Z4718 u120 120),Z1202,Z1202⟩,⟨Z1861,(R Z5460 u120 120),Z1861,Z1861⟩,⟨(R u113 Z2506 113),(R Z6510 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z607,Z3866,(R Z7661 u52 52),Z607⟩,⟨Z1370,(R Z5025 u120 120),Z1370,Z1370⟩,⟨(R u8 Z2045 8),(R Z5604 u120 120),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2750,(R Z6800 u52 52),Z2750,Z2750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2835 u120 120),Z6854,(R u65 Z32 65)⟩,⟨Z694,Z4087,Z7746,Z694⟩,⟨Z1405,Z5067,Z1405,Z1405⟩,⟨Z2136,Z5658,Z2136,Z2136⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7080 u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨(R Z930 u84 84),(R Z4258 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1503 29),(R (R Z5204 u84 84) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2246,(R Z5839 u120 120),Z2246,Z2246⟩⟩,⟨⟨(R u8 Z375 8),Z3460,Z7345,(R u8 Z375 8)⟩,⟨Z1133,Z4533,Z1133,Z1133⟩,⟨Z1761,(R Z5352 u84 84),Z1761,Z1761⟩,⟨(R u109 Z2359 109),(R Z6302 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z548,Z3672,(R Z7481 u80 80),Z548⟩,⟨(R (R Z1251 u72 72) u120 120),Z4936,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1946,(R Z5505 u120 120),Z1946,Z1946⟩,⟨(R u49 Z2531 49),(R Z6630 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u113 Z2934 113),Z6910,(R u65 Z65 65)⟩,⟨Z748,Z4142,(R Z7806 u52 52),Z748⟩,⟨Z1421,Z5101,Z1421,Z1421⟩,⟨Z2175,Z5697,Z2175,Z2175⟩⟩,⟨⟨Z267,(R u64 (R u60 Z3281 60) 64),Z7115,Z267⟩,⟨Z981,Z4326,Z981,Z981⟩,⟨(R u29 Z1555 29),Z5248,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2269,Z5982,Z2269,Z2269⟩⟩,⟨⟨Z471,Z3510,(R Z7404 u80 80),Z471⟩,⟨Z1158,Z4587,Z1158,Z1158⟩,⟨Z1818,(R (R Z5386 u84 84) u120 120),Z1818,Z1818⟩,⟨(R u109 Z2411 109),(R Z6343 u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z569,Z3724,(R Z7533 u52 52),Z569⟩,⟨Z1321,Z4973,Z1321,Z1321⟩,⟨Z1969,Z5536,Z1969,Z1969⟩,⟨(R u49 Z2590 49),(R Z6742 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z3006 60),Z6967,(R u1 Z102 1)⟩,⟨(R u8 Z785 8),(R Z4175 u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1460 u84 84),Z5138,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2198,Z5733,Z2198,Z2198⟩⟩,⟨⟨(R u8 Z305 8),Z3339,(R Z7191 u80 80),(R u8 Z305 8)⟩,⟨(R Z1011 u52 52),Z4379,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u93 Z1594 93),(R Z5273 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2297 45),Z6054,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z498,Z3569,(R Z7425 u80 80),Z498⟩,⟨Z1182,Z4671,Z1182,Z1182⟩,⟨Z1849,Z5433,Z1849,Z1849⟩,⟨(R u64 Z2455 64),Z6434,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z588,Z3773,(R Z7606 u52 52),Z588⟩,⟨Z1349,Z5003,Z1349,Z1349⟩,⟨(R u103 Z2022 103),Z5576,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6779 u80 80),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),(R u60 Z3056 60),(R Z7025 u52 52),(R u8 Z147 8)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4214,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1479 29),Z5164,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2225,Z5773,Z2225,Z2225⟩⟩,⟨⟨(R u8 Z359 8),Z3415,Z7285,(R u8 Z359 8)⟩,⟨Z1107,Z4475,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5313 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2319 109),Z6142,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z517,Z3618,(R Z7453 u80 80),Z517⟩,⟨(R u8 Z1207 8),Z4906,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1865,Z5467,Z1865,Z1865⟩,⟨(R u113 Z2510 113),Z6538,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3885,(R Z7674 u52 52),(R Z614 u80 80)⟩,⟨Z1382,(R Z5038 u120 120),Z1382,Z1382⟩,⟨(R u8 Z2050 8),Z5612,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u126 Z2769 126),Z6819,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38510 ok38510)
