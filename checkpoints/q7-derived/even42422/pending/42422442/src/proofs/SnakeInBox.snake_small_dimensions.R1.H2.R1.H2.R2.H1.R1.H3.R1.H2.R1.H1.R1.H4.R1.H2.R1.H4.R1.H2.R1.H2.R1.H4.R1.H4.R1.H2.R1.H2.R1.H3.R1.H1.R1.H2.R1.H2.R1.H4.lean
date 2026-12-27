import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024123) (lf 6124994650483552600078) (lf 57349)) (node (lf 8486322024707295297670) (lf 10469531676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 5235015696) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101305041) (lf 8265042165009354391606) (lf 15101305041) (lf 15101305041))) (node (node (lf 1122313) (lf 3162383) (lf 7305793441184017317910) (lf 1122313)) (node (lf 12819226767) (lf 1116982328255512604) (lf 12819226767) (lf 12819226767)) (node (lf 8707800064226900869260) (lf 112161863598126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908841) (lf 1130484879457419272) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3227973) (lf 8560226107782356140102) (lf 44531361898509)) (node (lf 1405189058262908980) (lf 918834384642531382) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 134704470319301) (lf 16912449614) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826572574823) (lf 1130494776941264932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1302683) (lf 3424627) (lf 1302683) (lf 1302683)) (node (lf 17114325167) (lf 1144030864524427348) (lf 17114325167) (lf 17114325167)) (node (lf 778315) (lf 9297978762848117375020) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1204363) (lf 2089087) (lf 7969741115451901263886) (lf 1204363)) (node (lf 7181017131) (lf 1335360) (lf 7181017131) (lf 7181017131)) (node (lf 119310502125705) (lf 94568469331996) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876131) (lf 131948912164928) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3490077) (lf 7674728330355460833316) (lf 13624270987)) (node (lf 12282388627) (lf 954852741804097566) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412365) (lf 123157382692916) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175145161) (lf 1130534357481406472) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161436819) (lf 3539279) (lf 9003074071839315427408) (lf 14161436819)) (node (lf 94905178124558540946620442) (lf 131948912074816) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12617996333166656897094) (lf 139653010145376) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9372026984762366017710) (lf 1130517866820010022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960965571011592206) (lf 3473789) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 1135043458626453624) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 8265096202707324796972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9298276040562678857908) (lf 7305586267904576503816) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630814725) (lf 16980582625) (lf 8781541969884674048014) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 14362632278) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5302231115) (lf 95668115193886) (lf 5302231115) (lf 5302231115)) (node (lf 7315693637) (lf 8855446071655795523656) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3309863) (lf 7969876246530466807864) (lf 95118293049477)) (node (lf 99517816152213) (lf 918828887084392492) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843385361) (lf 13422362688) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930661) (lf 1130493675953225742) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108525670533) (lf 3539291) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 1008918479804039244) (lf 4362575925) (lf 4362575925)) (node (lf 8191327264458147414166) (lf 9298059818845317169180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194345) (lf 1130512371275055172) (lf 16175194345) (lf 16175194345))) (node (node (lf 303139) (lf 89620801110032) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 16107044880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832804045) (lf 1135002771931004974) (lf 14832804045) (lf 14832804045)) (node (lf 15503909047) (lf 7969885227341442498568) (lf 15503909047) (lf 15503909047)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 9002947938064399990804) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 17046683683) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 100067101294636) (lf 114912724082885) (lf 114912724082885)) (node (lf 1892455) (lf 1117015860944044110) (lf 1892455) (lf 1892455))) (node (node (lf 43432789811215) (lf 3178809) (lf 8781695115361749106744) (lf 43432789811215)) (node (lf 11437260579666835947558) (lf 1116988376039227438) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16309199059) (lf 136352864600136) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823917) (lf 1130531059751780372) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 3260777) (lf 100615985488019) (lf 100615985488019)) (node (lf 1135011022027194524) (lf 131948912164931) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 123709622509769) (lf 9150368773764572102686) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443662547) (lf 1130537660177088582) (lf 16443662547) (lf 16443662547))) (node (node (lf 11611185285) (lf 116559171977232) (lf 11611185285) (lf 11611185285)) (node (lf 963880284776317062) (lf 94562295316496) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523603999) (lf 1080962874132135988) (lf 8523603999) (lf 8523603999)) (node (lf 16712114409) (lf 6789041407241773760524) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 286727) (lf 2089211) (lf 7674521152677973508110) (lf 286727)) (node (lf 1908903) (lf 13087522846) (lf 1908903) (lf 1908903)) (node (lf 57729259970569) (lf 139646432968720) (lf 57729259970569) (lf 57729259970569)) (node (lf 1843417) (lf 1008906378532208694) (lf 1843417) (lf 1843417))) (node (node (lf 1188989884648439812) (lf 3457297) (lf 8560181045397803286550) (lf 1188989884648439812)) (node (lf 16174669997) (lf 1144000075715338268) (lf 16174669997) (lf 16174669997)) (node (lf 61028331806791) (lf 123156980039726) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282196226605860044900) (lf 1130504670667014152) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1225023080250851340) (lf 3162439) (lf 8560262136579375169606) (lf 1225023080250851340)) (node (lf 16711622837) (lf 1008906383028650038) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771093) (lf 131955623329876) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826572574767) (lf 1130512369127571492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478020865789331144716) (lf 3252619) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702584) (lf 1135024762163740739) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 7527172396562072010796) (lf 1827037) (lf 1827037)) (node (lf 136905641205973) (lf 1130537662861443182) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 1597587) (lf 14093884496544365527102) (lf 9002758783581515202574) (lf 1597587)) (node (lf 11745468587) (lf 13422362691) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 10469507100) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892515) (lf 1135023662652096576) (lf 1892515) (lf 1892515))) (node (node (lf 15944059559947) (lf 3440927) (lf 8707800041680603316260) (lf 15944059559947)) (node (lf 64324987412517) (lf 1080953531370700830) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434569) (lf 139650057355316) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040960235) (lf 1130493675819008012) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 3359063) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056381) (lf 109956397858883) (lf 2056381) (lf 2056381)) (node (lf 14564384979) (lf 138555109113976) (lf 14564384979) (lf 14564384979)) (node (lf 1144045712696983726) (lf 1130534359494672422) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 10603446288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389402717) (lf 9298167914032467279916) (lf 8389402717) (lf 8389402717)) (node (lf 17114800359) (lf 7305658325498614562824) (lf 17114800359) (lf 17114800359)))) (node (node (node (lf 10000375941) (lf 139654890193136) (lf 8781587005880947834894) (lf 10000375941)) (node (lf 11611234469) (lf 15033720928) (lf 11611234469) (lf 11611234469)) (node (lf 15772246155) (lf 109961766567966) (lf 15772246155) (lf 15772246155)) (node (lf 6778560549) (lf 1080976068271784012) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3391789) (lf 7969885253729721565240) (lf 774704907278172292)) (node (lf 134702591025301) (lf 1008900885470511148) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353741) (lf 14362001472) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722466349) (lf 1130511268139532302) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 954848892909928580) (lf 3440993) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094074925) (lf 1117004868713644108) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348809) (lf 1144000075715428380) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175194321) (lf 1130522266879852612) (lf 16175194321) (lf 16175194321))) (node (node (lf 1351843) (lf 95668450738192) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 85766202163216) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 7822338317239982850094) (lf 14832738461) (lf 14832738461)) (node (lf 1117025763931635894) (lf 7969930263337716285448) (lf 1117025763931635894) (lf 1117025763931635894)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 7674584207470803320854) (lf 4765048839)) (node (lf 61026049777679) (lf 774708756574732316) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 11543363628) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927751) (lf 1135043453861691470) (lf 7449927751) (lf 7449927751))) (node (node (lf 43433863667727) (lf 3391803) (lf 8560181070686570725444) (lf 43433863667727)) (node (lf 12416639143) (lf 900818886352863267) (lf 12416639143) (lf 12416639143)) (node (lf 16309182611) (lf 116561923440716) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590605) (lf 1130493676490096662) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532423) (lf 3244397) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 138549404860494) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930377) (lf 9298059819944828796958) (lf 136904298930377) (lf 136904298930377)) (node (lf 2007157) (lf 1130522267685158992) (lf 2007157) (lf 2007157))) (node (node (lf 15369281669) (lf 123156241842192) (lf 15369281669) (lf 15369281669)) (node (lf 1646665) (lf 95661806960656) (lf 1646665) (lf 1646665)) (node (lf 17114587351) (lf 8265042163909842763828) (lf 17114587351) (lf 17114587351)) (node (lf 2040025) (lf 7674584201973245181964) (lf 2040025) (lf 2040025))))) (node (node (node (node (lf 1138821) (lf 14020088513050675347548) (lf 9002686725987477143566) (lf 1138821)) (node (lf 1908901) (lf 11678277678) (lf 1908901) (lf 1908901)) (node (lf 57730333745161) (lf 131948912164880) (lf 57730333745161) (lf 57730333745161)) (node (lf 827427) (lf 8265105215404137693238) (lf 827427) (lf 827427))) (node (node (lf 13490004101) (lf 3195157) (lf 7969930271034297679894) (lf 13490004101)) (node (lf 1466419) (lf 878300893987373086) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 139649654702126) (lf 61028197556239) (lf 61028197556239)) (node (lf 13282196226605860028488) (lf 1130512367248523272) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1543675923) (lf 3342663) (lf 8781695123058330501190) (lf 1543675923)) (node (lf 499755) (lf 112155286855744) (lf 499755) (lf 499755)) (node (lf 9003002018649834406084) (lf 123159664394326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438094895) (lf 1130531060825522212) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10537312397) (lf 3449251) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 1117015863829921888) (lf 565315) (lf 565315)) (node (lf 1810587) (lf 9298059827641410191404) (lf 1810587) (lf 1810587)) (node (lf 139104664461493) (lf 8559919828922833928200) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 2089151) (lf 8781478919489890746382) (lf 1409359877)) (node (lf 15772016811) (lf 13691805772) (lf 15772016811) (lf 15772016811)) (node (lf 128107668971721) (lf 116558702215196) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990819) (lf 1135039055815114816) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3195173) (lf 7674674288259443916838) (lf 42333143965709)) (node (lf 64324987297813) (lf 1135014319085289502) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434513) (lf 12214452278) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 1130517865075179532) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122309) (lf 3178841) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466539) (lf 1144024264971190339) (lf 1466539) (lf 1466539)) (node (lf 14564384919) (lf 6641611578635998052380) (lf 14564384919) (lf 14564384919)) (node (lf 62129856913489) (lf 1130517868027969592) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8191210140077751713934) (lf 3506559) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 12214255632) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 819750793988456494) (lf 6241820701) (lf 6241820701)) (node (lf 16711999671) (lf 7969822176946659196936) (lf 16711999671) (lf 16711999671)))) (node (node (node (lf 13221666949) (lf 138555110064352) (lf 6124994653782087483412) (lf 13221666949)) (node (lf 130303739125925) (lf 16107044931) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 117658348077086) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241445) (lf 9371909871923351961676) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3359023) (lf 7969930289725995352120) (lf 918828892453707908)) (node (lf 9002857885867424759956) (lf 1144008874291871788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 16912449600) (lf 131956429430984) (lf 131956429430984)) (node (lf 110016382146554406048989228) (lf 1130531059349127182) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3539297) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1144026466477916236) (lf 8389107757) (lf 8389107757)) (node (lf 66526426865737) (lf 9150593952646429409308) (lf 66526426865737) (lf 66526426865737)) (node (lf 16175177937) (lf 1130537660042870852) (lf 16175177937) (lf 16175177937))) (node (node (lf 1351717) (lf 109962102112272) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 1134992876326060048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338127) (lf 1116988373153202222) (lf 6510338127) (lf 6510338127)) (node (lf 66528306077785) (lf 9002947931467330224136) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 7674593214670058078230) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 900827138327379996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724033677) (lf 131952938975276) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908967) (lf 9150666041026793046100) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911367) (lf 3408193) (lf 8707800059272789360708) (lf 96217938911367)) (node (lf 12819292327) (lf 107214463942708) (lf 12819292327) (lf 12819292327)) (node (lf 64327403610181) (lf 136353133035596) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167084) (lf 1130511268676403222) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419851410) (lf 3342703) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341879) (lf 1008922875703066708) (lf 8523341879) (lf 8523341879)) (node (lf 1117012018962530504) (lf 9371909846634584522782) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 68727597867093) (lf 1130537660848177232) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1368103) (lf 136350381572112) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 98961281417232) (lf 40136939708425) (lf 40136939708425)) (node (lf 12986944728738600517712) (lf 9371846808334429126708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16711884985) (lf 7969930265536739541004) (lf 16711884985) (lf 16711884985))))) (node (node (node (node (lf 1138823) (lf 16980549869) (lf 6789149494732342476814) (lf 1138823)) (node (lf 15637880969) (lf 13087703092) (lf 15637880969) (lf 15637880969)) (node (lf 110514274869385) (lf 1135023662652096528) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 1008916274136809536) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3277079) (lf 9002947939163911618582) (lf 9597722763)) (node (lf 7717969971) (lf 918823944785068062) (lf 7717969971) (lf 7717969971)) (node (lf 100949364581849158054887438) (lf 112162266251316) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175145189) (lf 1130522262853320712) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3490125) (lf 9002983999846767853648) (lf 12013707411)) (node (lf 516139) (lf 116553870237760) (lf 516139) (lf 516139)) (node (lf 9003002017000365523092) (lf 139652339056726) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735783) (lf 1130504672680280102) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832345229) (lf 3375485) (lf 14832345229) (lf 14832345229)) (node (lf 1614019) (lf 1117024659922944112) (lf 1614019) (lf 1614019)) (node (lf 2056403) (lf 1008900880974069804) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 8707502788712033533960) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 2483134469) (lf 17114800369) (lf 7674737325460087685134) (lf 2483134469)) (node (lf 59926403964965) (lf 14228414548) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 136349911810076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 963880277192065096) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136196747268) (lf 3162407) (lf 8560226090190170095654) (lf 81000834017453136196747268)) (node (lf 93091568025198314593222676) (lf 810742501865848876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53331750395921) (lf 131953610063926) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930667) (lf 1130534357749841932) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 954875284275494988) (lf 2056363) (lf 2056363)) (node (lf 14967038151) (lf 9297942725255005323292) (lf 14967038151) (lf 14967038151)) (node (lf 1657386792527921232) (lf 1130534360702631992) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 15033680028) (lf 548880) (lf 15033680028) (lf 15033680028)) (node (lf 125908377247941) (lf 638992) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305045) (lf 8855256906177794457646) (lf 15101305045) (lf 15101305045)) (node (lf 16309215415) (lf 8560172030501967134728) (lf 16309215415) (lf 16309215415)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 7305739396888977145876) (lf 1543577607)) (node (lf 12684992653) (lf 16644595832) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 138549069316126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547845) (lf 1117009263874179150) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3391797) (lf 9002947957855609290808) (lf 17043571204103)) (node (lf 1499191) (lf 918829986596020270) (lf 1499191) (lf 1499191)) (node (lf 7718215763) (lf 116561655005256) (lf 7718215763) (lf 7718215763)) (node (lf 139104127639757) (lf 1130504671472320532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256632915856606773254) (lf 3309923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16980091061) (lf 117653516173379) (lf 16980091061) (lf 16980091061)) (node (lf 12691900407449987481672) (lf 7379472335485979164702) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1974481) (lf 1044943975603830854) (lf 1974481) (lf 1974481))) (node (node (lf 10773348923200854310916) (lf 112155286855696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 86865713807376) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523604055) (lf 9150593962542034059310) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988130267192) (lf 9002983960264349253640) (lf 1693419988130267192) (lf 1693419988130267192)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 8781397859094644441110) (lf 11208417415)) (node (lf 16040452267) (lf 954852741669879836) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 98967723868206) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911015) (lf 9372081019704308629600) (lf 16040911015) (lf 16040911015))) (node (node (lf 95668115988618) (lf 3522881) (lf 8707836088069808390212) (lf 95668115988618)) (node (lf 35737953558581) (lf 1116991674574110772) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400632900) (lf 14362001486) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298240007367613317292) (lf 1130531059885998102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 237595) (lf 3482023) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 1080980471888609364) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 7379508371979579588652) (lf 761939) (lf 761939)) (node (lf 68727329169461) (lf 1130534362850115672) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282355879) (lf 138551552344080) (lf 12282355879) (lf 12282355879)) (node (lf 57730333745223) (lf 1135006070465789968) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401457315920) (lf 9298239976024551850036) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16712016089) (lf 6124985643284297842702) (lf 16712016089) (lf 16712016089)))))) (node (node (node (node (node (lf 155653) (lf 1040507) (lf 6789077437138304417806) (lf 155653)) (node (lf 1368229) (lf 13087506460) (lf 1368229) (lf 1368229)) (node (lf 44535120437257) (lf 116553870213136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1843421) (lf 9298059833138968330294) (lf 1843421) (lf 1843421))) (node (node (lf 40133315338247) (lf 3244303) (lf 7674728322658879438870) (lf 40133315338247)) (node (lf 16040452239) (lf 1116999920441557020) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132620) (lf 11677581358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642343) (lf 1130485978969063432) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 44531361898505) (lf 3260741) (lf 8707800060372300988486) (lf 44531361898505)) (node (lf 1405189058732695606) (lf 100066497511478) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 117112149942421) (lf 17046683726) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856897103) (lf 1130504672546062372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1269907) (lf 3506547) (lf 1269907) (lf 1269907)) (node (lf 17114325151) (lf 1008923970718318659) (lf 17114325151) (lf 17114325151)) (node (lf 778267) (lf 94563235004460) (lf 778267) (lf 778267)) (node (lf 134706483601589) (lf 1130537662458789992) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1335435) (lf 1720444884832075870) (lf 8560036925811680657422) (lf 1335435)) (node (lf 3154468875) (lf 548928) (lf 3154468875) (lf 3154468875)) (node (lf 128106595147913) (lf 95667980976156) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925351) (lf 138546787237952) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3522845) (lf 7674737337554715590692) (lf 13624500363)) (node (lf 16308953267) (lf 954870333990141982) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434573) (lf 131953475846196) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712016073) (lf 1130537656016338952) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 8707908156658962727000) (lf 7748434236364146507923)) (node (lf 1564861) (lf 136347495456832) (lf 1564861) (lf 1564861)) (node (lf 103366625961301253300994070) (lf 136355548954736) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1080995317913796782) (lf 1130522264866586662) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399830) (lf 3506557) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 1144050657881211000) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810525) (lf 9371900847131911159852) (lf 1810525) (lf 1810525)) (node (lf 17114800371) (lf 7674521149379438624776) (lf 17114800371) (lf 17114800371)))) (node (node (node (lf 9463472261) (lf 16980517089) (lf 7969930266636251168782) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 14362001475) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181295691) (lf 98966650126366) (lf 7181295691) (lf 7181295691)) (node (lf 7315693605) (lf 9298239987019668127816) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3326247) (lf 8560172056890246201400) (lf 112710479093893)) (node (lf 134702322573477) (lf 94568939372588) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192721) (lf 13690830912) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722662957) (lf 747682759824424974) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 1080976071694614604) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 7822338307344378200092) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 1130517868833275972) (lf 16175194345) (lf 16175194345))) (node (node (lf 319523) (lf 86865915133968) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 16643981328) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353237) (lf 1144009971319963694) (lf 16980353237) (lf 16980353237)) (node (lf 1144050661036179670) (lf 8560181037701221892104) (lf 1144050661036179670) (lf 1144050661036179670)))) (node (node (node (lf 4764852231) (lf 3326211) (lf 8781695095570539806740) (lf 4764852231)) (node (lf 1433647) (lf 17046986878) (lf 1433647) (lf 1433647)) (node (lf 130306155323595) (lf 11543248940) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449944167) (lf 1135030259721961550) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863553039) (lf 3277113) (lf 8781713129760258621496) (lf 43433863553039)) (node (lf 11437260579666835947542) (lf 1135002774548742190) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 14295916691) (lf 138551887888456) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091597) (lf 1130533258775068692) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532435) (lf 3309929) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 131954482479182) (lf 1564735) (lf 1564735)) (node (lf 123709622493385) (lf 9371729702649489375262) (lf 123709622493385) (lf 123709622493385)) (node (lf 1990867) (lf 972891874627551259) (lf 1990867) (lf 1990867))) (node (node (lf 15369347237) (lf 116553870237712) (lf 15369347237) (lf 15369347237)) (node (lf 1035937878814244998) (lf 900814488306286608) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321431) (lf 900818886755680308) (lf 15101321431) (lf 15101321431)) (node (lf 16712114393) (lf 7674485122781442850828) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 548871) (lf 2056435) (lf 7969669057857863204878) (lf 548871)) (node (lf 15637880999) (lf 11544059948) (lf 15637880999) (lf 15637880999)) (node (lf 57730333810761) (lf 918844280247222288) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843409) (lf 1080963973643878454) (lf 1843409) (lf 1843409))) (node (node (lf 1188989885118226438) (lf 3490065) (lf 8707754997987748134934) (lf 1188989885118226438)) (node (lf 1974447) (lf 774708756708950046) (lf 1974447) (lf 1974447)) (node (lf 44535523106831) (lf 131953073193006) (lf 44535523106831) (lf 44535523106831)) (node (lf 13282160193960349040712) (lf 882790748243132424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1225023080250851336) (lf 3211591) (lf 8707836089169320017990) (lf 1225023080250851336)) (node (lf 136351858475188) (lf 1008913531129298998) (lf 136351858475188) (lf 136351858475188)) (node (lf 134705007206597) (lf 136353669906516) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856700463) (lf 936838892849070116) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10478164998020038606868) (lf 3375481) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175926223028284) (lf 1135024766928781398) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810643) (lf 900814488709169196) (lf 1810643) (lf 1810643)) (node (lf 136905641205941) (lf 6789032397843495747592) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544365527102) (lf 7305739393590442262542) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 13423370312) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906181) (lf 109961632350236) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990891) (lf 1080987063388209216) (lf 1990891) (lf 1990891))) (node (node (lf 24740152582155) (lf 3473695) (lf 8781587017975575740452) (lf 24740152582155)) (node (lf 31339638464533) (lf 1116999920575774750) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523123217) (lf 12214337590) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726091) (lf 1130494775330652172) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801122323) (lf 3408215) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564851) (lf 1008916278633300040) (lf 1564851) (lf 1564851)) (node (lf 122610110881991) (lf 139654620758136) (lf 122610110881991) (lf 122610110881991)) (node (lf 1974385) (lf 1130537658029604902) (lf 1974385) (lf 1974385))) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 11543085072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321693) (lf 9371954890327439704108) (lf 6510321693) (lf 6510321693)) (node (lf 17114800343) (lf 7674593206973476683784) (lf 17114800343) (lf 17114800343)))) (node (node (node (lf 11074117765) (lf 139654890193120) (lf 9002947934765865107470) (lf 11074117765)) (node (lf 11611234445) (lf 15033172035) (lf 11611234445) (lf 11611234445)) (node (lf 1053954476615417994) (lf 112160789856286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906709733) (lf 1117004865827618892) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 3457325) (lf 8560181064089500958776) (lf 918820095354028164)) (node (lf 134702322458773) (lf 1008913530458210348) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 15033172032) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792233005) (lf 891797947900542990) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248530) (lf 3473761) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074909) (lf 1117004865827602499) (lf 4094074909) (lf 4094074909)) (node (lf 66526963769431) (lf 8265096193911231774748) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175177961) (lf 1130531062973005892) (lf 16175177961) (lf 16175177961))) (node (node (lf 1368227) (lf 98966985670672) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 900805692213133328) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980353181) (lf 8265060175009817395246) (lf 16980353181) (lf 16980353181)) (node (lf 1144050660230742198) (lf 8560226073697495678984) (lf 1144050660230742198) (lf 1144050660230742198)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 6789149499130388987926) (lf 9597689991)) (node (lf 11142112669538808283150) (lf 783715955829489692) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 116559775957036) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927719) (lf 1144050653250650190) (lf 7449927719) (lf 7449927719))) (node (node (lf 81604190059559036492267526) (lf 3506491) (lf 9002902928456405270596) (lf 81604190059559036492267526)) (node (lf 12416639127) (lf 918833290969448500) (lf 12416639127) (lf 12416639127)) (node (lf 8929188018558074372242) (lf 117661435084876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 747682760361295894) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782210711) (lf 3342701) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 138551552344142) (lf 8523358271) (lf 8523358271)) (node (lf 9150593986187843240136) (lf 7896125284738862252062) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 66528306159701) (lf 1044949473161969744) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99517413499013) (lf 131952334995472) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 954858784151683088) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038111) (lf 8855337974269622157364) (lf 14967038111) (lf 14967038111)) (node (lf 2039993) (lf 6789149493632830849036) (lf 2039993) (lf 2039993))))) (node (node (node (node (lf 1204357) (lf 14020088513050675347516) (lf 6125057700878335901710) (lf 1204357)) (node (lf 1515657) (lf 11677491246) (lf 1515657) (lf 1515657)) (node (lf 114912455614661) (lf 136347495546896) (lf 114912455614661) (lf 114912455614661)) (node (lf 942183) (lf 9371909859828724056118) (lf 942183) (lf 942183))) (node (node (lf 109960357789828) (lf 3277077) (lf 8560226081394077073430) (lf 109960357789828)) (node (lf 3691421747) (lf 819744752982736926) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 100067638165556) (lf 61028197523471) (lf 61028197523471)) (node (lf 132506789404873) (lf 936833943771676680) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570207763) (lf 3375437) (lf 8560262142076933308496) (lf 5570207763)) (node (lf 499739) (lf 10939383872) (lf 499739) (lf 499739)) (node (lf 8117540287063797563540) (lf 131955757547606) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 110620845065368920025317422) (lf 1130533259848810532) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12684861589) (lf 3539321) (lf 12684861589) (lf 12684861589)) (node (lf 581699) (lf 1135030262339436640) (lf 581699) (lf 581699)) (node (lf 1827019) (lf 9371846803936382615596) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 8707493781512778776584) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483101701) (lf 17114833145) (lf 9002839848374808018958) (lf 2483101701)) (node (lf 15771984011) (lf 1335374) (lf 15771984011) (lf 15771984011)) (node (lf 8560262142083443769540) (lf 117658213859356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 918844280381472840) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3227941) (lf 7674728331454972461094) (lf 42334217707533)) (node (lf 93089501971846011145191444) (lf 1144003926154002462) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 116560447045686) (lf 62127843418185) (lf 62127843418185)) (node (lf 15772246187) (lf 1130522263121756172) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182836931262867980292) (lf 3211609) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466523) (lf 112155421147203) (lf 1466523) (lf 1466523)) (node (lf 14430134471) (lf 783712102304301084) (lf 14430134471) (lf 14430134471)) (node (lf 62129722695761) (lf 1130522266074546232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15100797085) (lf 3539327) (lf 15100797085) (lf 15100797085)) (node (lf 125908377215173) (lf 524304) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369933) (lf 7379517380278345973806) (lf 8389369933) (lf 8389369933)) (node (lf 16711868599) (lf 7305793433487435923464) (lf 16711868599) (lf 16711868599)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 7674521155976508391444) (lf 13221798021)) (node (lf 12684992677) (lf 16107724912) (lf 12684992677) (lf 12684992677)) (node (lf 59928820162573) (lf 123155906297886) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443613413) (lf 8855446073854818779212) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3457327) (lf 8560226100085774745656) (lf 1171471)) (node (lf 9002839869819446395028) (lf 810743601377476654) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 17046683712) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 110016824868412175078228012) (lf 1130534357884059662) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47830836371475) (lf 3162467) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107741) (lf 1144026463994478659) (lf 8389107741) (lf 8389107741)) (node (lf 66526963769417) (lf 9372026939125384740892) (lf 66526963769417) (lf 66526963769417)) (node (lf 16175145169) (lf 1130517868967493702) (lf 16175145169) (lf 16175145169))) (node (node (lf 29140078338053) (lf 109955995164688) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 1144000075715018768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523620447) (lf 1135002771931119662) (lf 8523620447) (lf 8523620447)) (node (lf 66528306077753) (lf 8560262102494514708488) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 7969741119849947774998) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 918820090991370268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960662733) (lf 136350985551916) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257863) (lf 9372062998708729348180) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3440961) (lf 8781587035567761784900) (lf 783713206178758790)) (node (lf 12282290327) (lf 954862087988478004) (lf 12282290327) (lf 12282290327)) (node (lf 48933972254741) (lf 138552156323916) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855504637150434525356) (lf 1130512368188047382) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870385950048390) (lf 3375473) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4228243487) (lf 1008922871206674499) (lf 4228243487) (lf 4228243487)) (node (lf 1117015867454570696) (lf 9372062969021915398174) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727597867061) (lf 1044953871208480856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10846928735012479320070) (lf 136352529055760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 954862082686615568) (lf 48933703852103) (lf 48933703852103)) (node (lf 12986944728738600517712) (lf 7822338320538517733428) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16712114409) (lf 8560226075896518934540) (lf 16712114409) (lf 16712114409))))) (node (node (node (node (lf 1204359) (lf 16980549821) (lf 7231871352502177021966) (lf 1204359)) (node (lf 1044936279761125512) (lf 12215148598) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013063) (lf 1144030862041055248) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925349) (lf 1008918473160097856) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3375389) (lf 7674593222366639472676) (lf 11476770955)) (node (lf 12282405043) (lf 89620801503262) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 12080234548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712016101) (lf 1044920334828765192) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161191059) (lf 3539277) (lf 8707908152260916215888) (lf 14161191059)) (node (lf 516123) (lf 117653516083264) (lf 516123) (lf 516123)) (node (lf 9003002018649834291348) (lf 131956428636256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773485231) (lf 1130511269750145062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 8117414155484147122316) (lf 3391869) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 1117024657037197379) (lf 1630403) (lf 1630403)) (node (lf 1728667) (lf 1080958476085739564) (lf 1728667) (lf 1728667)) (node (lf 9298276040563618382004) (lf 7674512142180183867400) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 4630618117) (lf 17114800353) (lf 7969885230639977381902) (lf 4630618117)) (node (lf 59926403964941) (lf 14227767363) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 138548935098396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 1008916274136858696) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3211559) (lf 8707800042780114944038) (lf 95118293049483)) (node (lf 101716973740197) (lf 819749701120606252) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418129) (lf 136351656640566) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722712141) (lf 1130537656284774412) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056347) (lf 963882476215304259) (lf 2056347) (lf 2056347)) (node (lf 122609976533143) (lf 9371729701549977747484) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 1130537659237564472) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1835166) (lf 1597456) (lf 1835166) (lf 1835166)) (node (lf 117111747289221) (lf 14227767312) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101305037) (lf 9371765740242601426990) (lf 15101305037) (lf 15101305037)) (node (lf 17114652887) (lf 8707745983091911983112) (lf 17114652887) (lf 17114652887)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 7674674278363839266836) (lf 2617319431)) (node (lf 15906218125) (lf 16912769148) (lf 15906218125) (lf 15906218125)) (node (lf 100344827885064449117683724) (lf 139648580960286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16443547813) (lf 1144030862041055310) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226311) (lf 3424565) (lf 8560262128882793775160) (lf 25839664226311)) (node (lf 31339772796967) (lf 95668451000366) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933395) (lf 117661166649416) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639725) (lf 1130512368053829652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777031044682629126) (lf 3342691) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 117660831105102) (lf 12684992669) (lf 12684992669)) (node (lf 123709622509781) (lf 7895981169550786134046) (lf 123709622509781) (lf 123709622509781)) (node (lf 1990771) (lf 1130531063107223622) (lf 1990771) (lf 1990771))) (node (node (lf 10773348927598900822020) (lf 10939383824) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007083520135) (lf 86866653331472) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376054815) (lf 9371954891426951331886) (lf 6376054815) (lf 6376054815)) (node (lf 1693419988130136120) (lf 8707908112678497615880) (lf 1693419988130136120) (lf 1693419988130136120)))) (node (node (node (lf 13355901063) (lf 3178765) (lf 9002758787979561713686) (lf 13355901063)) (node (lf 12819226791) (lf 954870333855924252) (lf 12819226791) (lf 12819226791)) (node (lf 130305886822541) (lf 100067235512366) (lf 130305886822541) (lf 130305886822541)) (node (lf 1892551) (lf 137997836312584) (lf 1892551) (lf 1892551))) (node (node (lf 95668115988614) (lf 3547567) (lf 9002983993249698086980) (lf 95668115988614)) (node (lf 66524279136309) (lf 1135014320561684532) (lf 66524279136309) (lf 66524279136309)) (node (lf 102762089264516544363790356) (lf 15033172046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1957999) (lf 1130533258909286422) (lf 1957999) (lf 1957999))) (node (node (lf 253979) (lf 3506545) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 1117009266760155220) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 7822230229749414133804) (lf 761931) (lf 761931)) (node (lf 112434528969722038816768052) (lf 1098997064119549979) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11745419399) (lf 139648916504592) (lf 11745419399) (lf 11745419399)) (node (lf 48933166964745) (lf 954863182198259728) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401323098192) (lf 9372026952319524274228) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 16712016057) (lf 7305577264003856629774) (lf 16712016057) (lf 16712016057)))))) (node (node (node (node (node (lf 548869) (lf 1007731) (lf 7231799294908138962958) (lf 548869)) (node (lf 1515687) (lf 10940039198) (lf 1515687) (lf 1515687)) (node (lf 57730333745221) (lf 131948912050192) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101272273) (lf 9371846809433940754486) (lf 15101272273) (lf 15101272273))) (node (node (lf 1188959098322862084) (lf 3375377) (lf 7674737329858134196246) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 1134992876326379548) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 116559910174766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642313) (lf 1130493675550572552) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361882121) (lf 3293509) (lf 8781587036667273412678) (lf 44531361882121)) (node (lf 12416639157) (lf 100060793167926) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 117661971955796) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856897071) (lf 1130511269615927332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 3277173) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702584) (lf 1080981565829988419) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 680011) (lf 954857684640202796) (lf 680011) (lf 680011)) (node (lf 139104933028053) (lf 1130534364192292972) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1597579) (lf 1720444884832075838) (lf 8707610878401625505806) (lf 1597579)) (node (lf 7181033515) (lf 1597504) (lf 7181033515) (lf 7181033515)) (node (lf 119311039013061) (lf 98966515908636) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990887) (lf 1008922871206674496) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 7969930278730879074340) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 963877533244899358) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 136351522422836) (lf 44535523155985) (lf 44535523155985)) (node (lf 9150666052579048063176) (lf 1130484879725854732) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3424597) (lf 8781695132953935151192) (lf 1220629)) (node (lf 1548467) (lf 138549404860480) (lf 1548467) (lf 1548467)) (node (lf 12617996333166656897046) (lf 138554572243056) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1144046262788374702) (lf 1130531060959739942) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10551960982613777399822) (lf 3539325) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115943860034904130) (lf 1144052854756982908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321749) (lf 8855446056262632734764) (lf 6510321749) (lf 6510321749)) (node (lf 16712098007) (lf 7674584199774221926408) (lf 16712098007) (lf 16712098007)))) (node (node (node (lf 10000343173) (lf 16712081633) (lf 8560226076996030562318) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 14362894422) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 100066161770526) (lf 15772262603) (lf 15772262603)) (node (lf 7852564549) (lf 963882476215320652) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3309867) (lf 9002893914660080746552) (lf 112711552835717)) (node (lf 134702322573461) (lf 954857689941966892) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 639040) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727060930637) (lf 1130494775464869902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283269) (lf 3375457) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 1080976068271767619) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 8265060165114212745244) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194321) (lf 972885277557686299) (lf 16175194321) (lf 16175194321))) (node (node (lf 352291) (lf 107212987154448) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 16912449552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832803997) (lf 900815588220796974) (lf 14832803997) (lf 14832803997)) (node (lf 1144050661036179638) (lf 8707754990291166740488) (lf 1144050661036179638) (lf 1144050661036179638)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 6125057705276382412822) (lf 2617434119)) (node (lf 61026049810471) (lf 17046683715) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 109962706092076) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274567) (lf 1144037459110920270) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794827) (lf 3309881) (lf 7674737355146901635140) (lf 43432789794827)) (node (lf 11437260579116744491030) (lf 1144009973803499566) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16309215443) (lf 139651399532616) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091565) (lf 1130534358286712852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118209782145171) (lf 3342697) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 136350381572174) (lf 4362592311) (lf 4362592311)) (node (lf 136904298930389) (lf 9371765731446508404766) (lf 136904298930389) (lf 136904298930389)) (node (lf 1990835) (lf 972891879123910736) (lf 1990835) (lf 1990835))) (node (node (lf 12148056197) (lf 117653516083216) (lf 12148056197) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 918828887084204048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114603743) (lf 7822320306140008218676) (lf 17114603743) (lf 17114603743)) (node (lf 16712114361) (lf 7231790286609372577804) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056427) (lf 8559964868217642598414) (lf 77978150488493595035746308)) (node (lf 1515685) (lf 11543273516) (lf 1515685) (lf 1515685)) (node (lf 48933703852041) (lf 109956397858832) (lf 48933703852041) (lf 48933703852041)) (node (lf 843877) (lf 1135007169977630774) (lf 843877) (lf 843877))) (node (node (lf 1188989885118226436) (lf 3522833) (lf 8781541974282720559126) (lf 1188989885118226436)) (node (lf 1974445) (lf 783715955963707422) (lf 1974445) (lf 1974445)) (node (lf 61028331806735) (lf 136351119769646) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282196222757368004680) (lf 1130511267736879112) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1225023080250834952) (lf 3260743) (lf 8781623065464292442182) (lf 1225023080250834952)) (node (lf 516157) (lf 1080963977066709046) (lf 516157) (lf 516157)) (node (lf 121510330671253) (lf 138552693194836) (lf 121510330671253) (lf 121510330671253)) (node (lf 61030076637231) (lf 1130517866685792292) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10478164998020038606860) (lf 3408249) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028280) (lf 1080987066810892384) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810635) (lf 7822320301741961707564) (lf 1810635) (lf 1810635)) (node (lf 136905641074869) (lf 7674476113383164837896) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 1089541) (lf 2089199) (lf 7674674275065304383502) (lf 1089541)) (node (lf 15772000427) (lf 13691543628) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 112160655638556) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925283) (lf 1117015860944044096) (lf 1925283) (lf 1925283))) (node (node (lf 15944059559941) (lf 3490079) (lf 9002947946860493013028) (lf 15944059559941)) (node (lf 64325255864357) (lf 1134996726899245086) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192783) (lf 109963377180726) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726059) (lf 1130504670935449612) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 3424599) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564843) (lf 1080973874818842696) (lf 1564843) (lf 1564843)) (node (lf 14564384967) (lf 139654889193596) (lf 14564384967) (lf 14564384967)) (node (lf 62129856946281) (lf 1130511270958104632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12819095695) (lf 3441023) (lf 12819095695) (lf 12819095695)) (node (lf 117111747322053) (lf 11677319184) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 9150666019036560490540) (lf 6241820749) (lf 6241820749)) (node (lf 17114800311) (lf 8707610875103090622472) (lf 17114800311) (lf 17114800311)))) (node (node (node (lf 13221601413) (lf 139654890127584) (lf 8560262105793049591822) (lf 13221601413)) (node (lf 15906218155) (lf 15033983072) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 10603839518) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 8265096220299510841420) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3506477) (lf 8781541992974418231352) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 1080958479508570156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 16107044928) (lf 123159329734856) (lf 123159329734856)) (node (lf 110016824881924623630630988) (lf 1130512367651176462) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087049461892) (lf 3490145) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 1135019264605519939) (lf 8389107765) (lf 8389107765)) (node (lf 66526426882121) (lf 9371900838335818137628) (lf 66526426882121) (lf 66526426882121)) (node (lf 16175177961) (lf 1130533261996294212) (lf 16175177961) (lf 16175177961))) (node (node (lf 1400995) (lf 10939269136) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 954848888546885648) (lf 47834057990151) (lf 47834057990151)) (node (lf 1826911) (lf 1008901980485697582) (lf 1826911) (lf 1826911)) (node (lf 1144047361695858870) (lf 8707800026287440527368) (lf 1144047361695858870) (lf 1144047361695858870)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 7231871356900223533078) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 810737553593761820) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 121510062301381) (lf 117659287601196) (lf 121510062301381) (lf 121510062301381)) (node (lf 6912794663) (lf 1144052852273938510) (lf 6912794663) (lf 6912794663))) (node (node (lf 81605370723237347941498886) (lf 3350935) (lf 7969930296323065118788) (lf 81605370723237347941498886)) (node (lf 12282388647) (lf 918833285130903604) (lf 12282388647) (lf 12282388647)) (node (lf 1744981) (lf 123158993305676) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 1130494776001740822) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 819742003734659206) (lf 3162479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309039) (lf 139648916504654) (lf 4228309039) (lf 4228309039)) (node (lf 1008925627905638600) (lf 963857187447881758) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329415253) (lf 1130531063778312272) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 125906229502117) (lf 131948912074768) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 1116988373152940048) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587295) (lf 9150485879449511854132) (lf 17114587295) (lf 17114587295)) (node (lf 16712016089) (lf 7674674273965792755724) (lf 16712016089) (lf 16712016089))))) (node (node (node (node (lf 1335429) (lf 14020088513050675216444) (lf 7305649321597894688782) (lf 1335429)) (node (lf 1908921) (lf 12080930868) (lf 1908921) (lf 1908921)) (node (lf 119310502125765) (lf 138546787237904) (lf 119310502125765) (lf 119310502125765)) (node (lf 843843) (lf 8855446061760190873654) (lf 843843) (lf 843843))) (node (node (lf 1138699) (lf 3293461) (lf 8707800033984021921814) (lf 1138699)) (node (lf 3557187603) (lf 89620801388574) (lf 3557187603) (lf 3557187603)) (node (lf 100949364644900102929465414) (lf 12080119860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257865) (lf 1130517864806744072) (lf 15638257865) (lf 15638257865))) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 8707836094666878156880) (lf 82814444134824463330082835)) (node (lf 1007677) (lf 5235040320) (lf 1007677) (lf 1007677)) (node (lf 9003002018649834406036) (lf 136353804124246) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361574202983892762670) (lf 1130534359360454692) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (node (lf 614467) (lf 1144037461594194016) (lf 614467) (lf 614467)) (node (lf 2056415) (lf 8265060173910305767468) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 6789041405042750504968) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630585349) (lf 17114833137) (lf 7305793436785970806798) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 639043) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 123155772080156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 9298077857433082495048) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3309861) (lf 7674737338654227218470) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 1144001175226966046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535388905489) (lf 117659958689846) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224444023324234301610) (lf 1130531059214909452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046450943836164) (lf 3277145) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2056371) (lf 112163272900684) (lf 2056371) (lf 2056371)) (node (lf 118211661586583) (lf 7822203199355556839452) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792662171728) (lf 1130531062167699512) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1294492) (lf 1335363) (lf 1294492) (lf 1294492)) (node (lf 117111478853765) (lf 13422362640) (lf 117111478853765) (lf 117111478853765)) (node (lf 6241755165) (lf 7896026214343152943150) (lf 6241755165) (lf 6241755165)) (node (lf 17114751191) (lf 7674728314962298044424) (lf 17114751191) (lf 17114751191)))) (node (node (node (lf 1105927) (lf 3187075) (lf 7674584206371291693076) (lf 1105927)) (node (lf 11611185293) (lf 16644333688) (lf 11611185293) (lf 11611185293)) (node (lf 59928551661581) (lf 131951999451166) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676933) (lf 9150593979034708475980) (lf 15906676933) (lf 15906676933))) (node (node (lf 25839664226315) (lf 3506479) (lf 8707800052675719594040) (lf 25839664226315)) (node (lf 9002857884217955877012) (lf 95668450885678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 112163608428616) (lf 1728595) (lf 1728595)) (node (lf 132507057873101) (lf 1130493676355878932) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47830836371463) (lf 3195235) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058221) (lf 116553870327875) (lf 12685058221) (lf 12685058221)) (node (lf 12691900403601495457864) (lf 9372062967922403770396) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1974505) (lf 972886381565771846) (lf 1974505) (lf 1974505))) (node (node (lf 55528894341157) (lf 109964249595920) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 783713199668314128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338079) (lf 8265096203806836424750) (lf 6510338079) (lf 6510338079)) (node (lf 66528305946681) (lf 8707836055084459556872) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 8560036930209727168534) (lf 11208351879)) (node (lf 11745452199) (lf 89620667285532) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 138550008840236) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958119) (lf 9150666047623862812768) (lf 1958119) (lf 1958119))) (node (node (lf 86871016292486) (lf 3473729) (lf 9002947964452679057476) (lf 86871016292486)) (node (lf 7010591510958326464662) (lf 1008905283517022260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 139651667968076) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368015970476) (lf 1130517865746268182) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419851398) (lf 3408241) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341871) (lf 1080980469741125716) (lf 8523341871) (lf 8523341871)) (node (lf 1117015867454554312) (lf 7822203208151649861676) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 66528305913909) (lf 1130531064315183192) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10847144907794593103878) (lf 138549404860432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874311) (lf 1080962874132037648) (lf 57729796874311) (lf 57729796874311)) (node (lf 1585320401457348696) (lf 1080962874132250676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16712114393) (lf 9002947933666353479692) (lf 16712114393) (lf 16712114393))))) (node (node (node (node (lf 1335431) (lf 16980353213) (lf 7305658328797149446158) (lf 1335431)) (node (lf 1400875) (lf 12214362166) (lf 1400875) (lf 1400875)) (node (lf 128107132035271) (lf 1135043453861691408) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990885) (lf 116553870327872) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3391773) (lf 7231952429390097743908) (lf 13624254603)) (node (lf 12148170899) (lf 86866653634590) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929432590) (lf 116560312827956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638241481) (lf 1130531058946473992) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3359055) (lf 8781695128555888640080) (lf 12013723795)) (node (lf 1007679) (lf 123156241842240) (lf 1007679) (lf 1007679)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 1130512369261789222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 1135039058432458864) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 1116987273641574444) (lf 2056395) (lf 2056395)) (node (lf 9150688575524852891828) (lf 7969660047360073564168) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 2483200005) (lf 17114734817) (lf 8560181040999756775438) (lf 2483200005)) (node (lf 59926403915789) (lf 14228676692) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 139648446742556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 1080973869248528456) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093899) (lf 3227943) (lf 7305793459875714990136) (lf 112710479093899)) (node (lf 101716973740181) (lf 94568939257900) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192777) (lf 138550679928886) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722712109) (lf 1130484879860072462) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (node (lf 9224227824150015983770) (lf 1008918477656555596) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038103) (lf 1134992876326354972) (lf 14967038103) (lf 14967038103)) (node (lf 16175194349) (lf 891820483057057819) (lf 16175194349) (lf 16175194349))) (node (node (lf 1835164) (lf 89620666875920) (lf 1835164) (lf 1835164)) (node (lf 8412670172896167502018) (lf 14362001424) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980386013) (lf 954858784151830574) (lf 16980386013) (lf 16980386013)) (node (lf 17114652855) (lf 9002893888271801679880) (lf 17114652855) (lf 17114652855)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 8781478922788425629716) (lf 4764803079)) (node (lf 130304812884133) (lf 16912449603) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 95669054717996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15369543845) (lf 1008923970718318670) (lf 15369543845) (lf 15369543845))) (node (node (lf 43431850270727) (lf 3359031) (lf 9002983986652628320312) (lf 43431850270727)) (node (lf 31339772698647) (lf 954858789453594670) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718232147) (lf 123158724870216) (lf 7718232147) (lf 7718232147)) (node (lf 130307900154029) (lf 1130517865612050452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10256777044238822162438) (lf 3178857) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091053) (lf 123156241842254) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 9150359766565317345310) (lf 119311441764553) (lf 119311441764553)) (node (lf 13651140117478999998514) (lf 1130533262130511942) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 88255274414894044026257412) (lf 5235040272) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 1116979577059786768) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523604047) (lf 7379517383576880857140) (lf 8523604047) (lf 8523604047)) (node (lf 1693419987324829752) (lf 9003056017858387312648) (lf 1693419987324829752) (lf 1693419987324829752)))) (node (node (node (lf 13356032135) (lf 3195149) (lf 7305739397988488773654) (lf 13356032135)) (node (lf 11745419407) (lf 1008895937198424092) (lf 11745419407) (lf 11745419407)) (node (lf 8707854109071898132676) (lf 11677466670) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1892519) (lf 1130480481410842632) (lf 1892519) (lf 1892519))) (node (node (lf 783713206178758790) (lf 3178821) (lf 8707908145663846449220) (lf 783713206178758790)) (node (lf 66524816023607) (lf 1144013272338382900) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762974726248130400632852) (lf 16107044942) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856929871) (lf 1130534358420930582) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 221203) (lf 3539313) (lf 221203) (lf 221203)) (node (lf 17114325175) (lf 1135023662652096579) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 9297969755648862617644) (lf 1007709) (lf 1007709)) (node (lf 136905641320661) (lf 1130537661385048152) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282290311) (lf 139646432993296) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 1135007169977434128) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101321425) (lf 1008906378532094006) (lf 15101321425) (lf 15101321425)) (node (lf 16711884985) (lf 8559955861018387841038) (lf 16711884985) (lf 16711884985)))))) (node (node (node (node (node (lf 155655) (lf 2072827) (lf 7305586271203111387150) (lf 155655)) (node (lf 1368201) (lf 10603749406) (lf 1368201) (lf 1368201)) (node (lf 48933166948361) (lf 138546787123216) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101272273) (lf 8265060179407863906358) (lf 15101272273) (lf 15101272273))) (node (node (lf 9740205138888510980100) (lf 3408145) (lf 7969885235038023893014) (lf 9740205138888510980100)) (node (lf 1433773) (lf 1144003926019784732) (lf 1433773) (lf 1433773)) (node (lf 8707854109071898083468) (lf 117659421818926) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751488355205487820872) (lf 1130494775062216712) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1224988445433233416) (lf 3342661) (lf 9002947965552190685254) (lf 1224988445433233416)) (node (lf 136901614297269) (lf 107214598160438) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311307415701) (lf 123159530176596) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574799) (lf 891802896575283236) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1286173) (lf 3309941) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 1135024764781297750) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 104576584825608356753915930) (lf 1008900880973955116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028021) (lf 1130537662727225452) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1335443) (lf 1720444884831944766) (lf 8781397854696597929998) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 13423108168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 100066027552796) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892547) (lf 1080980466318344256) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3408159) (lf 8560226089090658467876) (lf 1155085)) (node (lf 1482805) (lf 1008895937332641822) (lf 1482805) (lf 1482805)) (node (lf 53331750412361) (lf 138550545711156) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 1130485979237498892) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 3539285) (lf 9003056061838852423768) (lf 29139004465171)) (node (lf 1548459) (lf 139648916504640) (lf 1548459) (lf 1548459)) (node (lf 119311441748167) (lf 139654083887216) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144046262788341934) (lf 1130533259983028262) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546511) (lf 3359103) (lf 10671546511) (lf 10671546511)) (node (lf 97926090784102505085681668) (lf 10469212176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321741) (lf 9150593961442522431532) (lf 6510321741) (lf 6510321741)) (node (lf 16712097975) (lf 7969732104954111623176) (lf 16712097975) (lf 16712097975)))) (node (node (node (lf 13221568645) (lf 1144052860462170336) (lf 8707800029585975410702) (lf 13221568645)) (node (lf 11068532865973856010252) (lf 15033172003) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 10603724830) (lf 13758980235) (lf 13758980235)) (node (lf 7852564517) (lf 1008918473160114252) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3375405) (lf 7674737348549831868472) (lf 112711552966797)) (node (lf 103916265447573) (lf 954857684640227372) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 14227767360) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930605) (lf 1130504671069667342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 810733704834072708) (lf 3408225) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389140541) (lf 1080976073842098252) (lf 8389140541) (lf 8389140541)) (node (lf 66526426882133) (lf 1080949679992717340) (lf 66526426882133) (lf 66526426882133)) (node (lf 1974511) (lf 972885282054144068) (lf 1974511) (lf 1974511))) (node (node (lf 417827) (lf 94568939094032) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 17046683664) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 7896107279136445759534) (lf 16980353229) (lf 16980353229)) (node (lf 1144050661036048566) (lf 9002902895471056437256) (lf 1144050661036048566) (lf 1144050661036048566)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 7305649325995941199894) (lf 4764917767)) (node (lf 61027123585063) (lf 17047249022) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886871749) (lf 112161729380396) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274535) (lf 1117024657037197390) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863536651) (lf 3359035) (lf 7969885260326791331908) (lf 43433863536651)) (node (lf 12416639155) (lf 98960543318068) (lf 12416639155) (lf 12416639155)) (node (lf 14430134419) (lf 13690847308) (lf 14430134419) (lf 14430134419)) (node (lf 132507057627309) (lf 1130537656821645332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985488007) (lf 3195245) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 136352529055822) (lf 4362592303) (lf 4362592303)) (node (lf 136903762026697) (lf 900806792127774750) (lf 136903762026697) (lf 136903762026697)) (node (lf 16309182643) (lf 972891876976427088) (lf 16309182643) (lf 16309182643))) (node (node (lf 15369412773) (lf 117660831105040) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575395639430) (lf 1135001672419213328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321375) (lf 7896107282434980642868) (lf 15101321375) (lf 15101321375)) (node (lf 2040041) (lf 8559955859918876213260) (lf 2040041) (lf 2040041))))) (node (node (node (node (lf 1106053) (lf 2072701) (lf 8781325797102559870990) (lf 1106053)) (node (lf 1351817) (lf 13087637548) (lf 1351817) (lf 1351817)) (node (lf 57729796874249) (lf 1080973869248479248) (lf 57729796874249) (lf 57729796874249)) (node (lf 827459) (lf 1144014369366589494) (lf 827459) (lf 827459))) (node (node (lf 13490004103) (lf 3522835) (lf 9002902903167637831702) (lf 13490004103)) (node (lf 16107552940) (lf 878297595452440606) (lf 16107552940) (lf 16107552940)) (node (lf 61028197556295) (lf 138550143057966) (lf 61028197556295) (lf 61028197556295)) (node (lf 13282196226605860044872) (lf 891797947497889800) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1204243) (lf 3293511) (lf 9002983994349209714758) (lf 1204243)) (node (lf 499763) (lf 1144014371850010678) (lf 499763) (lf 499763)) (node (lf 134704470204565) (lf 139652204838996) (lf 134704470204565) (lf 134704470204565)) (node (lf 61029808201775) (lf 1130522264732368932) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 85837127663780156267462668) (lf 3424633) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 175926223011896) (lf 1080987068958376032) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056413) (lf 8855337969871575646252) (lf 2056413) (lf 2056413)) (node (lf 139104664461525) (lf 7969624018563054534664) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 872488965) (lf 2089183) (lf 7969822180245194080270) (lf 872488965)) (node (lf 11745452171) (lf 13690830915) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 10469621788) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 1144037459110920256) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3178789) (lf 8560262117887677497380) (lf 24740957921293)) (node (lf 64325255864341) (lf 1134993975838007326) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 112162400469046) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 1130512367516958732) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 3490135) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 1135017070347386952) (lf 2056383) (lf 2056383)) (node (lf 119311441649815) (lf 8264916049926136627228) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856946257) (lf 1130512370469748792) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14966579343) (lf 3473791) (lf 14966579343) (lf 14966579343)) (node (lf 125907840344261) (lf 12080021520) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369941) (lf 9372062976718496792620) (lf 8389369941) (lf 8389369941)) (node (lf 16711999703) (lf 7674674271766769500168) (lf 16711999703) (lf 16711999703)))) (node (node (node (lf 11074183301) (lf 139654621692128) (lf 9002983963562884136974) (lf 11074183301)) (node (lf 95119232770189) (lf 16107462768) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162629) (lf 116558836432926) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241477) (lf 9298113888429124780108) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 3522861) (lf 9002902921859335503928) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 1135001675037114412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 16643981376) (lf 131956429430988) (lf 131956429430988)) (node (lf 110016824881924623630630956) (lf 1130517865209397262) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087519248516) (lf 3514795) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094009373) (lf 1135019269370642508) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769429) (lf 8855446047466539712540) (lf 66526963769429) (lf 66526963769429)) (node (lf 1974509) (lf 1130534361507938372) (lf 1974509) (lf 1974509))) (node (node (lf 1466531) (lf 4496818192) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 1116978477548142608) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6510338135) (lf 1080959575597367342) (lf 6510338135) (lf 6510338135)) (node (lf 2039929) (lf 8781587002582412951560) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 7305658333195195957270) (lf 11208302727)) (node (lf 11142328842320922066958) (lf 89620667170844) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323589) (lf 123156845821996) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927463) (lf 8855446078252865290324) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3375425) (lf 8560226106682844512324) (lf 96217938911371)) (node (lf 12282388631) (lf 98966985883700) (lf 12282388631) (lf 12282388631)) (node (lf 64327135158341) (lf 131955086458956) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127393965) (lf 1130504671606538262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309023) (lf 139646433083459) (lf 4228309023) (lf 4228309023)) (node (lf 1117015867454570708) (lf 1116979577060179998) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329415221) (lf 1130534362313244752) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8412526040113556504708) (lf 131954482479120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1135002771930857488) (lf 57729259987013) (lf 57729259987013)) (node (lf 1843297) (lf 9298059832039456702516) (lf 1843297) (lf 1843297)) (node (lf 16712016057) (lf 7969822179145682452492) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 1597573) (lf 14020088513050138345532) (lf 7674584203072756809742) (lf 1597573)) (node (lf 1908873) (lf 12080144436) (lf 1908873) (lf 1908873)) (node (lf 128106595147973) (lf 1117009263874179088) (lf 128106595147973) (lf 128106595147973)) (node (lf 106994141370981130044981282) (lf 9371954895824997842998) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1006739467) (lf 3162391) (lf 8781587010278994346006) (lf 1006739467)) (node (lf 7717953587) (lf 900806791725080606) (lf 7717953587) (lf 7717953587)) (node (lf 100948774286038799349235726) (lf 109963242962996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789388489) (lf 972862740790706184) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 3457357) (lf 8781623070961850581072) (lf 10134659219)) (node (lf 516147) (lf 116559171977280) (lf 516147) (lf 516147)) (node (lf 9002984002601856041108) (lf 138552827412566) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735787) (lf 1130537657895387172) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12684861581) (lf 3219847) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 1144037463741677664) (lf 680003) (lf 680003)) (node (lf 1728715) (lf 954857684640317484) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 7674485120582419595272) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1409392645) (lf 17114833121) (lf 7674728318260832927758) (lf 1409392645)) (node (lf 1417261) (lf 1597518) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 131951865233436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 954873077803106376) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 3326245) (lf 7969930279830390702118) (lf 80999653353768227677749252)) (node (lf 93091568025198314593337364) (lf 783720904101576748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192781) (lf 123157516910646) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 1130533258238197772) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 3342681) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1400987) (lf 954875276826345539) (lf 1400987) (lf 1400987)) (node (lf 14430134423) (lf 8855220867485170778140) (lf 14430134423) (lf 14430134423)) (node (lf 1657386792662138960) (lf 1130533261190987832) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 15033680028) (lf 1335312) (lf 15033680028) (lf 15033680028)) (node (lf 125907571875973) (lf 13690830864) (lf 125907571875973) (lf 125907571875973)) (node (lf 8389369885) (lf 8264961095818015064110) (lf 8389369885) (lf 8389369885)) (node (lf 17114751159) (lf 7969876220142187741192) (lf 17114751159) (lf 17114751159)))) (node (node (node (lf 1006706695) (lf 3195139) (lf 8560036929110215540756) (lf 1006706695)) (node (lf 15906218149) (lf 16643981379) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947140) (lf 136350046027806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676901) (lf 9371954907919625748556) (lf 15906676901) (lf 15906676901))) (node (node (lf 43431850270731) (lf 3522863) (lf 8781587028970692018232) (lf 43431850270731)) (node (lf 9002857885867424645268) (lf 918829992434565166) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 13422411848) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873069) (lf 1130494775867523092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 47832447049751) (lf 3260771) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 116561319460942) (lf 12685058205) (lf 12685058205)) (node (lf 12691900407449987498056) (lf 9372080982320913285148) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16175145169) (lf 1130522267014070342) (lf 16175145169) (lf 16175145169))) (node (node (lf 10773348927599370608674) (lf 112161125400592) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 819741997224149008) (lf 127008023060679) (lf 127008023060679)) (node (lf 6376054863) (lf 8855446057362144362542) (lf 6376054863) (lf 6376054863)) (node (lf 66527500640313) (lf 8781623031379431981064) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 8707610882799672016918) (lf 13355835527)) (node (lf 11745452175) (lf 85767142006812) (lf 11745452175) (lf 11745452175)) (node (lf 130306960629957) (lf 139649520484396) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911047) (lf 9372026976508780085344) (lf 16040911047) (lf 16040911047))) (node (node (lf 95667109314694) (lf 3506497) (lf 8560262135479863541828) (lf 95667109314694)) (node (lf 1515577) (lf 1080962877555081268) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 14227767374) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298226494919463764140) (lf 1130522263792844822) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 3457393) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 1080980466318344259) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 8264925065921484406828) (lf 778333) (lf 778333)) (node (lf 68727329300533) (lf 1130533263338471512) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10847144912192639614982) (lf 138546787147792) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120453641) (lf 1116991671687872528) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457348688) (lf 8855401024664405458996) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712114361) (lf 8560262104693537964044) (lf 16712114361) (lf 16712114361))))) (node (node (node (node (lf 1597575) (lf 9335178535360133824700) (lf 7674593210272011567118) (lf 1597575)) (node (lf 3154485291) (lf 524323) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906183) (lf 1144052852273938448) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 123151745400896) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3473693) (lf 7674674287159932289060) (lf 11476787339)) (node (lf 16308936883) (lf 107212987547678) (lf 16308936883) (lf 16308936883)) (node (lf 1712209) (lf 117659824472116) (lf 1712209) (lf 1712209)) (node (lf 136905372803273) (lf 1130533257969762312) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161207443) (lf 3457359) (lf 9003056057440805912656) (lf 14161207443)) (node (lf 417835) (lf 131952334995520) (lf 417835) (lf 417835)) (node (lf 48934106488855) (lf 138553498501216) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144046262788374758) (lf 936839992360697894) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10551816850382935736334) (lf 3441021) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1728707) (lf 1135039060579942512) (lf 1728707) (lf 1728707)) (node (lf 1663131) (lf 1135001672419491884) (lf 1663131) (lf 1663131)) (node (lf 9298262528114529304756) (lf 6124994647185017716744) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630683653) (lf 16980582641) (lf 8707754993589701623822) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 14362001443) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 94568603549726) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 1135017065582280776) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835723) (lf 3260711) (lf 7674728341350577111096) (lf 112711552835723)) (node (lf 134702591025331) (lf 918828892922937388) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750363153) (lf 139650191573046) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792478765) (lf 1130485979371716622) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626117) (lf 3490139) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 1008918473160097859) (lf 1548349) (lf 1548349)) (node (lf 14430036119) (lf 7527172387765978988572) (lf 14430036119) (lf 14430036119)) (node (lf 16175194349) (lf 891820488761327684) (lf 16175194349) (lf 16175194349))) (node (node (lf 1335331) (lf 85766403489808) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 15033171984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304989) (lf 1008901980485582894) (lf 15101304989) (lf 15101304989)) (node (lf 17114521783) (lf 7674737322161552801800) (lf 17114521783) (lf 17114521783)))) (node (node (node (lf 1543626759) (lf 3293443) (lf 8560226080294565445652) (lf 1543626759)) (node (lf 130303739076749) (lf 16913031292) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 98967589650476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9003074085041038983332) (lf 1080987063388209230) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 3424567) (lf 8707908139066776682552) (lf 25840603766799)) (node (lf 30239992635415) (lf 1008901984982138926) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 131954818023496) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823949) (lf 1130522263658627092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10256777044239291965446) (lf 3211625) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091037) (lf 131952334995534) (lf 16980091037) (lf 16980091037)) (node (lf 136903762043093) (lf 7895990176750040891422) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007283) (lf 1130534361642156102) (lf 2007283) (lf 2007283))) (node (node (lf 12148121765) (lf 13086867472) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575462789314) (lf 1134993975837704208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6375989279) (lf 900818886352961588) (lf 6375989279) (lf 6375989279)) (node (lf 2040053) (lf 8781713103371979554824) (lf 2040053) (lf 2040053)))) (node (node (node (lf 7305658333200028598407) (lf 3244301) (lf 7674674279463350894614) (lf 7305658333200028598407)) (node (lf 16040452263) (lf 1080949679992627228) (lf 16040452263) (lf 16040452263)) (node (lf 8117504253868195217548) (lf 109962840309806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15503777959) (lf 1130481580922486792) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3195205) (lf 7969930297422576746566) (lf 9346855575561)) (node (lf 66524816023605) (lf 100066497396790) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311307530437) (lf 16643981390) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856929839) (lf 1130537656955863062) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1286299) (lf 3359091) (lf 1286299) (lf 1286299)) (node (lf 12819226783) (lf 1135023667417153620) (lf 12819226783) (lf 12819226783)) (node (lf 761883) (lf 8264961094718503436332) (lf 761883) (lf 761883)) (node (lf 139104664576213) (lf 1130533264412213352) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100617059360903) (lf 10940022812) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 109955995140112) (lf 48933703852101) (lf 48933703852101)) (node (lf 1843423) (lf 1144014369366474806) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 6051207674188580175886) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p36476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11540ec91b3075146b602c805b00ae400402a810520e203dc0508021002203e40d7921320ea3bb4775839b01061f5c9029051112641e433b874907ce1c8c28e86a920ee11548d684ed0a6605240ca85a0a40b016c02c8055020a41c490990750fae0e6c04184f3240a481c28e90790cee0f9a09ac27b05b2016c02e805700aa24cc09a921d203904d602a82d904f624cc082805b00ae473409a901e9267069c0b6802101e504d602a82d904f60e6c90d805522b2015c02d91cd1266408410a81349267015490b8932a43f41bc90ec1cb23d148162798007000248127fcc997116124ce02a91cd0736020c02d805700aa002c0009213240640847fc9019204613cc31d87d7240e0eac81388ff0cee21641f38933243314742aa5203834e03e2805c75f0f9109ee16c81050106016402d805d00ae015413d91f92406484c481921920024034805827f201e080c1028fff243a400a90cc05900b60a0c13e907920ea217483949038c0e106c8fa485d8106016402d885d20a2224c8358903238f22dc106906492071f3c3e8830b059241ea449c08300b2016c3eb9207238e22dc278845520ca41ec83b81c9009e195c12b82cb03dd2176331863b0106016402d800b000e00042799207075641ac47f890310b221744af88930d1a04dc3e7852f854e0c2a13dc2d90742041402d805d00ae020402a915904f640e480f839b0cfe47dc1f382090a5e10f213dc05505b2456402d805d00ae486480e827f2082487c13d8ffb022e4856298817284f70b6402a91592432015c02e805b203a09ec8f9c205205509ee02e805700aa0b648ac921900b6407413f9041243e181c0dd81bd04ea09ec7668ecb0a6205cc08e833d06b6016c02e8057203a020c1458203242a47cc80a521f80b6017402b901d010640ec1048203040a40f480a902b243b1f5c45b521980aa0e6c90c921b8a5e106c1f0521980aa484c16c915900b6015c8eb9021026b408c09a8ff9242f045c29f8172a42b113405880b3099e06cc6105213883a484633991f6826b13cc041800b000e000431d83ab120621744498135030e182c0de51d7873601548eb520f82320cf2906c04f059605328acc1a722b140463e987d72022402c3af852d0f9122de331863b001200048e3868d016625940ec886590ca22da905c1850149482613d82750679481e00580010c76198c3eb868d23520eaa902c555235a24cc4cb80b1112204d2901d00704fa41ba900c96f126947fe05080f4a3fb1684194819aa3f70e6c1f051f9a01209f483851f787360f8a8f3c39b23cd47d614584d0a3e70aac8da51df804205da452d1df114947c624b91ef90d222aa8f6c6570de520464008810a2b303d4010816c923f456448f51eb8d521c7a802c27d200947a633e8200a3cf19fc1f151d78cfe475a8f2c11702d9478e62381b3185147860c381bc923b24748efc9a9128947760a0813b0055476e3158798a3b3170428951d78a7e0f9a8eac67b23a70e6c1f351d1a37217da8e7c39b0cfe0f9a8e6c1cb0cfe08028e5c5bb098a11fa6b5c1b31ad521fe4c4887ea3930a3442851c78cc646aa8e2c9a9123924064b788928d9b002c0008641075224043664969931225a28e1c75f0f2d47062dd847ea37f265c47f490192d2262448051bd928a24a64d48928a37722744a3486990d2247a464c99d119146e64cd8946a36f24a44d48998925f253c497492d90ce24b28dac00b0012000432483a903b646ce4828943116946c62e38484a35f1a8c21e51ad801600041d3855511fe265c49951ab8016000431d83a90d1a46a647f899712bd469e3b9834d102946964d3873491b7236c4c8899ea34719c435251a18c9a1e6431286a4a33f186430d871ea33b22844d1519b8cea1f128ccc737134f269c4d48972a32f05141dd851a92ef21a44bb5175869e45d28cac8030bba1c1c4115189869646228c9c331050946460e681cf067944f640187072279463e22385a0a31b201c1ae86ef103d458e4009162a31701cc07a5189900216dc3b98814a2cb0d948b2518790d22224084518591e222764ce889ca30745ac1c3488b91ee0424435c86b111523664ce88d8a3030e741cf85a0a2ff151c26b84fca2fb135c292517b818a07ac130514da29a1ce28bcc1250ed214528bbc6c7048945d62db86c7102d45ce14d91709a830d1c1a28d40a2e308a41aa833ca2df05e42db818aa2db200417f8773070e204c8b5c99b11e145a617f8c96a2cf0d540ef8260a2cb0a4c17151638b6e20528b0c6590785457e457915d932a22e2393d13907191c9639286230e4d456e070914281f303e400c80fa92a70e1c436c86d11f1235e43688d690ab21544a98616a2af455c414515992f226ba8abc9af11a725e446951558e16087c39a827112e623464d488d0a2a7137c28a515183ca086a8a7c735102e45364ba899b933a266a8a5c06b01e9450e4019142a29305ec1b4838b034a451e4779145935222928a1c5df02f61c1c1bb8829034a45064d888ad929e22b289fc9a9134d44f61b585dd105244ee1c59139934e26a4477513786ce44d61a28179071602bc47b818d114321ac450513382f202bc0c69131821244be44e899d110d44b6256838f8ba217da1c6c38f061a0e32895c1790b560d140c551298e161cda2fdc44508f917e62fd85770bf10cde35a83370b41) (ReplayFast.packedGroup 6 0x14dc2d0408380f6020a09ac5f71052029689f894481070e6c29f867b07cd002e32783bc801318f40ec4007814a0164003805d00b641bc02b900704fa00248468105035a4212004c0a500b2001c02e805b20de08248448105210a020c004820520fa1f5c00590870c0e224a005c7cf00b2017402d906f041242243eb87d3210e423c30384250eb22144840880f1032422c22a86a70e5a1b32004c0a500b2001c02e805b20de08248448663014a0164003805d00b641bc02b900704fa08248448105210a020c00480010406419c31e868d12be216445881d9046e08f414787512115001e05281050106016402d805d00ae01541cd800b20e247e433f91cd0412424c101820520d241fc00381351055001e31e839b00aa1f3c3eb87d321224264304852d07ca1054841800720a609d6284856e800f00240038001055646d40ed80b1116a04cc4308894826b424c331863d00120004346895f10b222c40ec8237047a42543a7828e8017029402c805b00ae04d4800800b20f20a0c0d6c82d0a15002e02d8135014a016402a80572002484c83a83e1050203ec07b81ad013e09d400582e720e6181c20d889285030f8402d8135014a016402a80572002484c83a828104ee09d400584cd05cf1f3c7768eeb0fa241ec173860b0eb2214440d833c8017002c0418cad00b2016c052813500aa484c83a841b082641cc42e906c91271d6426843e180b604d4052805900aa484c83a8275144e016402d8083238d09d602d805900aa484c83a839b20d619ec1f391f70a5a104c839906d112648148284135814a016402b80550cfe04d445b827507c2473245bc0550cfe015c02c80a5026a09d48e6839b020a0174415c3e70f661efc6468cff1a56200c2ee8375093a247c415450b8e921c9213ac27d04fe403a09ac67f00aa04d48e6827507c31f3c1cd83e70c161d643df884e84eb015409a867f07360f9c8e687b30f7e34ac646871119fd04d6052805900ae09f409a81f90f9e19fc1048205201a4044801413584fa07e4052808300b2015c09a82090406403445b8ffe814b041402d805d00ae0154052827520720f8485a45018a02142c2d04275814a09d402d805d00ae419480e4275814a017402b805503963c7c13a904104fe19e4179820084eb015413a901385e6487213ac1f92026029402e80571e3e002c041820904060814143903d202a40ac6558c610fae0bfc059903b236a09d481a5013814a017402b8f1f2026082481e866300ba015c104903d010600240008203202a18f4346895f10b222c40ec8237047a0a3c3a8903ea02707e4052805d00ae3c7c0058083197632b4351820305160a1c81e90151972318445b872d016640d481f846f195d3c7e02a83e1834e09f407d40a5820a016c02b805523ae029480f83e11d87069c0b7853b804203d21f0cf211e3e14d429d81a723fe16840dd85bf036902968eb805b00ae015483280a50f9e14fc90f902307c24084303841b0ae50f863e787d70fa24064814867b0ebe0bac3e440a5a3ae015c02d906500aa14fc90f90231d863b141cd808307c20f9c80d86190c46198433b91ab204e113422a88b7204a02948095065834e4192151c2a3067948862e08482a43f0e6c20e867307c947f60d391fd01e5486e028814ca42f0d1c1c55207855e42b28fec02102dd47d64ca895ca3e705fc8fe51ad822e05ca832c60b037540161a1913c91c725bc47140a58ea2095c379400b85b2041402c805b00ba015c02a800b014a4014803906f04fa4872802c2d900b2016c02b8055200a41c48fc91cca00b0b6402c805b00aa04d4513d06d0826240e33d91f6899b240c839413580b2015c02a867f239a04d480240a585b2041402d805d00ae015426680a5207242d413e8932814b13340528a269ff70e640e480530055289e02d805d00ae289c80e4ecb88de1d4426744d389be1682052c2d900aa072c8f484cd0016029c02e8057144e40d402b805d04fe410416c805504ea40ec0528173022e3fec10290652055029602b805d04ea0b6405291f284eb109430391f4814b015c02e827f208209d41cc8ecb0396015481d84d30b2e047c052802b00a241947fd44d380ba015c8d684d3041240f28d6c5fd19ab17ac0dd44d380ae017481d805519aa09fc8208ecd1d96020c2d084610516080c83284cf202a3fec26991e5022e014415381b3028d4196041805d00ae0824101903d202a0aac2694cd58c0211b414584ce944f0b6402a915889a7002400086630fae18f483244cd80160b64082805b00ae015426991cd099a480c80f44cd85b24734901901b1d8a3b0c1f0c413073647dc1f086190c4614ec29a84cd0b421184225801107811336300846d0999134e00582d9020a020c02d805700aa475c2699159203d134e053915920363b147618413144e0a2c14384d319be319405780b31856335423790250d8e08f4671901306be197402981ef03360b2c40f50778caa11dc1e2498790c2261a269c60108da134a832c68d03b609ee7fc895e826b104c8fb400b85b2016402d805d00aa09ec09a921f07420414053805900b6015c02a91cd20e2400407b80a1001641cc303841b09a213343a884850b9206f2005c05b00aa473402c810520e2484c83a863b0106002c0048001235a41ac42e90790cee1d24391828f0d52083411b907720ca)) (q (ReplayFast.packedGroup 6 0xc4044887910ee23b44a1896511821a3434587cf25054a06007801b00323c347858191019611a423c81bd036a05242f3921e8d770e94854805521461aec92887cf25020224332887911da2594345872b0e5a42ac304906ca503428c332839300aa4294044887910ee23b44a189111182414c1ea92810a3e41a2940c05500f201cc84d901703864a022b5c1910ad51aee85180810d02003c00d803124ae41540c8856b214a10ec35d81470612496467046bb8cca0e4c3408055213e1f5c916895d132a24241ea851f20d201e410d456b801e006c2838148874b42a41d290a11f4a102401a80550d7615ac03e928521354a1e304856ea50b199c3e7808910f221dc476894312ca230434592838e561cb493fd27f2155096612c824b0679489e304857291fb0a2c66f456ba14619941d290a90ad6427c8508fa5081200d402a82052136493c1d446bba1420e947d28409006a42a402a86bb00fa426c333924f24e91aee1d290a11f4a1aec851456ba1423e94204803500aa23f43e787d70fa6429485686090ebe15ac03e80770a5a19ec84d90170f86199c416924104d242aa2b5cfa52142102401a8681214610dc3328089072221c443c899711da23fc48883ab07aa13b428e856a91fb102402a86bb214601f403d909b20d2070c33382dd24ea40d40fb46bb881200d492843a5a1421aec01f803b20aa3fa4037909b038601c485183ef00d6405c847839100aa003c00d80190322032c0a4844d09da0e9448288fd128626544609226a503038c0fa46bba14201c4851806b202e01bc84d908f2152015435d522b9286230235dc1c307de48ac1d4c1c307de0e44346868b0f9e1cac39690ab24fe22ec461899711da255447f891107520f5435d851d0c2e19d4416875b0f8549fe0e181f703ea0b641318675105a41ec3158720a4fb096c066844d08f6428401a83a8a4f3003c00c863724f149de12d9276a4f749d43469279a15218ec12d90a124ef11ec06652758c6e1a32939c6750f9a18ac39452718d1a471e7ff895c8a0700c482a8117006a428492b802d1e1a3c2c0c881490a0614341d680cb013a168429e91c6a4df070c3338616a4db2064378862b0f2d49ae1c8864524d313c41d55267841210ea932c66900ba21e4476891120a6124c80b81a702e10f46157813681eb0e4c0ce890d10ea0f44044808b01c2495c07a9016a0330e6c20c9018a3cf01f48f352638ebe1964319526189e60eaa92fc6590a0a406a8b0c39922c1497602c815d0006022292dc3e9082a1a3431d90a0a4b31f5c3e8909f059242b292bc033005e3fa292ac39307aa056c919890ca4a7147c66d51c78356471a928d22d00ba493e4b1924d8112492e4a18876a49319ec03883e4a48f010c843524580be025c00648938382224a921c1c32479262645e88839312220a920c1c303ea48fe5fc8088a47b199c03281f6a4771d7c3f287c8a4730e6c1ef52378386044416e81f702ba48d645f923392de2262192c07707c50b5e0f2814505a70b5c19282d29afb14b41ef4427884e193c3524175868e0d041a18d7c82e305d400d81708f430da42ea88588f37045c0a346f98f4218743cd46f58df2186c37a5231898a16ec243522f900216cc05984cd0d9609144d088cb92f2232a467c8fb119d48b6332868ca45725744ca92299172489e48481f501c64192912c21f04e1488e32e81eea43f140c2d0521781320322909c75f0f3148163af86590f3147e60b0811d05aa0c2a8ebc3990cba07bc09c8143005602f41e251cd86f20bd28e3c11702dd455e2589156a36b195423d86f8a357434c86b872d21a9455e071870b2091391e25884c30976391a8a7d11722261cb488a509984e2200c8ab509591da2592847c6650cce42d20ecc1c1007208f40ec508d822e0532845c14305a1422604c80f2a10f026406650819012201c42547cb8ebe1e723e3c7c70c4a1f2a83ec9ad11bf264446f507b8cea20b43e250799012464283ac7c50f860bcc2a040f5813203d2839c2bd028d41c60e6822b005541b6416884ea0d7409c045502980ba40a2833c01d0c654196336905387260f4a828c39300d20f524c2c96f1309410602881489833072c33c863297f345744374bf398322fe43b88bf298331dcc3ba8c189163021c458903f932e21c281ad15d12b940a61c983d3010e409e4849025932a21ba29dc01b0a75408e20783f51d2138f62578e3c9dcf3cec1558ee6a04313e480fc99f124b2644492501d9002453a80dc399085a406602383c2a02b18cc40587630b4140460e080390c7a0772807c42b0d49403602883c2a00f0d9c1c3498f933e1f6c433c867131d400e1a38812a0030e441d44fe5807201047f24fff932a242278fc1c103b1204e40088129dd701b40494a27977a2ec40ab8ba891c320041a688128ec3202c3b048b7872218ec20083a8912b21fc459424d849a0cf23b0c7610b41224e155863d007a076a430c63b080a1a3242ec3011172265447040d1822e0522067c0cf0022034242cc41b0be920ae2e083ad08fd206e0bd837301d206923bfc367242d1b363c7877f0c6513361a886cb102d117e1a385a90b9e116e2fb841b8716104e4a6894f11ed0f9e22d857b08bd0f8640385c30f0a207a0a5c14b0026053a173c051077d0a0e438800d10b2215a140c6af089506b6010809d02e6) (q (ReplayFast.packedGroup 6 0x21dc4cb894311fe23040fb82d9042a4aac84f853f251a41a2215c2ed05e20cf2072c671214610ac31a80e50ae2039484745718102499a072c05d085618d4307860d252e40a4043887110f221dc437899711da250c4ca88571222230444b83d50a3a039484d928f0ebe15c2072d2970c6a03942b8d0ad0c8a42843a5900e81cb18d4308860f0ebe1f2416c81f905e641a4072811120aa142494c442ba15219048508399085619cc953442ba14619c402e90a90c82428431f90ad0c1e183421590a5011a1d7c307860d10f221dc4768943122223041ea928f0a3a147c93f909a8857017494b842b0a0a021c43c88ed12220f5428e85708ff7265c4aa86168fdf261c482473b8a1e0b243ce44f1813203da125c0490322026c12580c88417429c3fd87ef04161f3c20f90a50c9602344388879132e23b447f893709e21f8485644f18ce613c420b90a1072200d493444f187360f9490c84ed09e1023604580010119082e20f90a50ce60e6c105909b00b6022c4388877132e250c47f88c111ca1cec84f92a125511cee95a926500b6070c339864b060207dc15386150cd61f2c85590a10e764a4620b86a48417082c20f90a52522000402c808d20d221c429f82f3132e23fc9555291883e4294339864b011621c443c899711da23fc49b926525224aac28e85550e9613b43528417214200d4935929921594a46852808b10ee250c4728871132e23fc16c8301054e4a7a932c6730c961f54856874b25321a942768417214240361c8803507551fbe3fd90a721460e4c02e92b92136070c336900d0ce21fbc84f928d20d2022c43c887711da250c48888c107aa4a740fa851d05b21d34131928b24ca42aa945c6a90e4541ae460929ca01b428c336929100ba0e4c32592bf213e4a2c01680350062495c94b90a120aa42941cc847b078a13b4806906b0a3a147c8d69068a01b017416c82eb253a41a4461851f11da4032960c73b0cde1c8a959c66d038607d4131839325654afe851866d00ba0e4c9469069251600c482a8117011621e443b88ed1286244446083d5253a4af628e92bb85b205ca945c66d038601741c98087205221c443c8877132e23b44a18955122223049455267a4ce1d2c35252b98412429a94ac39925294a468519291042a427a959c671251e18ac3ad86170e1a42ac39d8722a5231f3c02e83932522429494b808710e221e443b899711da250c4aa89111182082484d81c30cda4194945d29d03ea0b64338928f0eb6185c38690ab0e764a2a94cc75f10321e5a93fc7c905e641a23fdd0a724fe107c85282092136016c94c909f01161fec952c871132e23fc908841721424a861c88035075649ac27987cb215a0b2482a52998fce4a6420f90a500b6022c438899711fe4acc20f90a500b6022c438899711fe21dc4a188c1256e239416e8301054e4a8294cc41f214a016c0458871132e23fc43b894311824adc47281c305b207dc1808615054e4a9467087cb25314ade02d87cf255e4ad616c82dd25674aac958c53f20d14abe0e181f703e619ac13190ab0e8220b4392420b8416427a806c9370aa913c627884f52142403482a52ad84620cf2955c67307360f943e484170ebe428495190aca5534284953c41707c540fe81f88fea54b19cc1cd87b30fc20f94856841721424a8e01a926aa543429494fd29f21420e443e5529f882e33823e5c035075649ac27690ad0c9a1f2a94cc4172141107e339839b083e0f8a93fd0a9214e428c94c927ea52b014494a529d838619b40fb5299a5324a6e104909a81fb26744a385f281cb0564006819d012a039407e9016a52f00b401a8031252d4a6633681c300ba1fb404588772452250c16c88c103ed4a5e82a90a10a0e0e64327929588560f0a946c1c305ba4a32949c1a7202d4a360fb928d117148a6338866d03860e4c438887910ee48a44cb88ed12861d0c4aa8911118242ac94786a70eb6185a948c7cf00ba0e4c3ea808b215a21e443b86710ebe23b44a1891111824a3c84d929105e641a428f83d50cd242ac3a0882d03f21c92948c3930f9241ec28e90ab0cd20f52947c393038619b40fb83d505b214743e4506ba0d60f52914c66d03860e4c438887910ee265c476894312aa244446083d503ea147413192290f914a364ca886f01154a2e416866d03860e4c83d87c70c56147439083d504c64a06487922b03e949fe8518209211d48a6315875b0e46185c35390aaa11f426c852805d072619b4045887911da24441ea851f20d2070c43b8943118207d40fb82d90a3a41941319203202e124c855882d24e51aee0c8804901a115ae1538300874b0e9485480550ad63e94038806d00de01ac85190692136423c80b86bb07f2429492f90ad2452084c836d08f213641a484f82dd2486230c47689650d121cac39690ab0c121fa483646bb8d76429492f90ad11f226544ae868d24531f4c913c213213d23e60e192288d77070c1c9851f07aa243c4a188c112c607d4346868b04d21f3c395927e8ad70e9435d83e907fa104485190a500fa01ec03b909b20d2405c07f8fe9250242b42b59055251223e43e7852d244d23e684f90a50ffa4294667838d0c1223e468e88fb12a217e2944c2dd0fa60abc941c85d24854a06007801f0cb214141e146bb874a42a402a86bb00fa01dc84d90170cce03fc7f4928120aa) (ReplayFast.packedGroup 6 0x1e5c472c835051d15ae84f80850d02086c43c887711da250c4b288e50cfa4a5c91686350c7218ec85690a10fc61d7c28287c90f3a0b642b55297810a1a0410d8fa500ba21e4476867d12ca427c33287cf0fa642b43af87c30f9220b416c81f921564a5c1ef86110e5a42a494dc65325314a5e7d2805d10f223b448892b3202e21bc4ca889720d24154088929b02b10f4602c927f07a248a294ac191028d4a1e31c87d1245949fe0188088a433147c1ea52078fbe42b28e7c4152141429e04e85a0a12b01dc8e940fd81fa248a4c3c3df0d751cee3af86590e7525c682a8507250d259e354882d0e3d1846042868f0d161f4c31a86370c2242b23f6c3ad0add1d0e03e91ce8e2721e484a868a87c7425443c43df810a0ff41c984ed0a0e261c8508035211e0eaa1e1c5392431021685382150109057e1cd807b0a7e0f92065c065246d022e2e08514810b032c853867301160fa41cd808500e20f8a0aec50f078502164b3801d001e02147d290a7019619cc1cd808b07d23c3478587ed214a101c850864f07860f042e0815d0a6614e43d285a1088a18ca0aec0cb0736429c04583e9258902167d280850116429c32790a1080e4294065867307360fa46be4085a13e3e94065896700f641a495c909b05ba01dc80b805b0386429c339839b01160fa4352872b0e861d3485590a90cd609a435381f7118622e445f88ed132a25bc4b8886f11321c4c1ef851d02be057407080030109259e065808b07d2484485341358ba604d2099c99712cd032e851808b214e04cc06587f9214d480e32284f70ef5032e90180ca910326544405203842a429a065d0a30116429c0658133a14a0fec93f40cba14e49fc85192b92136022c1f490a707e2428432780cb202e468c336806903861cac3a1874d215642a413484930d4e07d438988c311da25c2065d0a70ce2428c95c909b019641a4853808b07e2428432783e90d4a0a2c90140cba14e022c1f890a10c9e0e6484f92970cda01a40e1839307d24a8445d88b9132e265442b889110de032c04283c3252a013482a8fe9246e044428e800d015219c4954920702654abe0d3816e8f9701a43e548e78c1215d243ac9a911ce0c821e8c89912de21d2065c4ed0a0e141482a90ad02220f42045d0a70116032c10a807d00ee405c0388fa500f6015400780190fce4aba962c67307bd4abe84d909f20d20b74962866b21561d0c93290a1006a022443b894311824aba932c67324c94b1616e81c30ce64a340fb80ff11723fa44ca886f011200d401890a120aa193c20b81910d4a0a3406452c3930e406c85052bf89ea1552065d0a70196022a95bc35505a94ad606381488197085406552a78ebe1f0a94dc19d01f1032e10b90a304121f9c02a909f1f4a4a6c852909b254a41a40399017001e006495380350062495c85090550d76064428780cb215a0eb43ea8ce0a54b147c952529b80aa4a6c03c80732136405c3f69297254f19b41c992410112098c134887910ee42ac47689430e8619bc48888c107aa4a7428e82d90e4618ac3e4529ba52e427c02a9069254e4a6a959c6690926414a955c62b0e454a961c992a4a55319343af879d0f2e1f2414d835905994a9e0448bf925414a9633691df25430b7494e451b808a024a28bc5170b16146a94fd055213e42b416982af175d4a4682a909f215a0b4c1578c968117429c045927f842e3e9290ac3990785477e20f83d48f974a7416c92148c234a648544503a112405a07ac0430125022e853808b042a03d207dd1df01e503d684f850301f61f2c339839b01ea184430682092136016c0448877128623040fb927f0fc20f9485684170c8a4282281c0f501f64a4483487cb0ce60e6c308860d0a7e0f9420b90a10c8a42b43af87c905b20bcc84d805b0a054a4607a80fb0f96016404488771286230494d86110c1a4a3e16e81f681f71f9c07d526988f60f12807c399009a403a4c3c5070a12261c850506b8a620bac0b840fba14603d4308860d0412085484d909f01f6000c94b906b214903ee02e8089248221dc43782631286265446088f903ee405c16e926901f549fe16e92b081eb1f9c07a5269834e41a291fc6a70da148ae28e87c6a45304440ae4615832206d2281d23f03ed107e915890e81eb082484d8215213e03d485187cb0c2903d6338841f0c961d3410a909f0412426c02d86a52452499c00192970a0603d4852526780b60222914c87110f221dc4cb88ed1286255448888c125664192847c8ff132e21c4044500f88f60f0220fc2092136403c851841f0f970e6c338922888f311e423485a0883f107c852805b0c2a423c84f4615883e429402d808910e221dc4cb894311fe230447292b7256a016c0e1867103ee0c0430a866b054e42ac3e58743214249963279290a45300d495452198a661682847d2a5011103d607a9068a04b069c844500f8412426c02d90a9042a427c8079025214a0224001906b81ea41ac83440f58cda016c16e851f02ba495444c896f01e941ae018905524ae064401a90a1005a140c0688ce10a1e1f548565025a152082484d805b201e4a5c044500f90ee48a44a182d920d525b613180f6841740944b6408ba14e022c10549878c8a42b2482c4670b41022e3f3808a8ae31e8c31940e590322122045c60d01ca107c85286110412426c02d808b10e2)))) (q (q (ReplayFast.packedGroup 6 0x21434081b900fa086a0dcc14f010a0564852909f0fae0ba47d287430cf614cc29c83e307363c3478581b9074a183433186670d2242ac84d872b04fe08043d987bf0e421ac4357842b0b42207442443a5810a24341d290a0837302147d28159214a41a43eb814f0a3a25744b08963132a25bc4a18897126a21dc2ab80890bde000c92b815b032206740dc4743810a1a04281c1cb04350f8e84f82e9029e14fc0a7851d02b242947d2909f010a1f5c82a927f10f223b449b85570bde21bc4ca889720d204440ad82ed833a06ea174c159214a3e9404287d7029e147434090a308760e4c332805d07aa243448789092142250c4ca896310de1a3493a80890c6a42a48079256858f20643a1414f829e371c1768fa51e1a3c2c17582c720aa045c8d681710032003c02a807b00f201cc0d490a32136405c2819013032241cc12c80c8858f0bb40a782eb1b8e3e9404282c7214619ec91d8205215a426c31c866700b61a341f1927e858f00c4042805d24a249fc31c8503215a0ba484d414f810a41a4812867b05da38e484d8dc70cce3e940ac90a500b22434850898724fe4154044802d24ae41ac4ae89951172490c16c896112de24d47868f0b029d092e8c28384829f064412581b5037a17bc2ac84ed0292053c08c8309058e1f1c1c1833ca0d70e64042927b00460e92812c159214a021434090a30876494a4c3c0850cce21e447689650d1a18e44c390ac9c7308141764dc785da05648528fa5010a1a043e787d1215a1d7c174909b0386199c02d8dc720d20bac91d907b0cf642ac851843b12e20e4c80b8073235a415493f887910ee23b44a1891112ca23041e981f50e161a2c31b90a90e9e337a6e3c0850fa242b4174909b00b61f3c4c3927f0112415401a873b2141261e04282e92136199c43c887711da250c48888c124860b6491d867b214625561c9921885d319f4174923a921b00d492788608ec31d842d0811f09d51d0e12d91b485db0214340821b0e860bb244cc11b0b411436286921e874b0144042868d24ea18d431c90a9215a1d7c2879263078a1b643ef879685db427c042868105da41a41d2821a8a07070c0428665072621e443b88ed128624444b288c107a649d434781f521521cac1318898874b428c04281590d0210ec1ef91e904fa42ac80b849319ad0bb67d290a300ba0564042868108764294952851f2136140c6e3827d04fe405c85584931c710566176852d02b10bb67d282ed074a016c4c347f1838609a40fa43a5921a05641d2906900f60bb47d280850cf60bac91d8205235a42b484d90550c72199c018868d23521fc2486c7cf02b20e94834807b05da19ec83582eb247646b40b9830b23f218241ab81bc8fe301ec8d69055010a19ec0af923b082a42b4850863909ee18461c883aa874b18440ac867b07491846176815907360214438887910ee265c476894312aa2594460890d2136070c33381f524860b643f8867b24761f1c3e490ad0eb618e4345882d215609a437f901724de01dc1c891cf07c90bb684f82ed0c223e9402d909b00b241a402a8057202e09f40468007204a3fa2308c085213e056434086110cfe086a308c2ed074b05641cd8fa5010a023404480350062495c8509055082a141c17383e508f649e41d242ed9f4a0bb402d805900ae426c834901704fa0f7a176c15910f221dc476894312ca230493680850cf6057c176925b0cc6199c85591e921350bb604282ed0c220b6417990ab2136198c93ec1c303ed49b643b8943118202148349255121a426a92ac1c30cce4a3a486c74302b3243429890691f4a428c02e8159010a19941c9890d0a3a0f5448789431182081484d81c303ea140e13180850cca0e4c7d2805d07aa24244ca886f1216265c47f808d011200b4001925724aa0bc6178819d01be140a934c3590679261e102909a921b428c0ac87f1121a0bac3e3882d130d47a613f83de930f05648358fa500ba021433290ab040a426c949897183864acc1349280921b428c0ac8205213641a448681590fe23e9402e8089006a00c44b890a0921b070c0ac87f11f4a01740428665072621e443b88ed128624444b288c107a6490c0fa82d90f8e20b40ac87f1010a1994855870b0d1618d431c86370c7642b485490a10a0a4a6244cc70b215619d49454611810a1f3c3e990ad0ebe15ae41687c282b3427c7d2805d010a19941c986810436056428e83d512122654437856b130e41a22b5c0850cca0e4c7d2805d07aa24344b7889912122654437890f1286258c485899711fe072c046808924ba00b401a803124ae0b64850905505e2141c8f4926905160a1c13f87cf0fa642ac30890ad0e5a196493690a882b30214340821b1f4a01740ac856b11da21e44c350139fd2495c07f8086930f0174044803124ae261c82a456b922249f41efc0792025056604286810436427c7d2805d20d215ac0468089005a000c01a803124ae428482a83df1f4a072c02e83930cfa0564176926912be25744cb899511fe2424178820124fb09f413f9017256642aa178cfa5010a006493c927d07490bb604287cf0fa61f243af90ac82b319f4042866507263c3478582d903f20bc41768259252e49a44ae8995112e24240ac83d3033a038407c9016a4d30e640428665245a49d431a926921514a5e04287cf0fa642b43af86590f86) (ReplayFast.packedGroup 6 0x185e4ad861691d3256430b48e792ae185a2c3c9410b0d231649e8586918724e42c348b9927e161a447c93b0b0d0c86475832090b723a41904227918a089a08ac88f0229003642d800c90a7214c006485f90be0032431c8630019225e31586f0912319b4034848b20a521de03192b290af01a494e432587360c9240fc1c92445076632181d8903701a4832403d807a3f92140c39d05011ad62ef881a85cf0e64173400b8732002a091c183024508d60e6823488970e74225419b82fe066a0f7c1c903dd0efe1cc83be878b0e641e24687901a1ad21f2c39b07c90a960e782a489d70e7c27541b1830206c21e0c807103d0ef61a9916287570e641e041b987320ef20afc67b02bd039e2e3918c810b11c41e040038372428c07380692136018c80b8003010a01b41d5915902d607e407c43ab800606e485180e700c60eac80b43cf8cca0e4c93883ce821f101408743d1909e1e1442641f78cce070c1e881f687570eac04241b981060216001820703720212210c72d0d0d0ea603281c3245248d491e4085800641a484d8065010a0ea41f48421214a101485080472136000c03280e70aab01c40494421a0d2426c032842087531084852906901ce0e6c0018085213e1f5c1d4909b0386199c16e923d118623b449b896510c21a3485086350832406427685550a3a492240ec07123ed1f960c88743828e0084064473b8cee47da210c00301ce10841cd852d24911abe332873b23ea48b229ec655201d10b61bc917287c70a9c0a640e7810a10b407390a50fae14f2073c42d0f9e039c851808507c60fa41f790a10a0e239a1f1c0e7000610b485183a921360f8c913455791da230a1f1c3e30f9e021433283930fa642b4284875f253642a42ab906924aa230c476891112ca0f54345851d0e5a0e94855455787c6000c042866500da045c298873b074a2654855895d0aad10b604290a3085a42941fc80e70d021abc3a18ce1086606e404283f919c2070c3328003213e023c5e187e512ba265445c88f924aa07dc80b906905b245623f2c08507f21994916928724ea18d485690a90a1e4a623a1c00304261d0a3e5c37f03751d0e3578085214610b485283f90cca0e4c84f874320d2147c8ef92548e87428c21690a5010a0fe4357800301ce199403681170e7626544ae9287240d1cee0e18393117224240fb92bd07a91abe1d4909a885b06e400180e7214610b41f4808507de4284283901b0caa0ea430790a907c641b2307c0451dd515ae2238482885b0ea484d842d0a7b06e484f442d87c6000c04286650d1a25744ca88b924aa41a403681170f950f8e00180850c6a18ec96143d3802203da1d2c6750ad50bc604f80f6840340d434540e781ce06e6109800281cf428c07390a5213e415404286650752426c0dc90690a3e48da0dcd0a500060214332905507f2427c3eb83a92136043c850804707323c3478581b9132a24c44ae868d250e1a3c93a8635215a1cac85482f10a3a14f429b855509da0802178c75f07320214332800305e20eac80b8971215619d435492630e3e1eb452a42f1800601b4042866502e205cc0d38027202e25c485586750d5218ca0dcc00300da02140e18665072622e448481f507aa098c28e91fd202e23e494f87df1785043e01f886123520e92073c0e720aa427c001808521460fbc850925f215a011c1f483a921364a24775906881cf415404290a3037241a417890a10c7600fc1d4909b010a1994073922d0d161f3c39586090376213c0d3882d202e25c485540e7810a070c001806d0cca0e4c4af895d132e265442b88b9121207dc0fa87cb07a60b64131810f12660034073901687a340d434643ab80da3b0a1d4c20700050bc6001925f085a4a420dcd055213e428c00181b9040e426a163d1c70d1506e604286650726000c92a92891176230c856899711da497c3f188ff12ca428431d803f07520eac85484ed253505763f1900a800702147d28003082242941fe90a3081242841f4839902b719ec6be415989f2053e4a38005933a248a001cfa507c6426c02d815d029e4ac416390551f4a0564852814f037205741f1909b07a20214333890d2142000c3468639215a1f9439d4003858e41540428fa502b242940a781b902ba0f8c84d83d10cce24348508051038614744af895d12c6265c4ca894311fe225c45c887703ea02240468263000a000c92b82f102b50b1e0a7815d25623e940ac90a5029e06e40ae83e321360f440428667121a428493f887911da2594346868f0e56147449b92bf215a49d485482c71fd2070c43b8943118207d4131860f10de265444b8871132e215c0188111001a056c9228095033a405c03b80f287a3147404287cf0fa242b429f875f20d20f4482a92590e76428431d8035250a42a432988190f310f8e10281b887a31d7c042803124fe0f44088887110f20b644cb88ed20f623fc44889652156198c1d290a107c642a431b85578e5a1a2a1f1c659253220642769205054e04da1d2c3910c7649820aec1b9029e14740ac90a51f4a021434090a308760e4c332805d07aa243c4848943132a258c437928724fe42b482a83a5245a218431a90a1073201440ae43a5a4fe41543e7873b21420ba601a80888373053c7d2909f05d206e402c92b08373427c174814f0a7e06e2100c3c520ee24120dcd09f05d2)) (q (ReplayFast.packedGroup 6 0x1744979c5ab25c646ec2fb52f181c212bc0d288a50bf14bbe2fc92ed82124bae4468950a5d3066c4c48480a5cf1a4c1eb8432a5cb19644c49215048f030c0cd4243848e0c4412152e3869e02bc0c652e18706213a96fc4d109010a0614085a0a5bb0d0c95052db8cb607ba96cc6e308f94b5e26b88c2a5ab1c4413852d3870e4b4689c8826a59f081414252cd8e224262965c1d1047d4b262d488faa58f087c49a52c589ce048a961c709257f0ddc2f0882891af09c446b849aa4ab049492a52bd8b66205a95dc76309d504663b28118a57309c445688d4a5670c7c15a52b191a209c2957c5a50a9e17c2955c65b0cae0f02954c5d3104d4a962a784fca543087c12244cd8b66133294fc44108b94a760a8929b89ae151c292529986d61c1c2ee91a483ff07fc8e646d78dc21b5c319529786d64a4e2ec8826a5231da41de528f86d6209a92fc5dd24bd4a2e1a6877910294a260ef82cca50f1c24414528585360b42940c925087e13e41d0847ea4f7195490a48b99172268a93cd183102949c60fe82f4a4df45ac40b526d8a2a49ae2cb848288af41bc22b507da0fa209a934c44108ad498e32c83aaa4c3128c89449279146249a4c9c86d1325497e3838828a4b7077c167525992ee1cda92bc4df0a8149563b482d0a4a7110424d5251824a0b4a924c709234949163b887731bc9490e4d1890d0be146968d28828a483152c2fc523d86ee209c91dd141034948de33d9238a46b247c24a522f8e2220a246dc8db056d48a6414891f0935063e053818ea44f16bc3b88814a447160422e521f8ee20ef290cc92509f1481e1b88826a3fb47f422c48d791ae24828fec905113d24be49789b0a3f319ec40e506f91da268a7d4c44b0b413e8603d91fa9f3f22244554067a0de3e8403480671f3d3e868378fa900ca3e82837c05900b60174837502780b60fec3368089204e0f528facbb9175a03a45d451b38082191c8d9926aa3d319b40fa51df8f3a1e5c14d9268a3af098c16c851d01f5046608c82a481f7069c03980faa39f01cc95751b5916a492c046c08d011105de0d38176935313dc4d451a98cba109404251a78cce1f5c43051978c4a4aaa279c031080e13ca297c52f03b51c4e32e871287c719241f1518d99fa128468d51778c721f4c018893c85030274140517591e20e228b9c03301114596315861b0f390236003808c8e27014c90a452b805e198c08287310e26021a293c52b0a4e1682432c4610b411e6e131828e8d7701240c886bb0f3613b415388650c21458e134906aa2b324ec06442c78cc61cc424482c6931301444c44085809a0212851c64f2145191e15686468fe719343f986a4a26701ec90850a58c924002814c6732149191e32381da88a3192422846698cd200bc0828489205142b62228686886310c426850ab80e613c2854c66b00b6040c134808717f207d2852c41d0649428e20b83aaa1430f4c04942c7858e414a84fc03f0556076a84dc06505ba49f213dc04107de076c13d922ca0f718648fb4865920e21940ed44f389e6184283bc95d1ffe41a428e83d4a0eb12845dc507380d603d23a0c66f0e8141b6035809287c7010430881db09da0f8a835c66703e9121e02d927e890312042c68486a0d345744b6885700424aea1d3c03f074d25b6336806922ba25b40fa495580ce25520aec67d05e60572832c5f5111e251a82ac29b059940d61188632a04b143c1e246b18d62406e04d8234a02f2eec2a38bc2a027348c2a58d12916f113c45b43a789e60e9a807c37d0679402e1d681489fd3019492a4fe59186226a7d2c5b90a253c362a58bbc9e171d7c3ef83a49e0f1d7c3ef87c89d8713b435d4e398b7611f26e3c63b0fae07da6bec13d0245336e31c87d30d1926a63228610933b193c1d54555808e15524acc2dd12b1265e14e81228e831d0435247e18ce21f8495349958542048a4c8c5c10d23144c2cb847e8d1f0eac1df86590a291836348860d0d1d26262879160930f01c48fd498393b6129c4f449818bda06c24bfc447241525e67838f090b411146228900092e3152c66d496fa28a068a4b2c66520a5256e31d868a92b3206c4abc41f10ad1fe630487f90ae5253e076898903e924064228ce0801b2404006494d8cfe0f924a1c11723f106b600c81ac8ec346043b049418cfa41d249fc05b248124f61fe9250927707248eb4939869e44ca3f2c0490fc924de3348970926b0d44917493380e6456219bc80d066d24c61a89176810b0e64042492387f24a1a48cc39924c5245e03492a08013070400444cd9002133248ac5c1232d062e0bc818a833f05ec0cf41a582f606920ebc1c103ad07760e081dc83b707040ed418d82f206320c7c179031d06260bc8188874f0e441d3491185f245920d1c17b034506860bd81a083e7070c0f943d587260f520fac1c303e920964018824904f200c41348239006208a487c80122e923ee40091a6902b200440a48179002205a414c8031051045647d8114914723ec451488d91f6223245cc94f117124364a7894c91db253c48c486391da218a43cc8ed10f1217e4a1885e9213250c487490592f2245a444c979111123ae4c888ea911f2674447485b933a216a47fc99d122923e64d488f8918726a446148dd9352237243ec99710f9214e4ca88528ebb260c3ae48f992fe1d72475c9810eb9) (q (ReplayFast.packedGroup 6 0x22744cd8d2f098e0aec2cf83ad0902029c9518c34857734bc263830504260c2435086b12656172498083570b2220248c881bb0bda1c5c15d833d0e32120c19b80bd04691c66222844704690aee19890ad05751c5e33d87bb086e1fb421d43378c4618ac19b87c90a5214cc21d46b19a5e131c2e4930106ae164435088090e2e1c643588d4526570e0c0dd4d45a3220aec19e4d2f868e0bdc18293cb070a23c444e830927a64cac6978d4526e64f52995c20d04260c243508305101205fc1ab81430b8a06ec0cd85ed07061d646d3804d087a4f246a54da7819a421c0d681b09a974c0c21b867b0f91167e6d393731a9516462c8859f2656120a9ecc38110121ef43db90349aa3013421e4d4b9aa24d146a55035a32240d419e46b18d6208d49ebc0a309050aee15f82bb053e4dc43194db79c12038c6db53cb86ce4f2a9eac3471afe36541b28d2f22e94f4e6d38935071a395472688f113364d126d3c3471b4e35fc6d0836523064d129e8d373279f46141c64d2f9336227426689811a5d4f3649a8ceca7970d946db53c9853e1d7c3da82d5028615ba9e3c29f06794f161cc839b08654f0e06f81a487670ecc3ca865ea783187430c87c8a77f4dac16a53bd92d222ca9ddc33d232208b431953b9809a0f129dbc02102e5457e8af81daa76b1d8c31953b388ea133a9d8c06b12994ebe21e843300e2474a6a7ce531a9e4dd473753ad878e10ca9d5c15105c54ea61848850a74f0eb423e53a581c2177c0d253798b824de29d1c55d24ad4e862d786c7102d4e7e0a1819aa73b23c44cd83472737346c95e8ceca7331c7431953978f6e18ca9cac0e3094a042a9c9c0b32723129494f53678d964d9a9c7c0b302114e3611690aca6df159c9b7538b86ca460a9c4c5db03494e1e8a2836903494e160709148a7071c6c8564935868e133449a89a506324e06436838aa6ff0dec19e537d82ae176c0d1537b8b2e11f29bcc1bd26ef0d540a180c703354af636292bca6eb159c0a1936ea6e716dc9715371875e197a9b7c3ad0a2d4db648785b7233a4b8a9b5c33104c14da616082608f63074412147a78f4e1ec4319536781660912476c0810219233647688cca69f2344477533783220b32974c5c925d149261ba9248a2b3014c8ac4135900604d298ec3ef2639107e336841ea64b0fd499b494f80c2253a072c74f01c94c5e3339324a5e3174497852ff87f64c5a8dac03923694a962d292a4858f0fd4163427b8c9209ea6e3c4051b8d4a3602d928c9277014449d52e58cb24b92943c375250d4be62e2934ea2fb173c8be44218cc610823a0c64f0e8149de25092fea4b7177497c523d8bc248f28b1c35524b5121e208848692e3016c8b144518072114247cc04d24ed05f62a98970822b05f408a4805900a23e23aec8050eb923ae40288ea844f0714113530f869e4c3a9a1c37125254a8e1a99342a14b010485251e980d247a2945c5af251526a620392a2807f00fc4d4415d8a6205720adc39b02b545b61a3916ca6cb460c47050258cb2409240fc053103d4d8e89f93598bc24d629b0c19b13124b7a9afc5a7096e17da959d2b3047d4c3e2da930ea6bb05040cd535b90da1dfa9acc377104d49561a985b7113a266c0c5925507794d5e0fc91cca6ab0d0c1c252e58372172497253538b624b8a4c0c5b513010f9633d853307c94d462e985f4a69f050c3c685149f3f44fc4124037834a3e7c085400d812e00dc006534d8bea4d2e0528826a2fb15148be534986d649229a3c4410b5a161a9a2c347244d4d0e2db818ca68312ec084533f8bde06ea4c0c0b1031915c63d48570929b0e0c4c0432186ca087c1c2832105b609aa20ac46708ee168203ec07d082a14b44a6531d806a18ec3328089127a21c443791bf1ffe18442a3931ca67b177c8f881a0a0d7016c83543e3a37e3fe41f1502580a24092210c637084146b603691ac883f255420f909aa6771aa433b871ea6731814423533780d20b1a99ac48910354cce00791f6a6630834168532f875a10f2100c20103e94cb616e81f6926f01a449b524d8082192478f5067803e419a45ad09f249a22d284fc649213d480e31d9000a3a3474440b47ef8fde480a43fc17f036921ce43f88728e83105c3a048b18c9201044588f1ea657167c0bf8591030a033c0649329809a11f24a7c2690cd612344a753278bc20692992c6370d154c8e2db8353102d4c868a38388a63f4c64120452b881e18f42955319919623d296dc17f030206d2334c8a3134a205a09bc3f70cd100360068136a583147c8134d5fa582357c0718d6ca583037c64344298caa011c214931898171aa49604bcb98162f2c05a8be2a3b70aac64b41b782fe06040db4f47a3b61bc279fcf3f07f60fc47a34f3f9e7e101c7aa4967809e4b6a39ec73d0cea259a046c02f01194c7602e83d4a6371954212931988de0eaa98bc05d01114c5631186f6a36b46d40ec531388aa1024800531186d20e22987c0b503194c3636a86df0c654c2e32a86530a214c261c488df91be23ca983c16302d200aa973c4c70dc6171c26f855d075a4b9c28885fb0d994c162e9880302f216ac447530389be157428952db85964b6a980c399073a11f297fc5a7253d4bf63c087910c654be610f80e325f14bee21e84350ce6474a97cc37525994bde2d592e2a5530dc495452f5895e) (ReplayFast.packedGroup 6 0x4e7aa04c5b308a6205aa03d22f19f54b7614d81ed25b950168b783bd2603049498053fd824a4ff2936c5c124d9500e478877ea8030a7408b82cca7ff0d1c40a53fd814e0622413c5dd104d4b76216880d0f4d0cde19b823e8f171e2c0f382d2a0df4b741a188c920dd4fe625893f8a7f7129472f53f9a74a03846d353f7a7c626029fac7690fb14eae14893aa83cb079416646ff8d6e206412081d1059d089611286ff04e14fce2588108a7e30d144c053e58b620632917c5dd245d4f6e1b493a4a7a74d649e1d14103454e5e2c5859709094e260e793c8a66f205c8ce92a2a6572034116833c83db0d540f6878b059d0b7e0bd914511a20b7c43a4b8f8b9217145c7530d8bc24f0a358c6b10215461e0639396a0df23c41c54db78bb64f6a6d3d187115524ce25583c9092d1e8e05392208e2f0c7c13282e08daf0dcc0d246b383060a748b846938b6e0d4c127818a8cbf03c432f43b7899a41bc6a743b3827e091a19bc1d1059909d606f83732711093e8ce83bc846b4b74051c8cb113d027e0dd81bd1a42328415d83b727ca09d412783830bda060440483570e8e1a4c19e80a30c461eec11a80190042027c98640a39a420e0c404818119420d5c15d83b727ca09d412787470d260cf42f6883927ce1b5c8c091910e2e1f243a787550eb20cdc319823503ce026c05183b309064f4a19bc8090bda06048c086b30466168419b84e70122023c01547178c3a18ac3af932b21164f4a349c3830bda34bc404818110724f9c36b918106ae464414f829d0f461a4c3dd87590e2e086c048808f005605cc4a680990142066c2d0814309d51c5e1ab83830bda060440482c1041e07940cd87171b4d1e8e14e829f066206049f386d723020d5c8c887c90e9e1d543ac87a30c66079c1d9821b27a6024404783af005602f424047a3a7ce1b5c1a393cb070a23c44cd90ad0d0e4f4c6768597028615742d985150dc31da440a46d78b9217149e9424f907206f49f38383030220241aa91910bda4f2c1a386d7067a08b4127838911e2266c6db86e10c32092416682cf02861e5a370c3470f4624cc3b489190dc21e5440a85b30eb212045c74db786aa1d7c12482ce92671e8c31987970b8a4602127c355049e4cda36bc35506621b5c0ef874f04c11b5e1a393cb0bda0e0c9f382910e8e0e2447788f51112237414e829f0662060440483552322029c0cc80c7018202ec0c89181005624cc1718151129a01dc03586d70c32186c0f687c908960b4c2d08759123214a421a49339b6e382470384a502111b5e1c1818110120d548c885ed230200ac05393cb27ce0d1c1c488f51112034c499807700d61b5c31186930f76112c2d0810909d6127c6a584ff08751b5e3e486d720ce1a1c2cb85410aba1e5c9e6c25505a54c360b981b085030664063828084eb06ec3db87bd0bda20e41be829b101209d40de818106ae464419e8c6f279a131c38c85c923024c34241847d03220ebc1d693ef8f2e0b4213ac7b70f7e1ef42f6818110720df414d880906aa464419e822d037a1e8c48c87590eaa09249d7827505994fb607b894ca7d72694436877f19114fa609c813f00554a464cd9290a7cf347417e8cb6a7cb0a2c1db53e3a30a0e2a9f0c5c1274d4f7e8a3838aa7b748741c553a1875a120295ac28918dd422e1ab908aa43b451c0d24d4f8b661b2c9c943b7876e21425c7ce55268a39323d1c355059e0b440f68195230218ca1dbc3b70576328469093db0f460a3a418c14303791e8e1a387ad27960e2c478899b0fbe0d540db916303be0cc414e82d3106220248c887e70fbe20bc9cd87a304c242b49b88b8f0ae217048c04d2f87be487403a894c8f47202435b86ed0dba1e8a2cfd2bd1b2a4e842cf4b8f80924ad23d4c7690f1a20542d78e6e876f21449ed8d2119420aec1db47a3902e15c42d19180876f0edc0dd447783f6023c10d43b78fd21ea43f387df105e1eac1438477070220240f382d3076e11ce1988327059d0ede310861f030236948e983b70dea19549d7843908c611cc04882070b420a1408d865f81de00aa1dbcda503ce188430f865f26e20edc267843b040e0a140778d2f037911de0c087ad0f461ea43ef8287070220246a78b8f08ed1fb621d846f087111de52687e90f461ea43f387df105e1eac1c088090ae211dc3f64da581e207ec14247ed8ae208c485687ed037911de37a86ab1b4a11cc23b93ae9b4b06042d081bd06ae4dd481a829d09d5353e1a38da525f22e3470a8935046211141b2868707161adc478866913364f746a74da18ed21e346d053dd8b5e205a6d0c813102a1b1c2d78da0a7b720b469053d9902e16bc68347ef8fde00fa9eac97711e92b2e5648acb0c652e3e564919126da0d5c53e4b8d971a2e3c31952f99ca624d46d2425f86aa050c2e2819b04be0b4a3f6c7e70f521fa43d585710d0e165c97c84cf275e1fb41e253c9853a00aa92cd25911e90aee15d8ccaa75317041d6937b0a214ae635a837325710b7e13582df033d19a61a885b70cd24dca15dcca127521d3c15d53978b92066a995c3570b9246448c08633053e1d8c19e87190b414c063b482d49a8b1ef49cb4d2f827200aa3f6d3af001e011c8e9843a8d6321ac47b459f9c9a13346d0459186ae05fc14d93d885770d1c6908ca127520a3417b828b060a0c249e5838511e2))))) (q (q (q (ReplayFast.packedGroup 6 0x208415382bb1b51376e1ab8dbf027e010c0cd4dbfa762024a1d9c5c906ae0eca6d4c33705ee0d5c6448ccb1a3a33741a393cb070a23c447a899b11124d14683939f014e33ec07184ab0211366618483369aef09346448c6f288a348219bc24d1b32239419b4b9789be146428a855d0a790cde0dd81bd1b32172c403835702fe32248ef8dbf066e0f0435b8ccb06ce0d0c13593191b510cde0de817f06ae366440381bb1b7e0dec8c8829b067a32242e58d7723be087c427881928960d9c1a1826b11e223d44648889066e066c09f81390eb23754a228e65172e038ca1c802b27ae395a497c92f0a41375e27385a083cb0d5c09f81e49b7f348464491df1c2e36fca05826a9b7f512c8ef4d779aee36640de83570b961e1c1e086b7107e477c6df87b31bae39dc7178e6506ce038c25891549baf496c1ba8e5d1c3e397c9cd8dcda27209aa6dfcd7723be385c690821f037a36641ab85cb0f0e0f0435b883f100e05fc4018dbf287e0d0c13588ef11e244fc46494370522216c2c192871a3536fe10f8d99037a0d5c2e5878707821adc19582cf03a250fc1a1931f04d536a614d94469aef09346df8ddb1aee0d0c6cc883f1bae44f46e6426b86860e2a0cfd14511a2067c135815103e20bd26d0c7932115366668f81bd1b3232248ef88511a361b1c1a8821f10020d5c6d4939f1b5636840538817126215fc46388c92806509a6d4cd991912477c68d86c706a24f646d0c9a510da1dfc6654d999a3e32246cc81bd1072477c10f835110020d5c6d0939f0286029c665877f06ce23bc47888c913360cdc11f829103a221d42bf86e105a53686665877f11e2266c68393451a391ea66d087a89b3332246cc8e79049a398c6d44d999b3234825a0cb3d168200aa6cccc89288a3662a26c17f230217245a04dab8f1a422a6cccc89049a36ac1ba8d991b0d512ea1f8e2ea8930b3432d82d0a88f0deca1b5445a4b633eaa21c07b02e551061ba80e30e221774252844111ad0cde1ab80a703220cdaa1fd25b1c3d36663bf8d9911dd37561bd8dd4a87b0a6c845537f85364dfaa1dc21f1ce950e6252938ea86f0b3c19e81d1043a0902966c5dd259950d61a89226a86726c441454318b8e1b8c1e0542f81460912a16c36b071550ae10f823ea853157c8a9542785220a6c43a836d1bf950968b583bca5ab0dd407192d4889f113c85254238b8211f28efc24d18dd46963428738a2cf17ac0b581b09cc7496c7314f958cf61f126ccd13f245e366270bc36d06ea385a73ac70b2571398645089b085070a0c044424f849e4dca083c0af020d37662cc858f0a251c5e0828f94849b0a1c38b8355037a172c6ec83c10dca05fc4038e61061206ec970824d06aa0af412d819a9cc31c5c1aa81bd0b9637641e086db0dca1bac073817f03be201c8b181cf053e0a6c730884f19964f9c1c688f5111206ec2f68d2f230218cc338821b01023224676939519f539862e583c10dca1adc07388331cc21adc68d8ced1a4212ec94c8cfa9cc336fc70d8e2b1bfa38bc25d836d0e1246942ee8e1e9bb30a1c38b87910f021e4c3c381bd0b9605fc40383551bb21bbc063918703760a348b382c9058a04fc09c884f039a17b48c08e611a5e508a6ecc717037a172c0bf880706aa376416482bf033606ec73a838304b139d614687170f0e213a737c8890219376638b87910f021e4c3c381bd02fe077c40383551bb20a6c1669401027206ec5268e6186f6375483891de9bb31c5c40c8ccb0e2e1e1c9f3828d037a172c0bf8807109e0e3447a88f312ee219c0dd8dd91cab17b48c04dd98f0e213c9f387910f021da40bf81df100e0d540dd92e11a5e4644a11833104c239bc9d8821b0d021f6434087871cea376472a92611cc1508e1c1817f03be0d541669401067a4cac09c863320e250869d886710435507e0718108a7cb0d149f252298bba48a29e9c15127a550761a98980a8370d4c8b747178e2e332aa0cc7eb10a14f0e1bb85e127864afaa07c29b05e94ec603693b0a80b0d4ca0253a3814e503a99bc3530b6e4cda417c7c9105e4e8a9bbc5c526ed505e19e859d241550563428736a25f13ac2d04107a54644bc08354138bb60ddc9a18157278550461b98e4c85830b0419e45938b2606c2a07c8a1254550061aa81eb027e0b32737c0c11cdd4faea00936180da05ca938c88d12f9450600981729cdf0d540c880bb27920b3235dc0410d753936384930d22824afa6eac16724e11c5e38b8d1e9b9713d440a4b8fa7022692412d13d19f51c5e1438347051a06f41aa8e4d06d60e2c47788f1227e266c9b082f703be0c241828717257a20945c78dd91b964d149bb8dd4904b1c24412471791ba44fc1b583471002375c70a8e6f240e050c2bb8583104a205438b876910ea0a4416a539b8bb24a1a9b0c1bd051a0d1c726836b071623c44cd81df273539be73a93451cdd393614681bd06aa0a9c04f81df281e0a6c1829163059a050c1a393eb0ed2205440985a30b6616bc35b8e4d018e4d82a07c1df051a0d1c0de93cb281e0bdc1c588f113364e6aa07d3cb051a0d1c1c288f1133606f4a088309281d50469e5828d068e0e14478899b03be06f49cdd39b018e17249bb8d070b5e205c40a86b70ed211ce2399166a81f0d1c68e939b268a17249bb8d06a81b0dfc8b8540b91de44fca03539f8b8a) (ReplayFast.packedGroup 6 0x4fb63b98812a7a71c448a048df824a0ada154c3770bc24f4c9ab42419192216c154824085c30a4c1b2878b11be0b829f3c35d0679223617c888ca7331704242939909054f6632c879ca7af008c00e80f28e0b1c143418736a743151c3ed539d9c320cf24b5c021003603da2abc55712d54e661d684d0a6fb186c3cc533b8b82168423485188f130d4c3c442b3824a0aca998c2930569254e4a98828a65f0d1489e53278bba33ea98cc567265d4c261a090b0a5f30a34427516f868a0e2a8b3c34527ed457e1a692bca2ab1ec48ce928a92a70d4c4d589b30576254a8a0c441094a126a858c36b21170bfc1c44f4791de44fc9494ecb89621252445c88b071939e620a85109c5b19cc3194e2b8e16126a712c00f01ed387e0698e1b86f6459a3a1c0490e850aee1a982ba9c33138c27082a490c70d949aa412d824e04b443142738ca63d1a137c273063209ba703c4c7274137f68ef85971055067e1b9819e9aff228c4d291889a9744fc6908375280d223698489108f630d2c2d8812f03151e2e1b283888f1350748ce92bc8b3f0dbc9be45238c321e62162c37124bd0aee44e899b22de0abc1de424d868e06bea1283848357008400d93ec82c31e24319415d873e0e64288409f813e0d6440382bb037a05fc2e581bb06fe46440ae829b060a37549ab833d03ca06ac0b0822f0f6105760de817f013e0d6440382bb03760dfc8c885cb0b3e05741e0824d03364e7c09f8139035e1e2c19882bd058a213c291882d129a0dfc6d2828502e6082410380830a62223247ccfed1f5e03fc81647b1a30200aa3c5c2bb013e201c0de817f06b206ec1bf91910b9609340cd8139027e06bc9cf815d0782167c19e822f058a213c29185ed129a460498394430ade46b447c82150f1610ec6bf87b11c2123e61678211111b1e2c21d8dfc8f1713447658438858b06f404f83590b9605741e086b70b3e20cc1628cca8e370dac92f46a986860902162ccfb1a3612c494c8d20849b167c162884f105a093415d809f100e06f40bf85cb037605742cf82c506b2064423a8331053a0a7c29180a707821adc1bf91910d52034c077908b035e491c47c84cf1c0e134c0848215110e222444688ff11ea25f41c68e2d1c56387c70d873927221a142d68e191a963892354d2cf050a080c1694475a6620b52162c09f06b206f42e5815d0782167c0c883090f16093415d81bb06fe0b44198880702fe464414e84d3035e0b4c10182850d521bcc23d84750df6084410781d11066029c35b933b086e35fc6378243119225d439a8d1a82bb167c0de817f013e0d6440382bb03760dfc8c885cb049a1e1c3c08791109e148c2f6918102ba066c16482c5027e04e44b39035241250848aa427da762086a0aec17f06b2201c1bf91910f021e442e585ed230206b43c9878702ba39e20d6c71b2731057616182bf053a0cc40bf8263054e0574845827d035e491c2678e07005a01347d790b1217e435c001866b00b607d4324915e82bb0dfc6d2817f0bda46044a68285035a020c104815d00560ecc02684cf086637f273cc5ed23020dfc19e9035241208bc13c82770ce225343dd867b0ade1d84700846508d210cc3d88d7f222e42dc87f90ed2086444c1f789369c0338048a080cc9cdf05fc40385cb0bda46043c885908cf319e438f4e5f8e9e0f02729c3430489391e46482449c830d942ee92d1071938ee10182849c2b003c0a44e11a0863fc407f8fc89c130b4402782ce835f06bc8c0865e9c0f391c9fd8e529c03006400780cc9bfb15d43d88d7f21a1376e1ac87930b860f026cac377264d361e1dd814523b135fe6bf8e5f098238ea6bfc4b11c812c2e3ac84808f633474683855119b9148e9f38cca813f0aec291809f05760a2c3d6884c8f5326641de409f813e347a2cfc28b0575027e15d809f0a470a2c428409f996e2c2c15d81b7037606f4145830906fe09341538ccb068e0d941c588ef11e223d449488c9133625dc3d4859f109a208440485ed013e39bc63781b102a233ec68d931919ba1b1c25885d70792205c39c85790822148a2cfc34706ae093497c859f257a4e7c0a18d95014e0b4c36387b096170aec0db81bb037a0a2c12682a71b0e37f46bf8b091616385449a8e070b920ecc4268821101217b404f8e6f1c1238046ed84d1129a4f1c2589307273a38426c3c2bb036e06ec0de835705160dfc153884d104220242f691911b0e11342e483b3289a39bc4a693c7260e332c04f8ddb09a23e8467d8d1b09624c6473c8cdca73b3e8473cc3c91f7d39be1bf835704ee39e26c3c24d1b0e0d1c1b2939d0715361e6c38e2b1c360d4405992bd097639bc4d04e799cf20cf29e5c3d708754c661d98a4d1492344498c81a7260e4f1e11780bd12fd4e6e11c8812a4a31da4928531f86d617741c49139240d4c661bf85eb036203c407783b31cf200ac09c92c4a55b18ac31187c8a477157426f91df875a47628aac02b0cbe08bca0b416782ce07fa720c4ab1c81422e0d78e79853a0cd40e7844d0766513432f4e778cfa1f22732d2bf06ee178491d4e638cae1bc272ec80d2559395e26f855d0b820eb42884e2f81c212c46d38d989c2f188c3784da982ce05840154d9986de4e926bbc80b278d134e024804b05a50cde2e084d28577093415d88e51aed0aee19b83051a3e0cdc0de8d991aee)) (q (ReplayFast.packedGroup 6 0x14c0468ea70132095423880cc92130ff492743019de60ff430c86611016165440385990a3a1ebc2a083d5121624248df896319b63bfc3cb850509da3bc431d900c84cb1984108820f0b2a166493e88bf118248cc925890904ca14742a089591eb63bcc74880cb1db649741f4840906023d024acc20f07aa0fa447183fd1df2534406587130a0e3b82471c3e9041e3a7474183ef01963a3474083018a0e1c4a132c66124fa45744ae88bf11c61864108820f101a201c40487c70f9e25641328263050e0a2c37883011b663a747508e9f060718dc39686888603198410783011d3a49d474f43018c32198449f830306012566330820f1eb6256466d87df1ec1256674884110fd23d5a132c8090f8e1f3c330927d22ba25744608909249622fc47192330c320844107826704ca1cac14689591b663a74a6583f907ea1a2474694df1d2a18dc029931b1d3d36ce10783fd06025344153881e92b3083c3068e9d06020224181c2a7005a07ba133ce831df20ff466d87df1dfd099640487c704ca0fa44ac841f20a2175c1338db91b761c1c3f48f7884cf0fa43e78809197e1c447508f81251a183493a830309624d22132c8090f8e1f3c4038db304ca3a847c083fd24ba0c0c70194b91c09099640487c704d209941338db51c2653847024db58e124b347054db390121f1c6d98db529c3147c3f494df9eea0ff474c54dd9d0e3c741f88f1aa9b7536c74c8f5707e23d22a6dd4db1d1a0fec7a054db87da101c7484f439e863d242008f689e8710142058f42a9b3025c4a754d7a9ae0fbc1fc8f48a9af3d5c2028f40a9ab203440581c90732197431954d38cca199c78e54d19eb63d2c1f88e9c9ea318ec31c8f50a99f19648a954cd896e1b148e854cb8c760fbc91654338cce1a323f7c2af0fdd1b4639786a7047a1b42100c667040122b62f083750d6a1c444569432a9930dac2d4934ca98f153c2d29350a98b1c2409a54c386d2175422d543b81d250eaa60c3510d8e4742452c0e1095e2292a5fc2fd0f1552f601a86410c21493e01a8665249e256a29cc539246d217642e8856a977111424140ed812e09a407650518cda41429f1c2ad21e9077602081dca2574f8c89554b986d61764a5bd2d128c952d644e941aa9674e9467e54b18b2e163428854af8bc6495a9a5c5d3269552b62e085109c2b006c70a536586821b1c9b251538b72156c8a953bf86aa077c9df54ab8ba617dca54c945294f44fc947498f931e4ffaa52c3470d8e49bc13554a38f0e5202a50c4ad0e0e44b439a89771295527e17f9496a93b19cc91c549b8bf2104c85850ad8db242b2a4cc2fd292f51dc92054958dd21e3c1e0508b8682422a9bac5cf0a9617d273ac0e91ce936961bf8da4a63b017498e47f78f1a4dd2072c7f701c94bfe01992fea70708c49c1522f86ea48ba46ac03300050c8646a83208d5f01a4357506980e641a27cfc3711f3d4ace1a492b2a3a316a48e84db186e236c2a45c3452915524e1b5836706ca36eaa48cfb708023f4aa47c351102952360108148a917092c0c646d781be1b5aa44c019001e032233fc67f0c65521e695855319c94ee623d93b8846708cc3435485a8d251aaa41c34508b551ae7db946b1fa552061ac83c0a6974d2c2fb547f8ba64a3aa3ec32b06460b3aa3dc5d306d6116aa3cc5f928ef104c1c6411b82360522a3ac5cb078110de21b8399075e18caa39c36b02694e7e1ab939ea8ab51545da4d7d89c635f2a38c40921d94dfe0c0937ea8df174c2fb5469a8d243dc1f89108a8db51a47db946b87de3f02a34c3fd0812439a6e4c5a70b4a3722a33c5a90b4a2dfaa32c3472859134e2699086857f0d64403817f0b960cf415f83c0a0fb16a42d28e2885cb41f41725463998e1514664546186d62e3aa2fcd0d0a8a345a6a1c5ab0b4e16946a14b398b4e169459c545d86b24bf41e0534d8ba64d3214ec29d066a0a7c897545b86ae4e2416882cf03924fa2a2cc5c908f9140e0e48502a8af1f4c49e54558aa62f0a6bec29d1af94c5630c9314a8a70da41c54f0d9e1a2f0a9ddc3552775514687f911307fa3f229dcc6552771513e195832305a948761b4921ca897512c2a5854f1a09403e404829b201d470e9e091c2a89b173c2fa544b9a2a1514685544986620c9c16a54478bde06f2a22c343068e2b3aa21c35702fe4f268c893c9067950fe8b5838ca873189430c8796971f0d1c5c793fea86f4d141a39182914b17541b485f7114a0692727c5a90b4e16947275427998e153c667417d82fa34542a48ce0a7df0b443af944927dd4ede48685f89317262c4948520a05f2f0c17e8bb097cf0d0c1a38be68d631ac41c64fef8b9e14827d8d02f1f6203fc7f7477d80324eda0b0c77d02c1509625991a4a8434c3c8c2826aa76b06049da81b091bf1da446f506b868e45225fcd06b17f2121a9ebc65b0f3122d601a88b4804b4f5c0128632a76b0bbc19e50678b8a144a175c2eb06150bbe1779420911b0d944464e2580223892079d181276a1682012d067004a03caa10c11d0eca0a929e9c5dd01c64f4aa0ec5c30a21461e1ad9186a6bb17141ad80c126b900de06f8036a61b0dd49865141a3de45029f6c6c727d9502e1a082b6a80f1b1c8b65403868e205a091c4e702460cd42d050158cf640521d1c4d7074613e29fdc21f0692216a9fbc5b311f5) (q (ReplayFast.packedGroup 6 0x3b5c3eb803124fe1094285d24b019a258c395860c8a0f0ff402e94d50cc2202428387cf0fae3b7c018808910de45747ff885707aa0b64915450787fa01741e394d50cc21a0410788090a1610ec283893d011224fc31b886f2496098c7ff896310361834395870b0e4a1e6a283c0310a0e3b7429e8ee30c6e19d49928ee48a170ff4a6a866100a6142c018850704aa11c48438ebd0cea24dc772450b87fa0174404893d011224fc31b886f24963ffc4b1881b0c1a1c2c131872b0a161e6e0668f848a0b0ff41e394d50cc219740298681041e202c40383c50e261e5c3cf843b098e1f3c0ef82cb08e211bc28384250f3624fa212cf270c6e24f209bc303090e181409b84250cea5352212c05d0cba3ca42128f2b0c720b1c79091a91d5600bca2b44259016201c2824137890e0c0ca6a865d0c0a019c40588070cea14c428294d50cc20ca419a813708ea207c12b8255084a141c1fe805d011224fc437924b1ffe258c40d8cdb0e164c5c7c34507805e00c475244259f1245dc772413787fa5354330865d00a6045c28383c50e26109409b8f6f1ee224dc31c87d31d9e01cc357413787fa22444ae8cdb1f121cc409b93171d7611ec7c34891a2ba3ffc42b881b11220b64244817300e63b4a243c3030cba083c30280671016201c7438487117e141628287f58fea1e5a45fd4d5041e0ca419a8ea30c7222fc38985071d0211d4157881f051a201c40486750a623a841328df91bc237eca5c8df6917f109474a93250cea3a82243c069041e53543308e9907f21f5c33a8ea104ca24dc3068e7f12ba45747ff885703ea475c1ea43038cba0e64107880d0b3a0cec2ca858f03920c0c80a8e9086070c0c45f89091eb90c0e45f86051182535433080671e3a016c33a8f5f060625744b1915d249649f44b882d91d9a01cc4718f570822121c0468edb1d5e095404c915891c7202429887e90f8d0c0ea6a86610cea3d7c98b830307d210443e987131eae14147b048c1a9aa1cac06688bf1eba1cb433a8f5e90c31044933460580ce083c0e48e891e32016c30288611e5d181630282111e6918163028f2d29aa19841078e891e32016c03383fd1182238c798895912ba258c8ae8fff249607d444882631d8e01cc2788ead135300bc082808692b34c5c79b89098e9e0332471c3fd101a201c47193171e6e095c3a88e6291c70ff402d880912ba45747ff81f507aa098c28e850b1e7224dc8348ec691831cac0668f370e5a19d479c46059e32083c744806711c63cbc33683f104223cd43028f39126e3b1c460807307e219b402d90768c0b18ec1078e8907e219b401a805b10121814345820112be25744b18263237e3ffc925920312ca021c252850b1e6118161078e89263a3ccc40388090e56033479b87331e62181442648e39e320724033820f1d12016c43048c192b61cac39680cd1e6d21861cd880d0b3a202c19d85950b1e20240af853f0cf640541f487cd0f8618d434d82d90f9e07dc79a4067841e0cbc19a82f50422019c7448f191e6a3bbc02d86671182238c79689090c76202c404895b0d1a1cac3e780cd2336218479b490b80b624264b1924b05d1238e1078e8904223cd4460866700b620342ce833b0b2a163c0e483990cba535480a86751e5e3ce4471895d12c63ffc925895512ca3ccc244808d1e6246a475648e3a9aa19d479c859503920e642c7880d0b3a0cec32e90151e5e014c1078e8904223cd446086671016201c4848f3b11c6077c12b93d71e6e1f3c93a49098cce18e449193250d163ccc798872d26363cda471c81f0b2a07241cc858f101a167419d865d202a3cbc1948807066a259c76c803125823ccc3f1850527dd230620483fd1e5a3cbc45fc67b29a921863968f38860300bc31b9312819b203440380cc84cb2034403872b0e5a3a7c066c2571cc5019e1088335065e0bd4107880b1012019c0668e9d1d0e3a0c3338fe90cf64574a6a87cd0f8a2574746852d0f9e218474c40cd873620342ce880b067616542c78809039203347928eed00b219ec80a94d50f9a196c78d852d1e560ba4791826510e1033633d80cc85d3102417440cd80b60e6c406880b10120724a6a86330c6a196c06683010f9a14b4333805b101620243e287cf265a1a347788eff1dee09944af4301819a202c4048f4b1f061f3401a80890a5a21c47ba8265a37e26a2066c80b101203347a587cd080e14b47ba40cd9016202420884091e9214b43e6406784220cd419782f5041e202c40480cd29aa019ca6e94d129b61f34a69851d04ca099e1fe84091e81099610788e31d21019e033880b10120c041328e9d1d0e3a3416e87c50c761f3c0fb42658602099c13243019016202477c8ef31de2534c3e687c50a3a1f3c1ea91c72995099e16e8267122e3fa47ad42679016202445f88c12466492c92e851d0f99099640588091e4a3c7478d87c50c7600d43e7893c819b083c0338211066a0cbc17a88090cc203347928e871dda3c741fe86751e520994437924b1ffe258c1ea895519b614747918f2b0fc61f1a132c3fd011a022475580350062095478d8ed712ce3cac31c8cdb058e25747908fff2352255479140cd8cea1984107806704220cd419782f51012099416e8e831df23bcc77e83fd126e3afc18087c704ce25744b1915d1ffe492c8f4896509121c2c77a89091de2) (ReplayFast.packedGroup 6 0x3cfc74b45fd8c0217f42d046458c8a0e6c1cc879b1f660fcc7da479b87fe0fb47df4645880e191232ec65d28351d4614d835525111d262db845726451d160708d948e7f02c48fe4721824a506a37bc36b07111b3e52c854b14891abe51e854f14b11a7e51884a1146d19fe33f8b35096e2d8a33fc4a1095a2d1a33cc9c5095e2a7a32ed19d2645196e3b481250d25195e05393368c8b0e6c1cc840d07f64392309c0431aa1184630c86230de518360c88047291203240498021201518163f386a4810f015c081840f010d156602c91728a7718f4345450b86a21b1c2d488168a0f1f7c329881924251416023916089ef144c931851489e7010430844dd8cf62462243c9551ddd11c63e983a71ef90996304826488ab15043e344259012201c42343a78fa21f5c79d433b8fd6019a180c747233d0b6e031848b12c9099e34f93c484cb1ff484042578eb2201c40482558c162132101c80d101219e20f9c2671d220fbc74641e9a0463a541fe8f5281f72034404867701f505de406880b073619fa07dc7450e3d03b62d494aa8077080c01d40cd9016202433e82f30f9902564058809010b19f43e1403b841a00ea033c80b10123e5201fce9508163a6201dc0670c0a00ec04a82111e4a02142ca803f0392163c406859d067603347a58399202a3d6c07683fb04a903b60668f4b29aa19d47c08595007e07242c7880d0b3a0cec1cc90151eb61ebc3d380ed126e3b44039811702ed03b649b8ed100b63b8493f906910dd033601f820f074200d407d80cd0fc63dd49338871237e03b47bf864103d213cc4b38ee081db203440382570dee259c22683a71dc1033610783a101f600d401f880d0b3a163c40380ed1efe095c066873f0dee0a2c3a88f811eda11fc85490ab1da103ee1f4815f29a103b67c18645006a00fc194833503d207cc16880fb1d6a03b476194bc84ab1fa47ba40fb806a03ea0f9c6b71f060e842ce858f0b3207bc027804b1dc2146475a8485055e13dc22a8df283d300d412a8eb501f7115480080ed920e21e4933403f80b6083c40588090c32195c32d81e90cba079c7bf8f831e9600d40768f5b29a219b401f927d05b21f3428e8531204e3dd2076cf4b1f061f3c02d880d101620240af853f07d21f3416c803f24fa07cc309866b04c61fbc7c08ee10e421d2408b843d0ace053201fc8bb237e00fca5e8ee109da4232042c0671016202404280ed0a7e1f0a076c21100760214a6a8f25041e3d6ca68880b10121f0c3e2851d05b203ea042c09500760844792805b00ce202433086270c3219ec33a8f5b1f0209943e382d924fa22f444180851d6a03b476881a70a76473a076c05b01fe124c07640859f023d6c10782db1da224dc1f483f729a202147b642db809607240398099005636a429d42658a3a14c47ba83fb204e24dc0168035005e00c47688f4b1d6a3b8403982551276485a099cce1195a0bf466041158c163da207dc95720a1025601d820f04223a72029c80d10160e6c716403b8c0a019c107805301f63a1c746803b01063a4201dc667041e0fbc01d91a712b6336c74c82651d4614c47858ea0807718ec1f780690722199c0e18e7b02a21ffc404895f12ba258c8df915d1ffe07d493e83d512ca098c16c82db0a3a175c9398ea1126e123c3868e7f0ff601cc278896d09ba39f404a803b10be184480085ad268e231408a803f11d503ee029806702660c0407d80350c7624f207dc3fd0cca3c6c07d84710c1903ee1fe805d0cca20244ae915d1ffe07d493e83d504c60b6428e92731e9e24dc07d8ec8860304cc029806703920c0478d805b084911c693a872b019a3d32212cf4110162024212853f0cf6057c31a87cd07d20b640fb43018266019c31d8409060246fc4af868d0106534a180c0670c0a04cc24384090c76403427683012496258c34694330c263cac28287ef1dad0c06099848708120c042388f2b007e3b5a180c63b006a1024800844d201a13b4033880d100e07240278117029a05240f381df0dee141c7ae819106023aba283c80d0b3a0cec2ca858f0605141608b804f101a167419d85950b1e072478e839b202a079c0a644878cb620342ce833b0b2a163c0e48303081218ec01a880b100e3c74a19895f12c646fc925900d10c213b43fa8f5688e3016c1744425901a167419d85950b1e3d04181c39b202904ce03380530f9e18143eb87d30266202c40393d70596196c1818796874b423c80643039bb21f3c09bc609210104ce405880710123d447be8f2b0a620e9402d87c31f1219ec7b082c71ee21d6499c40538c0a0c0c24381370266014c3eb87d31ef9014e3028303090e04dc099850707fa1094029802f08e218dc31c8f870a16499a238c02f127904ce283850f0a09014e02994d5100e18dc31c8ebb1f0e095423d931480a718141818487026e141c21283fd00ba53543308067100e2024a19895f12ba2584099915d1ffe48040fa881b04c619d40298237051a077c12b8255109a3aec75b8eb91d6617bc39686a70e22156436787791bf5014e147881f022e0f1c32e80530d02083c2ce858f0e9e1d6421d87130756050c24194890d5d10961fe805d29aa3c8c212802f1d56095440f89671e5618e4491895d1ffe19d47948877058e3b14790847109a51096212893d04ae18e44b38f2a8a0f0ff402e85071e46)))) (q (q (ReplayFast.packedGroup 6 0x22fc75a8483020a114c11e8be4917f16742c790890366485c99480ce807f0854132803e90f34fec478481f900e20243a387ef8fd6212231cc03b0c7a18e478b403f807e3db47ba840d0f43084c74e403f842600fc20784111ed11d4e7c084891eb507a60f48f6d1d3a0fdc7ad46f59d6a3ac41fa8eae8d9f3b3c1fa8ecc8d1f163c2cc868e8d5f01c407a469f808e3baa317c6190f850e3e257838e8c4f137c2ad85108c3f066c2898515009a196423483aa8c031dfc8a3930c8b9b130c22d439d86620c9c166439b8dea195423f4399a8c6332a133c341293505762a5934c80530d14a5f401784ce2a94501839d0a8617340ae89bb0052127c261801714a500a651283990bde0e742a185cd02ba1abc3a9802907361804a33895928f6299a300c34706822bea1cdc35f0c010e661ce85430b9a05744dd86af12b2299c2e98a2506ae0e642e5883f07821adc52984c325321a7c2fb85a516ad0e66512839d0d5e256453387530a86519c351839b073210cc24f94aa8c03172c43c883f0782066c0dd85eb2766189a2e6c39d0a86173430086af0286238a300c769144a25643c3878d14be299ca3385d327fe268c48689570bed17363b4861f0c5e173436788790c021e7a367c5cd0ed20e742f78601147a151466a8a448b9b0e7430f862f0d9e1e6455188790b9a17ac2f48a2514ce28645048341262219fea5388ee8c0328941ce854312b218045338a5f0b5251821ceca25154a0e74501439f898651e21cec67f14ce1e841ce87cf0bde0e7c4ad8a5f127e28223d0c67f0bde172c5338961037519fe4dd839d299219fc34f94c726a217e45bf8b39093e130c3f78b788d3f174ca54467fa992297c4dd839d0f9e22fc55194770bf2127c2578af10682526c40f87ef0d3d0e765128aa5073a19fc2f78a8313e62e8c1cf8aab06d24bc45b3467f92b2299a1cec9bb14b20dac2e9839d141e0d0c13594c910b223dc2d2890d0bf2127c26184bf0cfe20fc5bc8a4d0f4119fe5cf946713f22cba1ceca5910422a94558839d128a44fc41f8a36873b4d442fc85a5097e0e7453d8a4d14e10e7624f883f073a19fa558d4c914bd2a962f791e0953f130c2fc48bf828622fa00bc0170d5d29362b386008def0d1437b4a37944a294c533871b146d0e7e526839f153d2a8e5128a5905fe286254fc851109e17b443c4a918ba64a1a547c4c314630dd4a6245f18ba617c23a9c5430ea528ae3b8948e91630dd438880e324511e6e02e88b084cf2934304879a802f150c00b8267145527e62b3826693df172c3c2814d0335279e1b4826a93bf17442f949d586ce0e2a0f9c1f329a1271610b8432873b0e741cc85c9018e11fa0aec5c502b925c61b4916e92b31fa43d585ef037a0e7c00b933f0bda20242f78959099e28ac313c62707321a8c9d7496d868e4af24adc39f103f207c25684c313bd24fe2d4896c8f431e844f784bf16591e8626184bd13a90e7e41c839e8cf317cc242c90512950e7e41a944702fe2894404839f0b92256449f85e9090a16a45d08ab116d62e2c4fc83690a964bc2242ca25288e0e7c0bf85c9127e20244ac85e9090a256c33c8aab114a27ca33cca250cf222944f38be70a961e8233cca25156219e4552845f06ce0a2c547439f873e28c24adca25288e2dac5b38a9f16b60da44b89374873f256c1cf8a3692e30d1c4a38951133621b49a293ff11f652fc1c48b570ed22bc4583896785ee50f21cfca25288e05fc4b3893f12e205fc49f8a25073e2ac445289f8873f174425085f7128e266c1cc839f068e4d149ff88fb0ed2530c5518a91028614624b8c4a117422aac4b6c3472985259ea2385c50942174451285f7128e266c52c8a5f268a28f2209c4130711259625085f692c3060449f495b8b52169c5a7495982fe17248c04957946e12bc4dd403786e600da49fc8091ca91d5e3ab84d092771dd48bf47ef8b8e1fba493c7b11247249c27e4485873a0e6437384849213087c07492b8920f128c94f48eba2d64c4245ec36b1179238e1cc839f20cd23061af819a917f0e641cf87930b86146245ec3411e8e42c2448c34724f1220e1a69183251521e6403817f0b96460243bd1850315218618481df05a5211e1b5934c903f27bc2578b62890b172406384849037251c4cd928a8fff12e422d45f1897217da052c0a50be11e6e3cd87528fdf0e741cc92d88f371e6c305839b0732085c21a479b87320e6c3a9860b08651d4e00b8a2a8bfb178c2a0401f8cd6426a00bc01707d2007c04985fc8c8b4edc4d140298052005c1cc839f0f3605322fec399073617f43e983e90c4e187c3028399073617f432287530fa751a41fd8411080e43a22fec6450bfa1d4c3f787d28ffb17a42d047ef87360e643f787f587da0fe47dc46018f0a18023cdc5110b8a051a322c6450f351f4e1cd839928d518061cc839f283917f630f862707d217f41cc839b28da18147e945fd8c3e189c1f4839b0bfa0fb420286051f8517f61f483991f6e191426883990736536c30086450fa60fb41fd8e8b0bf91fbe7d987e3880a3f0a3e9c6010c8a0e641cd94db0fa63a3c2fe47d38c0219141cc839b29b63cfc2fe460187320e6ca6d86010f3617f61ce839f0bf91e6e1cd83990f363edc7e083eb1f911e6e1cd83990f360fdc20190e68f370e6c1cc90ed07e243fa300c39b0732) (ReplayFast.packedGroup 6 0x81c083931d020a3d8208ac7591c85041e31e88071d223a8c13d922d054e257c8df84f309da1f7c37c41058fbe250207dc117008a0f8a033c03b0b3a16542c785991e0a25e498e82071d0901968f38038807b017401c803d23ce3d5c340820729bd00f620883f923ce081c748403980ba1a04004803b04360174004803b0b3a16542c788070b32020401c874f0eb20a34032806701a601ac28d907323e6120c01e8ea900063c4c2298bcb1c6a36240838d3e807b00e43ac874f051a019c004805d00ca01ac28d90730e8e0414333872b0c7a14ec4af8ff90b1e16743ac874f090616642ca91f300760cd419482cd007a00b40ed81bd010e211408a403d8b1e166401d833506520b34403868f007a076c07d8086820b00ec78c8f011e463c9c7948f210fae10844af91bf1ff2113c44981d91e363b5c755860d248d019e004805d00720194146828b0e8e1d643a7872b0076201c0338f191e023c8c7938ec51e523c843eb8421091a257c71f8c0d1b8a362c8df8ff902024b1c22788931d5638cc78d860d1dad019e01d80671e2a3c4c76086370209019e333853b12be25747fc915d00ce3b1c4498fe91d7a183c75f40678cce14ec4ae8fff22ba18f4030810524fa3ce47b782dd05b63bf40af8f5e80cb1d647a1804720da0cbc2ca87591e86011c77581b100ca21140dd4065865e0cd417a85951012166403384548073019401c41159016163c40385990f321be432c851281f71f7c37c92050a25019640388090fbe212201cc05d001200ec2ce85950b1e166431c80391e063c3c78084710cce0454043860f1dd20b740328fe91b8e4cb48ae8f0508160fe44ae800312f21a2407d84291e2a1cb4789411580763c0c7808471022a3ba416e9282822b00ec78b8f0f066a0ca4167859d0b2a163c2cc860f0a2a3b5427a8de507f2057c4bc40398012017408a81f30c1e021c0fa815f00723cac27a8ed683eb163c2cc83350c1e1454043803b06520b3c6f2815f040100e602e8667001204540f983a70c7200ec19a8329059e201c4048201286637c46f78deb12be25747fc915d03b6075c01c83510d8e00040fa81f725421c247cf88c684031a7ca6b41f39e6607a4238815f1eae09ec34f8f48822b47e4004832f066a0bd402e863900760ca416786810672202c2ca858f100e20242cc854100e6212442687cf0f9a186433a811529ae07cc0239215075614542268093003601ac0a382850d9e061c0c8828f0dea08dc01c80972022225405c4115a9a61a344ae915d1ffe095412b820100d204541638f7884af3cbc7f48ef284ab3c8c78e820192aa3bb477a93351df907ce0f483f902ed07a679982ad1ef905de7b082ad1e5d039633887f280bb01743aa880710121f9c42440878076021c7818f17055e3b52043cee7055a0ac476c407d8c961d2c378405d80760024043821b002e00ec7888e9d00663cd4406880b100e20240e5805d1df2016403e855910e221bc8df8ff91ffe01cc3238f6d1f0603940bb8c190c663d6c3a9866120a5039601d8f110cb2194c7a5844f1efd01f674e8807101207a403e8f4b0806080203ec2571eda103403e8f7480bb057c79a81e901ca01720f4c807101201cc0f440e580763c4479a8329066a03944c482cf1f060ab464b40e580763c4479a8329066a0b348ed8ee080bb3a747ad805d00763c447a581f30c9222d477080e50d763ad2072c03b1e22201c40480e5040301cc7b640e588a240fc4d440878012021c103803b1e223cd47928eeb002601140238ee11e96427c457915d1ffe03949b0851d02be14c47ad8f7507da4142072cf2505b2215c0af8f5a810f00ec78880091e6a0ca419783351df2021c15382cf059a26247a582070c92010417a8f2503b622bc8ae89171eb61f7c03340879df200ec78880091e6a021c15682ab1f063b844c480451e96081c7928093008a006c038814d1eb614247ba83ed083d021e00482071df23cd4197833505ea3c9416e8c9280e71d6412a403f812601140cd400984ae00ec4048073001218f431b863901ca3c4a004c265040a207c01f80730012021c16c820112be25747fc8fff007620243f5833b0f8e14748288f09006614ba100c667100e2024345839b2865021e16c8f211e5214ac02e833b1e3900261328073007e081440f803b100e20240048f151e5218f4333805b03ee49f43e7915d10922574395853a80130994039803f0076201c40486630012016c93e87a122ba000c4ae87310fd64c5c424874f1e250026039866304ca00fc102803b101a16742c788071e023c8401987310a76257c4b18ff92496002404382370a56015402c8eed0fde3aac0ec82011e4d1fbe1028ec5007e069c47e90888a5700ec78080330cc61cc429d895f1ff2002411b863d03b60a9c4b1924b0a563aac3f2927f1dad1e86331927d22ba257440388090c7a14ec0fb839b8e561f3c4244265842601cc01f8205103e00ec74a8e871d423a14398863d264a3a44132806502be3a0a132c03b1d0a199c29d895d22ba49f416c833a84031d3c1cd86f0820b09a4030820080e708543d08215007e3db41028f25103e3e041328f7500763c4401990a91da2041403b80731eb64b0477c4105820a202440387ee820b08547b68205103e3e0401d8f111e4a00fc01990a91da216742c7874f1efe1fac840828d0516)) (q (ReplayFast.packedGroup 6 0x556a1f83bc82a7009c00e816f068a06fc52a89b5148228141b485db0b2a27bc988943708aa0a9c47788f102a605548a2889d04c9165652a82f705fa165450d49ef8b6e0d144f789a50ae220524f7c34510da4c4450249bb86aa26ea3cfd43f121d1bd63cf86f50d25277e0e781c9256d26ee50594a5149d26a641d87c28f9b0d9412347c394b6298c3e186bb0f9a0bdc4ff81c90b6e5184a3283298ed223c419482d29327073c0e48829859e196c16647cd8f861aec4ff8629039618c40e787cd060e183419182f510522e942db86bb0c1a0d5456882c713f520a6013801d02de1aec306835513fe07244bc8b870bb22b3c0e489ff0d7625e41b5860d06aa0c8c0e58015039a008c4c980c91fd64d540d388ef1fc244fc41486fb04d20a145714993815e27d24bcc36b068a16dc4bc498f86d60d140e781c90b6e06bc980832e92f306bc928832e8f8718c431487c292df0d1c9c5881492c723c4a5f48eb868e0bfc47588fa92c346e49ba495f8ba221624aec5a927fd22de0c088b692b7153c13d495986d20d94549495786ae249a4aac5a90be92506a0d893f824a454a493c1cf0392050c16a49238ba22c4a47ec34106862ae2471c5a911ee24341c78b6c918f02bc0c448c18fb6264c1c648bf8b522e3a45bc8090706464245ac7b126a62ae237ac6f51471212e0de85f31095225625789de9127172c460481f8712264c3ee46238c46286a3f7c015004e27ba3d0c7a115d51f5e26393a68f4f20a439785f68f431dcc5a4479f8f3e2bcc3b88af88f3f1dcc3bc8b7a8ea72e4c3638ac88def2bdc5cc877317391bd650a812f13fd1b3e54c92bd155118e631c8ab28d9b2b342668b428d7f0be41c64661952a198459346bb9082296c50a834d108a2884527883b14c644f4519468f94660da4070925f13d51a3607093f28d1328140d989fe8cfb06740da466591e21bda330cb1f22b62c4a32fd22f153518f61b4836b156518e64fd93a516d918ce3c294288c47285417c8a208c1b005401381cf03920b3c166878d029117ce0bf880706be46422cac629039618c40e782f506fa1f0a2c8c8ef0aee25ba2c7c5e1085115c652a8a150ee6296a2acd21d071914ee25192528a5f19cc84a44bd897a303c2568c0c897b12fc25e84a7182114ae26184af1b3513ce27984c3095a2ee2279cbc1095e33f2243c5ef090e46346774487895a12dc67344718fea3eca22ad321034511462dc83ad2396158c2cb8512889f16d4058948a88530da49ef86d68843175c25583c90939107e11890ac84bf1e4c12f8dda87c7152425f85f887bf1b2c12343d58efe451c35a43cfa5d6042a1d3c5cf04f50e6e010801b002d0cee3dd87b500710ce62ea86d6866b02bca1792f6848f0d1c937838a82830d7c2e58141048d053e2a284d70be6053c27e432f868a21dc37b4329824a52d2179c89d1336506c8bc881485cb248c0c542dd8ee60bfc4c742db8b6204bc493425d84a2097419e42c7a79e4b8a157c07723f50a661a3945284f716942fa4265834a0036a0d800d2545095e3e4900f0f85095602693b9078a19641e042038d5602742254017802e516a100c017277507de00b945c83eb005c9c441f3802e4f220f4c0172885075e00b93e882c3005c0b041ad802e36a20bbc017035904de00b865e822b005c81a410f802e4b72083c0171a89041600b859081f7005c2b840cd802e1e9a043c017260d019e00b92e680c7005c97e405d802e477202ac01720e100f600b86cc8073005c319402b802e00aa019d1f70c46112a000c0010fd204da004c047077d000601c91e7002e00cc033803d0072072c02e8009007620342ce880b0b2a163c2cc8107000225e433280cd01f619f431989190c6a021c916805112ba3ffc4aa83d51dd2015403183df05e6045c760865f23c903ee00b8039006600042cc859d007616542c78979019a017433283930012041c033803d039607c4406880b0652201c40483350cfa250431989190c6a1954167922d079e3c4c5748def1be2379c4ae85dd0a821ecc0a883df1bba0a1c1b88d7905ca1afc14c8854819b00ec28e851f019a3ba2000c0170072019c0e5880d1016000432c80fa8003005c01c80670396203440580010caa03ee33e86328003002402e863d0072041c019803d01f63cdc7ae8f870cca48b4156895f12ba3fe47ff81db12aa000477d83d50a3a033207dc03b066a0ca400482cf00ba18f401c81070066019c01e80fb02ee021c332922d00a2257c4ae89631ff23ffc92581d912aa04147568eef022e4a52082c2ad25fe3bfc7518079012503ee01d833506520024167805d0c7a00e4083803d1bda03ec0eb8d791ff20a344af8203245a10847af40fb901200f46f888071bde1b1c6f588451bd2377c032c5d306d63734947403380ce00f401c805d001200ec7878f330c7a01947ab8107245a257c7fc88931dbe26247be86470066081c74c4067807a00e402e800900ce3d248f3803b1e1e010431e880b100e3d5c083827b245a0a9c0f4895f237e3fe427990a5249a13b43cf86531eee22dc36486cb022a3da2033c03d00720174004806500ce18f408380fb1e8248b44b1924b25fe081c74640fb820e041479786650c7a4c74916810f1d12257c4ae8ed901f63ffc24341079016165440485990f9e2502082c80b0b2a20242cc87d72366) (q (ReplayFast.packedGroup 6 0xe2c477913f06fe22d49ac8aac916b0dfc1458363064622d44e3899313d61b1c52248b5851617cca22838b11de44fc8a287c38f8628ca366c6cd116a4af43638abe937b130ca6048db86aa403a18bc2ff068e45b4470831711b5264e0e781c9059a0b3c4c98769137a05fc0a189e10b5e1654a30836320f227ea2cac347071623c44cd81cf039216bc9459345171e272c4f88769061216541674a4d839a07241ad8260948b272c8b689f10d76185c4f44a41939228f635a89da94730dfc4c749d19c0e27421e0c5c7078107ae0f581f4946f0a849624a2da7fa477a512c4c528451b461af947489ff11b423084ff0b410e9601a83a48027004c007817288a7114c32181d9277a1b422c8c36904d61644a52495386d6174c4a94a1b868a2162170c34105c11f5e2e087d684bb00ec12e4a19830250323fac3fb0fe918ce2e186328737004c1cd46278b72189a50ac5c72929077632481dc840711ac1014a0f8dba4e32120c349048120be41787c485bf0db416f432191ee0c82140c17f05010b8617c82e094131df4700433386ce41ba14ec3330539280e1a493ec911b0d0444649f985fa3902499c5d7126527ce1a89366821f0c1c08749bb8a2e14f4449492189c6144a46bc3670aee15ec24d88d712420c449c04413882617d24c7c80727cd17ce2f989b692f30e0419e48b5802a007401381cf0392008c40994030ed216a42d982cf16821aec3d0459583920d5c2ca89fe8e4f1c9c96146f58dea25e456a476f8ede21e607180e115191dbe56d80df153517ce43c88070be60d743b781b723211e7e2e992488eef0d14895476f90f206f44dd837f06f60d8c4c7879f13e622d43bb876e93e721e4427498f851a17ca45ac87916121e7c5ca809f15ea2c741a082f9070a23bc89f88b490970bdc1c647cb868217323cfc5f306ba22dc4dd45f3802a008c3cf80c90be6029c43c87cb051e20d441f89bb06f627e44c7838d11de23d489f8889109623f6a3f88b596ba48bc56f484b972a2db457287ef895e507a3e5c01500461e7c3e580c88f3f21e4425879f0fde26ec43c836306fe0e0c97089f30eee28423cfc7ef137621e445a83830f3e4b8245ac879109717cc0de47ef93761fbc43c86e3106a20fc45a8ddb13f223f44258af5172a2d745c885dd0cfe42c2425c835107e21e442589bb106a1fbc37188b506460d8c1bf943113e6224c2878b0a93f321e458e8abd164e2c4c4f7925b0be60dfc56a48b58fde1b8c2e38835107e22d40e6880706b226ec318862926fe1f124f9c9f30ba627bc4fc8a6914ea496c53549f98b560d1422d9135095e2b0a45ac8790c4218c43ce83c1067e0d7c45a8b1d13df29bc55e92f5162522d64f789f306d60e2c478889d116a29d45408a7914da12bc2a7949a916b4bdc45a8ac493e72b4454392f516d927be57a8b71172a2e4453e85b1025e0bfc19747ef8fde26ee43c81ba8fdf27bc0e581c9137617cc1af889306fe0dec1478755043627cc16487ef061527ce1af85cb1cbd1f2e43c87cb0be527be43c8081145a292443c85a7097227bc086888911ea252c0de88790be60d8c0dd8383141609aca378b2693df02cc50549bb90f206f24c0c34b130121e64218a2110f217cc42089bb06fe0de41c0898f071a23bc89f8a6326b228124ddc879036620dc43c85f306c626d65278a631422393450249a985920c2a4bcc373152925061ac937e924f0dac1b38ae490f328844ff834510f20dac1c588ef227e209c5194879906e298a3e1d3a50e362aa23cfc62d0c5218843188841163a2e345ca809f15ea0d0489e8b5c8eef17cc1b1879f0f861ddc52747c3963e2c9c26194c48f3f0d7c2bb85a50f3e0f8435b87c3163e130c9248b268f8717cc1af85a50f3e0dec3c289270c46169c2bf857d06c61ddc1c68b0d16862bdc47880e705264fec566479f962e2dd43bbc35f0b960d9c261879f0aee15f42bf85a50b4e1ddc548924913661adc43683e129460e2c1a08af28eef17cc1bd8367161e1ddc5c08b5115fa1e141a0829301ce0e2c43c8ad08f3f130c1b394c514c51dde0e48787061251f23b7c37f14211bd656a89cd163e2a547268b268c2f16a4123460d82a62e4a194c7770ede185a0dfc355060e18320aad13f28fd054e0a989ff0dea06fc52d81550f8607244a0897906521efc5314329839225e41948abb161e1e7c41e8b0c86530d141b2878b065206ba4a0c941131f295417e8a1a9283072c0e489930646503c3df89b50b291f0e52d81bf02a627fc3108015004e18c44a0415594b606fc0a989ff0c42005401386311282296c37a815513fd06fe35d86f50c1a0d544ff8a5b141621140df46f593fe1bd44d48a5a8deb054c4ff8621002a009c31887c30f32051c8a986f514b51f0e4ff815305ee0d144c78a5b140a29541b49311286e06bc4788a390ed21f0a4c7c9ff05ee296c2db89b7058e282c1aa898f116e298a4d4c83b0d760c1c42289a8936b0d941b5863d02d62c3a49fc769127d26a617b85b71436298c1b289bb131d25063cc814722a61bd23e1c89d128116562db834507160ca45c744559382276c4fd88ad1391099656b8a9901be275a0aac3551325054e4d489ff14b61f0c0a988b714aa055417f8a1506aa282c41e81bf949e4db44db415594b626a44ff87c302a622dc2db81550ae20d5450582c7136d) (ReplayFast.packedGroup 6 0xbe4667433b86ea12bc38881348673169c2f8432b868651ea181c21f28810bae10f8d4f119a27ca16fc32b2325099647b890d11de44fc1b585d30b521e9c30b40238d8a008a11ac6710c0907de32986ab0071005600a833a83d3005426e4053802a014a0ebc01503ed073e00a843681e7005407941cd802a075a0b0c01502c1072e00a8302835b00540d64177802a05da09bc015026d043e00a810e820f005408340fb802a03ea066c0150199021e00a808680cf00540334063802a018a02ec01500b9072600a8918807b005401e4039802a00e2015c015005506fe3eb859723bd06de3888908833f0d04a3d415386ea426208ac86d28c9009e36384ad0b524072012c0b5046a4c3a011c5b3048d0076257845a802b009414580150be6296a00ac015004e009458f89cd050e2af449189bc802b009c2f781bb004e17bc2f9884d022a00941bf80270bde17cc00a81cd003a008c40481e9033e054c0cbc7ad10a1054e2d48623071a23c447b899b121a054c4c9912d13d5054e561850b16bd0456a238027804e06f401381b7039e18a42f9884d101218843188025070204544f4809f15ea2e4c58e88510c5a2e3400a801d033e064c5658753126a1eb459e8b0905f2218c1b2888311ea4d945b889770ed24dbc59584c10e721a0404994190a05009e2f98a5b0be6009c42486bb1442054c344863d032e0bac2d781bf17021e344ab41bf8be60bac2bb8347071623bc89f91450d1206fc34781a4837f1f0c4e0419794420d1c2f98689004e18f41c588f11336212435d815306ae180c305862d0c4200540e6801d039e072401186f10612198416686cd03d206442ce8482804f009414385f314b617cc0138809039e18a401283810c4218c40bf8115067e20ec0e68023003a00540f481b31416293c2f98a21140a1b1c4f388f1133615c4409402782a629bc55e8b1f139a4db459240258be6065c012884d0be6065c01281bf004e09940e586f4804b0b7c0df8197004e17cc1328ad505be17cc0e585f3004e065c0df82df04ca273431686290c4218c40128b1f0c5a18a43918b130c16455a132ca5b02a61a244ac8347071623c44cd82eb0aee16cc2d7833904ca4ddc55089e108522b72132c3470d9e099483543398c6218843168629004a1aec3118799061615c4819881304ca1adc0638a4c85d70d1c1c588f11336054c1238b8f0d6e1da45268191018e277c35d86f7257a1e8216fc027037622dc1ad81bc837f0b7c0df81bc85bf009c0cb817f06b60b7c0df85f3109906fe0cb80270be606fc0e581b502fe0d6c42482df90120df48c841cb8d1228820dfc197004e1aec41d81bf03661bd449389b508a9067e0bf835b2321065e1468027804e17cc0cb819f03962a545928ad5067245144a289931625072e2f98027032e067ca2282df15c6072c55642df8be651140138197033e16a43b782eb10420b7c2ea88a508522b6a0cbc0270be6065c0cfc9f5139a27044e4877f11de451451e4197851e009c2f98197033d0bae31e838b11de451489f86391b2a197c546419f8c5a18a43108631157a2b3c0cf8acb107a2b420cbc28f004e17cc0cb8b93163a0d4447e4197907a28440cb8b25155a2e94a22858e832f183431e877f11de451431c925b0c022a6a013c027032e0a3c4e68abd15aa2c74589925b107a2c9a0cbc02715aa009c4e682eb004e2af45378595032e22dc306cb2724b62c4a2cac28f0eb21d3c55e801d0392008c07b887916250bae013818713de26da013c5950be618343448adf159227a404f828f003a008c07b8b5d24b62e541c188b7129a0d84013883905d51a260d981528c1b18340d98b928b2b0a3c3ac874f0be600740e4802301ee1a242ca89f515c62b3c5b4887981c612bc7f19047047a000a2cac5f30d125114147874f0b2a28cc2d485f3288a1744257947b08b60d8c1b38ab725ea21e44ff45958b5217bc4e389c913b60d9c2e882470b2a116c36589e1130627444eb4689a88a005401180a70192065c45b8927071623bc47a913f11121a244e589c913b648bc4fd49cb924e0e2c47b890d132628ca344c9f515c61fbc5b442df8be6270454a8aad151a1dfc47b890d051e17cca228ab31536264c41e88fc833f2adc3008a8a804f20042f99445039e21e40138ae515661dfc10f80df11de067c16f8b0e839717542144027803a072c01381cf0d120bd43df816e8d13256434448fd95be2a9c5ae85df085121e62f99445002a073400e8023036621e440481e9107229242d488fd13261744257894708b6266c1b3895d15a61dcc57048fd95b62bbc5b2836711c71dcc5c7487995ca2e54471877e8cc319842f988fd051e272c4e68b25157a2c9c5898ad510020d441c1837d10f2087c54a8aff05be25144c9883d1639272e1b18323288a0e2c47b890d139606cc45b8b9513f62e944c98b6c939751141b1838b11de451431c837d0d1229044e04689a88a0e2c477876f0d122da456d8b0315362b0c400821f05bd1a26a22838b11ee24344779145030e4e9455689930d122a9a4c9c5a9071d23f62f9838106fe27ec5938ba516da2acc45ac5df01c241aa330c821116a273455e8b1324b62b54145837f0cc122d61b185f3288a0e2c477913f116a264c0d988fc932722d42f9944506c60e2c477936313822a2c546925b153522d62f9944506c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac5c148a590722e1244cc4e702c604e44cb48839066299243cc80709be1e141f0855f1cf11f0e1a394be8f530e4c1ca876f8ba2125a3a9c1a50d9a2dcc2d68b3e8d9b16942d38b368b0f06945258a010d9a16a452e858714ae20cc41f8a6514461bd652884b51469161e0d28a4b0d9a169451d85a7145e16a452e86f50ea6285c28e89b914460694525858705fe29941cf883514a11d4e1af81a51496026c3c98a23143a50c44dc82fd073e294237ac1a503751b360d28a4b07260e5c7f7892d1292513232ac397072a17d432a8945062a0c4c46146bb8b520d1c32a44b5895a12d2349c5a912c223ea32ac397072a104c18d831d20c911661c883950b4e12e422c43c584d62b1a12ac35f0b9609544498051204a0f1432a86d08cf3011c93d44598cf2116232bc39707263fbc8de83a68c7b0e441cb863c834b06945114631888a00e22b4d41b0b6e3f92265c029143906be4cd889d283624fc1de41a5899628a431887cf072e0e5451a8657036615a437a86bb140205e40d28a51107a299442188030bba29740d785b70faa230c3d441a58c62195c2b486f50f9e1aec26f85b9036628040d28a2f0a86179c0c08a3509961b3453280010b421114305883714ba1a4c39fc3b900291a4e34985108ad328d439f87530c1215a23a9c4a9095627b22b4c73f14a21cfc31887cf07220e4c342860b0ad11cfe51a873f107a29944dc839511620a2c509473f895626e232bca07146a195c4dc46f58aa228ea367c79301cd1b3625484b48caf12ac36746318c62211452b465380021682318c9b914a218c4532883b14ad18c63e18a34896b17741c983950d9906be2db81ae88af48e48fd8619001e0eaa0d2c457034a2942251c3ab0c4d069641e86531086128c0d28a65096a23bca328a5c896b200c25a8397072a18c44e144b58b6627da0d2c4a3099612d45988a9716520dac07084a5034912d625184b50dea0dac503865714691bd655a8b6f0d9f0da432b46bb9486153452b46918cf60c9232fc3bf0372003c83d465781c20692329c45714a118c60bd85e11185128e4dc84a30e7e195a251c4cb096a28a222bc4570ca60da42518a3488af197c22b86308d1f1adc344c7690da1115e1c8839508ad197e26586888ca7194c32b865e8d1312cc25d89d289470e4c1ca84a30bba1aec92f465f89960e441ca8a970966197c22b8aae8cbf2a744e187c3106e2ad2329c653137115a688990ff24ca43b2265c76f0ad2132c32f8a23093e1bd42628b450e7e06cc53f465f8ad2132c262849f14460e441ca865f13b21a244fe883713ee115e1a385b308ad1a264ee85dd0d9d197e3b78569098a127c511865f16661cfc0d98a768cbf1dbc51187c30cbe1a2441b81b315111a2651185690996131441b86908cbf288c3e1876f030215a426584c50cbe2d345a988090ea629cc9b68ac1107621e43eb8aed0d1e1dfc01486888d1f16dc0bc8801072e0e5447788f1118622744cd85d728360ef459d81250ed2454c34747d7a3120bfca1f475383661dba32fca230ede15a424f873f11320d1c2d987528ad3197c2b48a068f870dac3e145698cbe15a43eb88a5106e288c0d989bf1512210c44148a5955e22660d98a84910729fc1b587c314ed0ed61da93028faf220c41b88430fad1a461a286910e7e2d4c5a2913d16651f5e51183450fae2992441c56914b91f5e3eb8a5090f32d2c5cd865389761cfa2c3c36b0b0e290a318c63114b90b6e3ba82da8b0f0e5c1c985d9125e4a4a2b4c5870ac615a42a18a231476198452b45878b0e194c4228a2314a20d1c3ebd13d1469194e32985868f87497c48f87488ea70e441ca84bb08af1b1422b92bc8b0f161c3b78657836628022c3c9b90cae161a344cb01085a2b622c3ca231372161c32f8a0714ae29940c0880914764d143b89155134a093c50b8a0d10da1dfc01487528caf161c2b88a65145e20f43448a508ae30eb42b88769275252c435b86571055161e32f8a07036628042db85870bba28d23d3c2fd286d161e51181790b0d06be1b58347065e24fc0d747a18ed2205c35b93a88f331dc4810476f8cbe281a3a4c5dd07260e543838eca8d130e441ca84bb0d11197e32f88370e911cfe1c8839527e216d439f41a587260e542ef91f103491d26532874913711d4e509842d14391d2651a80e124791bde38384b124511bd626589ec8d9f0e4c1ca89dd139e27b434886cd8e361aee38392348d271da42b8465f94ba288c1b4834727be288c1b4865f13711a463488693168a12c44ec4693894a128c4f6469196662d8425d89dc8d1f0d1ca01868f0ee22cdc3628b768d1f2e6c95e8b4a8d131b143a4466187220e5c3b885af20424d1232fd3a51469161e4008397072a04542c346539076299231cc5af0c7118f63b885af09f118e61c88397072a20043b89219118918c641b8a648c5b17ac92b462981c60d9c25785d111ae116c1c7831125622512311c1370361188696582d48c1b23dc486899319fd18162578d0081374e7c0a1829b06ae0c140f282cd00764dfc04d8605035a35f2302c29b060a07946ea802a8be71e14368936f137517c6230889924350cee19d857b1161175619c91bb130116561ca8397111d092e12581888ae3170434983bd024a268c9d186908a071b6401c44dd8e6e269c95f445585fa0bec64a4437994a) (ReplayFast.packedGroup 6 0x217a493d48901e91f7634287dc924b10fc2414923a2624a8a48fd271021924666d38d94921310cc33d93ae910b192c8d146d781be04244428887228a23fc91186d6916f22dc68848fd875a10ca466c6e7018e381a120c99b1002500c1209002918b0d1c1b3838511e22004a5286c7043e4d94120c57f048122de0dd8bbd037a345c2d48cc9116e344c4628c8719f212bc4c9894712a2266c436828918da0cac135838d1a320d9441c8cb51a2a0bfc9a28c9f01363412462c5a90efe23dc486838f19f122de4528c8719f21744265828718d922964148cf891070ecc1ab829b060e4a140b3839b039a211e09b93c690531c2c31447a9a7a6247c917402786a2009a3d0c43f014e4e623a4c43f0935095e6bb82568deb0d34a66433b895e0cea366c7a110291aee14d92548d6b177c38580e90d6a47bc29d40a3a8421b2405a930f0632028c729466186aa077c14d882882e70dac89d9286823b04740b9465786d60d0c89d922e8cab489c8dc895a8c7b0d9c22d417380f205ca2b4c4a10e2251ca293c4ad0e0e51ca265c4ad29810e26477894513320e244aa87d512b90aa614d8305055111661a39207227252fa1e8c5ef05d90e5e09d91de84cb0994a3243958d0a12a489441a5872e15a41e8863d0f7e23342b481a50b5628d42e883950bee254443684cb14450e564668a350ba212b42508459072e23342b4855314a228bc5148067072a297222cc8cd072e116429340838cf6020a2b4c45914ad0e5e51186550cad0e5640081a5119a16ac0bc8397072a41942a1856888b3116431e4657834a0d1446685ab02f20e5c1ca9065063a216222cc7ab08b21aec46686610cae20cc5be46578a8a195a330c45910662e2222cc6bb119a19840d28801119a16ac0bc8397072a116483246bb8d7620cc52e46bb8f561aea2b4c1a506a6200446685ab02f20e5c1ca88c30ad2226c4a28999024a4a8c2fb83bd102e029c24f87690d6e49b235dc1a506a6200446685ab02f20e5c1ca8a430b9e419446185690a86152444d89451332049451492a30bee029c24f94091bfa28ba330c5cf1189195646685d1146918f631e8a6487a30f44466463d944623340d28397072a4c144788639868a50b2041d1d3010601dc4a646338f5e1e9401c4595845e06b22b4c1a502f20e5c1ca856887270d9c8b341a5834a23321c8c5eb010e06c20d2ca0107220e4c0d286331372297429385d3100628ec2d28a2306d620fc52884c30b9a17dc18985948c6729941c88393034a18cc52e445988b228ea2cac595128d0f161af83c525ca198444946339066149a2c3c0bd018600aa25ac64d0c961b420d2c393034a12d44418a5c896b06941c98a5d144620fc37a447fa96211fa0d2c39314ba295c1c88393096a14640d28a17108e288a25aca5707a3152c52141a5834a297452b85530a9628a45218519144618f40dd8a65106a29442e28a23100e05fc2f484df0b420f441c688ef11ee471448684b5076a111c51a8587145d12d64a680d309690ed62e28169010e01741da45878b4e44b229ec94d0c5a01dc050813701ed149e51d854f14ad11662a28a4287270e4c1c88a65144626e451a83470b5220041cb83950ba20e3c4a2894712a2230c4cd886d06364ffc1c485cd0faa294441c8a5687270f442e985a90bee2544436946514450e4622c88cd07260e4225ac7a914690e4ea648a228723161c5218a5d08b22334500839314460e441e8ca35095e26e21c8c3910a3217e44a28951227e21b450b9309146a295c38d883f14a10e462fc8125128e001451d8391072e169427d43c580a2262493d86d08727116446686bb07262c844e784c30bf225148e2874916290e4e35d8a01119a116441081a5096a0e4c1e886388727461c1b588930b96201c2e9880302fe0e441cb83950a7a17d4832894712a2001443683930da21da427c83c487270e441c9847b08d63d142938f3c896b11641b588cd0d76174c4018397072a1b3422c88cd1402146431986550b4e2d1425a8b328d77280422c86bb1199211e984875382aa23ba32ac459119a174c32a863d14ad1b3636690650626216235dca230d76211c29ec5a50a791aee511883f0a32295c4dc8a35142e12bc133453d93c61d4c8c38ac706860dac1c588f7121a17e42578b548a33137c2e286bb0f26376c0a1939f0a7a1462330d3b90da111660d28459149518e644985cb172e1b4222cc8a514ae19842d28a3b0cc2169c517863909be280433085a3114a161c22c8a5d06be201c0bf8a1514ca17a42d086e1888a0052330c5871402229422c8a5d0cc2288a35dc5cb09be1e4c0a1855d0a29198631c8a650d7619542e8883516c20e7c4ee463d85fe285a31cc587148511665218a65137223343308b230b52116447d89a3121a264c58a44598c7220042d485e9101205fc1cb839515ce2c6426f8143273e2c5405385d1071e419422c894706262c444cd86e1267518e631e8925133e489c18986390ba22c52330ca57119a198435dc2fd0f7e2872330c6610d76174445b88f111ee266c486895d0bf21da425c84bf16662d5472b8b28916f0d1ca5f87bf160922962c3888314ca22943d58b1a914b22943d58b88914b229445b48cd834a292a45bc7ab13c9229645b87ab114a16a41a38801072e0e5454f895110da0e2c18d9065118b17445ac48b7834a)) (q (ReplayFast.packedGroup 6 0x28cc4a68e1b13ba278c0088893009e1392519c0f1131e28ca36dc6db22ca1b424c7c17f070608a44c787bf0231290e2fc895110da1bac51a822d0d0e20d4521838d140f1efc21b4687818e461c14383d3129a386c4f28437061627842988fb0845b17bc0dd86eb146a291444c83830b9617a41ad817f140e150ca1389d7149218a437d87b50f76265c0eb86d1045a4cac161868704c2165c22480c113c6090c2a0807707212926646854f1909291644c85e9148a03044f18622940f1bac51a8a3d0706292405380bb01820e440698a0709864bba503c835140e03041c18a4b81760e4406980a725dd29263758a35148b0e0c2e5835b02fe290444942bf8176080c225822d057d290e6638cc318fa3334667891d198929063da87bb132e075c511932a947b22641ad80c7230e039c5088791045a005221bca3d086d28fe51e838c886f10dc6554a3d886e32ec17f8c929477174467f496186b6258251ac5ef2391149e5dc8527178128ce1218892945f41d45db4a29983a1de45fb4a1d943a2eea21bc455086d288e198936894431bb436e80388a1314240154a1d8a9e2f0a50bc44700b9284e0d381ba94231bbc073920d04c128363c380e689fb1dc427e4a0b8986281e25784b91c9128161eb8695086528063ef87eb05a10b0601d82c093ff482c224863293fb0dac1ba8db093c702ec4f149fb8b52169c67949f7997e0be465449eda436011421c462386fe188a375c6eb13d906a61ad817f02c605a40d481a7010e0bbc02a80bb282d27d62fc92eb021927ce47b890d13e30e3c68144e58b96201c1ad817f131e098415286db09ca3ea24f7c0330b410f4e4dc896b07a527b62f7828d1099058626f81610c6627ae1dc94ac8a1301544bf43dd81ce201c8c385c90bd605fc26f935d0a1216842238445010e017401e83dd0c5927a62d285a719d127960b4816300aa27724f1c0c1010d27760b1835b010e053405d819b0b1a482a375c9dd0fbe1baa4f0c0c113bf011444946eb8da21bac36d863283c3078413043d387a605324eec5ef25f1276e01084e71f51274625789d0848702ec12149d99a56153c68749d799fe153c67b49d38542263a4e8c4b919cd1b9636886e5109d273e25784b91c9527361ec8540923b12e42e88765123a4aba4e1c077005526e600d800f02991bde096839710861bdc68948a58bbe26e237bccc90dee270c6198345114a34624c2c4c5125f0eb42b184348e2b22749f246f799922ef44c283970e2a270c4978d19139e13144e6812d072e16f45de80c70dde0a1c2418d5f19f210fc37b49cf99922ef409683970e2a270c4c28d19139627364e6915b19f127366b690051ab5272e1af80e7018e1bbc30592e893930eb491849859a2633245de89c9138634641b5898493932ef41cb89c313923914728915b1ad527264e18bbd072e06cc68c8cf9138231424e3c60b2091270e0968837072d270607085df0e8a1c1c8a0471583660e5e1cb8d108d8708747294397872e0a2c0968397177a1b0c67c833b190d1b0e41a8d1884870304015420b8d061c5410582e883ab1b0c0ea8242937f074c0ea86669377001c14149b986864e121cbc3971a21257610e80d32769233e1b585ab22690e5e689895d19920e5c68c8c6d0686229689e8cf8872f06f40dd8cc912ba2294689812d10660d7c5de880718da0d0c22e8ceb19f226ec47788f7121a2a7c896854302fa512c2be857f02820eb44678c9f13720e0c0bf8cb506ca0a4c446887502a208744a6833d026e38641cb49bb906634541c694bf05fe32d464f83b302cd26e648d8137136f138c1cb491b929a4f1c0d648cf90621e4c28b445d8686130c2d380b30d9226e49af858108ba246c43688cf136d26e61a1894712a2232443689b7848a26d618c826a82cf0d7c403937f060a39bc14d822f02ce005a122c0b30d9209124d3c70b24492576143895c932f1bac36d803884570c140ef829b04564dfa4c4c34102e52616619916719d525860c0830503be0a6c807822b873a3754a00822b027200aa4aecd11114b344c5de8cc9114a321a3b2c5d101c614ee385853a885710ac3b28e7692331b2439a44dd8d0a137244bc61d112d23a635b939691cf0bf4803485f89824692333c85f11d1089e42f8226894b16a42fb91b90999094e12482530679069625280e1123104b668b88b7199204b468c946511de44fc4738cf8825b2ef41a3812d034a31441b4838b11de45149d28cf8834b20f468981a518da4db44ae41a5830220240d98c33034a0d9465a883b085a34543eb8c9e834b06cc61985b7068e0e2c1238b8f11e21adc3b4889d2546506c05381251076345447193bf193d04b65de8c8712c21dfc478889d025a31b49b9895c825b06cc6198cf9025a20f4689412d81c61dfc478899b077a1da499186b7113a506c09292a30152029c47a8977111223bc4688367147e089438584b104de1cdc085866700b64efc64f812d0349260e2f08369296d260633f838a92c331441ea8cf892bb06cc619495982fe0d5c9cf829b067a029c10e893092af13142b193a8927f16bca0148e78bba4a3a3bdc77b130a239a151c80b054524be1b583691ae10ca62b186cc834b0694194400d834a0032141c1a5050504b60d2812c90a7069442948e9834a23a23fdc1a50ff5239e0d288e690ab069442a485f834a) (q (ReplayFast.packedGroup 6 0x1126509844909421f0c48c89970ba21a1c4a8886d0f7e292422e8a3304d529265278bb0932f2ee422e8cfc9233128422485a7198a1744343894711fe33345d986c927251f0e25084490b4e1f0c1958bc708ba349a3e1c4a1089233142e88687129625dc6698ccd0e0e2462250c44900ea4cfc2d38c7118d244b44a2894712a244fc8e2899b10da128463b87bf18c2318c505838d18ea0bf44198c7289431c1c16284a11c3e31821dbccc517660edc668444980ea295c224883510721f0c2e88bb9132e3312224ca570b4e296c52c8343089217441958a49197d296652c8a5b94ae169c6558cd306e24d2a52bd33f0b4e386c3df80d314ae296422485d10d0e252c444832b271e2f1a52cc0750b4e52ac63b4a57a67e386c06987bf00ea2ecc6698c63067202cc9764a55998a31a467e80a3185d294ea3b912c94930d9422d49e38686508418c8a488f87169c2fb89e312a221b43e184a5068634a4a5f8cbc8f8731d463987c318c12946638930f186d21be02e889285670acc449485390a621ba527c36504d5009e3858026949b0464015482399760a4c65240a58ba602944114a4b8d6a340a524d30f016a50ba322c4c30c8a142a522c711094e04d2521cc730a9e31aa520c4cd18d128fe36286c918e928f636286c91b0128e663f8553191928de6a38d370e22354a4b2c5d10d0d242e25b84b9178101fe047807e88ab1154655422b86b608aa091c183024515a62d385688d0f169c4b2414f8b9e053a2c6c5970b191286250890a897b1a1c25e4a2386aa288a1d3c545074d132e2e884ca944b0eb4512466d868219b2284c3690a11187e03a86f68aab10642aa432186860c820a7c5a5029d16362c6861e866b0d3c19a4a3586ce0dac1b48d6294670d9465c4a298b520d1c2094a13897228ba505c6c5280527b69cf8c4293d7254443689e093cb1b1430b42d585aa1adc9b549e3998633442528c6293c30d9c13549df85fa4aa489c8343200d27761a18baa93b7323417e8c7a932f3404673893518d111261958d028467112411941ef839a224a025c1ef009e012c449498f8086277a4bccbed01d2304a345c68b1ba203846b0490b8ba2494a440c70719051ff640487fc905f137c43d882f012521ee02380450a2520be036807124ad1fce3dc803883fb31040708c8280ff0f640fe807e82cb059451b478f81be1e3a3cfc4f51f351e6e510860e8f1f03846e9476f8306483a39dc06b21411bae06f80e318991b6e6458c911882320c4e08c808d17038c06f8d6e8cdb0d341a58d3c8cb710442028fb48c8333148ad8c468c1f0d548bd45e985a2382406845758b164dea2afc67b0ce210ea296c13d23bd0b0e41682c28a531e544f5450986d60d946b244e586ca31ea1eec4c30f3d0f4e2e381d6878b1dc45c742c3941e0052160c4ad17e90a0606982810c590afe47889d485030f1c3b742699cae196c91d41618abe1ebc0b04235877603142404203845228e20cccbf3033106a61a383451aad06665148c16832b0d1c1a28bd08233060c6eb407580ea511a075c509017e00aa05dc809045225e205bc369211501d614685ef037617bc37580750f56080c05b851910a102de3dd87b50f7e0d6c2f4817f1012137c2e285a126ba17bc0d48851086e0c2c4a683dd105a265c27284cf0da21e3c05d9303105e105c2f784cf145e02da05dc4bd046a02de8d58bc080eb0a342f781bb016e080c37585e910120d6c0bf85ef046e0e0c4a682810232133c03a857507d203ac05d80c10332214412a87bf0f6a1eec294852d132e1684368844b22ca4cac0fa82bf05864ec4517879b027f40bc5d94119a30e214451e828707a501d637585ef016e0a043dd87b5040628742f4880902fe133c07580bb0182066408c8255105a265c36880750056226436d89da80eb25349d8807700ea10d425e87f321da43fc85b9113222a51447e4914f0c8219b4485868a823317bc140885081d717bc37580b7050225341c1835b02fe27740ca88511482263c1e940b7851a17bc0dd853113c205a40b589e302c61bac1c18203050228741ad817f0bde147405b853f0f6a1eec075813f00aa0b04130899710a103ae1ad817f023205344f6932b002a12d442840b7833a061c2f78237097a13443078ff114263f24428802f2086015c1e2809721da02dc43d8fff110203ac1318d2f216e09a488b873b21fe0fc482849e193c6277614085ef112621423cdc0031f5e431c3cd90be8d0f130c25f8e3c8407080c140c7ab0dd508b67e58fcf0e5a3f32101c5ef03761bac51a8383045a0f740bf88090bd2172c26f85a10a324d7441a835b0bde133c50586870a861efc21b830b13ba02ec4f181910502080c1c8853d0c5a144c30f905b12d6106485182631f5e46ac8698ccd1972328c5fc82e093bb05fc40485e90b96137c2d0851926ba224c09d81a90a791a1e3758a35106a08b41ee8a0b0bde133c1c1935d14960f740bf88090bd2172c26f85a10a324d741ad889309ca386c21b830b1fda4344816855d01fe36fc7d744e58706028422587bf02324caa116c5ef03760a1c27289d7095e509c3758a35045a1b6c343894d1c36278c4f2830b1a5e224c4f0804f043612d400a468781a60f4c44980a7021222243df88f5147d13963758383146a08b436d88350b9617a4404817f0d0e282c4ed8a430452) (ReplayFast.packedGroup 6 0x1b245d980b301b230a42da836f261d03660518bb3198606cc41b8c4719a6270466240a3908220dc05182510366098c1368c771a56316c5e386c90686279c1b484bb016623c447a93f9119223fc4448977048a0f9c084810d0e721cd411080d9041509b60d9826d187e4014626426d84da2eac8ad8c6884db0dac135825fa6c623ba051c837014609466338cf5200a339a051c0a314aa090e89e9005068a3082051cc77014630f203fc287032e01fc6458cef106e349c5e087a919f901fe0cb8841050e065c03f8c8104862edc41b8cf52822293a121ccc3185a0d1441b838919e901fe143819704a201fc6698c7d17661ea4662407f873a246403f8a4902a61ea40d98c4c82a706cc620407f873a24640ce807f28221b6a03fc5e106d60d745e18bad0e124b0c3938173278626ac4d782f705fe0bf41888151000a234c5d78bb104da054c0ef825f053607c406982cf17760b3417a8769103216b40928139065a45fc13086f7048601fc25984dd176924666488a4b14650e761ce889f12b244f43d4891892b32ee41c98c2e92330d145d349058c16434a320c6411765227e6698c3d07262f1a408c3ab0022003c01947cda1de444c2038fca896712cc25d8bb48f1308a41bc89d28daf13bc4408c9088e352143e984708b2b331c0978c948ab332c466282fd19fd0e7663e8c9106d60e72277c70b0e12340a227c9db18f90e7663e8bad22ce308a128c837032d02d6128839c816302d405980b1184102d65d380b517550dbe44f8905272233120cbc7891012065c6798d2519a2347c1b7883b1a522f142278c5909de31d451f89e30ab113be2778c8f072615660d98c3a89df06040d9842d1876329c9f882ff279d113e6928bc519e60da42278c7501664fe4680444f978a33cc692883b1a522024680836922ce30ec0bf86b50bbe03846478559085a0bfc653436f99a2349465e836519e62f148b38c3b14b62f146798cbd06de31d40598e2f1a010dbe1438cf3191e1ad46804275a74a34020cbc78906de09d468d8ced032e16cc36287cd196d09d61b782750f110036088800c87bf0d9c1ef437d8ee60bfc1264275889e33bc5db86d706fa32043bf88ef11e2451413a8c4b102220ec67881b3185a165448c427584ea1efc675437d889e1b5c41d8cf106fa33bc5db880909de319c9b68c2d149e0da44f394a5280e23c42d78c991192256467444ef907633c440484ef189606040d9842d185a24663eb8c9889df0d1c1b484ee8daf113c6778bb70dae312c4088bb70dae312c1a38caf06ca0e2c478899b113a20ec67881b3185a16dc0c5818d26460ef43eb8125014e1adc3b493bf19312046633936d036630b236bc347195e0d94277c919071502ee0bf835b0175113e40484ef178224d4638844f19720df441d8d230dae31544c18181036610b461b8ca31afe4fc236bc93518e216cc1a3836911d6328c14d86d722e2322c1c98429171e0f1461b85db0ed234240a191531a251b5e0bf86d6889f113c4088c549307322c1c98913836630da408c36503661b5e8b38c36889f113c41d8d22889f0d942d9834705fa52fca1b896f11de34243b48773228a328c2cf8d1322a6113c0a18c3689df0d1c95e89a3134a2284436877f09de1b5c1438c41175a4fc40d98c228daf0d1c95e89a311421b5c5d48bab261e06cc5d346d7868e4af44d188a127e224d46108667836630fa277c6c50b660da4123436f8f12332c6618ccd0cce333466186c50b662ecc25d83b718c60dbc0d9883b188e333c1438c7d0dae029c3df812d04ea229c4cd915f102232543b8939f198d0ede1db8cc286df061c8f18ccd176632ac1b784ef228a366466244ef82f612ec36285b31002244c4cc915f1022325466285df08824e949c89269114e029c447939f09de331a3c4c789130634846698cf51a4e34b40118369146706cc62d49838f12260c5198d1f14b2296e0d98c5894b32f1452bd15b1a0128ce4c18789030e28cc66591e31766456c6624a339466260a527c1b3189529260d98ba893071e2468d8983036631524c1cd25130633323c4ca4919ea30f46938d2d0f122f1a524ca49149e33cc6688c3b06d6459c5e24a4f9466199c6614a33868e28cc1c44a4999de333461b836b22ce2f02519c6c50b660dac1234997a2ce30ea333cbb30f1230a21e6c769277d0f2e1e583cd0ccd165614d81df06aa165235dc3590f26265a12ecddb0f261ab4167825d23d90c1e18386ba833707340cd4a13835a188a4cbc305250924461aa937e8183004400780c103dd1f0e14d83051b410926124839c8b2b266c44e940483db0a6c1bd818106aa4cac0f644498b2a4dfa18fc29b060a07940d6935685670c7c15941ed860e07b406640658892330c0328bb70f8615ec2d585a513f630b46748833106a14646788cef1932130c17f839f071a150c47791c511ba1efc65789971896339c48881510501265e2248cc300ca2edc3e189fb0b5630b42d28ce9106633c428c8c9905fe0e3448cc8ef228a4f6c67347c38892330c03a8c6706862edc03287c319de339c2e885cd06ca1efc65747c38892330c03a8c6706862edc03287ab0f7e20d46788caf19e652fc47b890d1326339a1c4d13d19cd01962248cf500ea319c0328cc282ab0d1c1b585d302aa0e22343c5a929490a06140894c8943319c5db92f31859)))) (q (q (ReplayFast.packedGroup 6 0x5760ae835706ce06042f780650bd6172419a88010b520d1c3bf8617117e23bc47888f70d6e1da4464890d071e0f744eb89550bf2160c24f84e5078a396c10f8d9689cb17241ab81811cd6367410fc8090706087c43a8291067a1c6424180a7032218821eec4df10624e7c91d800126750cd60ae8367066a340463a83dd1a190cfe1a1833e87bb0d0c25785d1067f169422d433580ca17ac0c085ef09be20c49cf923b00020cdc99d84450f061e5401c87bb1a5905761b3833b066a187c0ae937707b905764fd850b02ba34a219ac33b06ce17bc19f88b7066a13941ee433593f6142c679833518e9142e22f8155139d13961b3809b09ca16a41a3877f08be5324478849f0a8605f44cd86cc89cb34a463a89df19790cfe19d8065067e0f764eb94c91a010cfe2f5833b06ce06042f784df1062026c9cf923b00024cec3b488bf1cd238344ef8d9e866b12e41954173a486282a08ac11509ca05cc63c83350c3e28340f685cf190231ec9af8945227e4d0c4198c90866b31744198343192244f4641417389ca04543958173066a2ebc5068bb71216169c5188833178d0cd6272883309ca05cc1ae8115066a32a454783dd0b4a1adc1f08c9c866b20a4681872b0bde2a3c1ee85a30d6e0f7a0b9c4e5022a20cc19a8bc71756174c1a18172866b0cd419f8ca8866b1e1c28583350ea7173c37b433586b20cd435b8ddb07821b446a18a8f113e33d219ac36707ba31dc1a1821f06660cd42e680a7187a16949cf8d0e8a171e1c1ac882900ca20cc1e086b707ba340a272c1150bde13945d68baf178a0d9c2d4877f294a279447b8bab176e243430f83a726f22eea272c1150986142c647826519221d4c62e861f0f5a139422f475384ca32442d494a5137a0d942e78c7b0f7e1bda285c3671052130c28587530c3d1ea63c6814310c11d4e22f8d008a1720a4634882913c223c44cd850b1a011bfe1a18c74867f130c2e98a8f249205cc2d286b7067e0d0c1f08d7a822b045437f8ca3191634943a98cef1216169c41994ab1a4d1d4e506883318e2349c32b8cfc8dff20fc5e28c8f107234b419d8d00883716ac50d411588360d1c2d4880f0bde04545e08c8b0f661dfc1b388b708be23c447b85cf093e242c25f899b121a21646778cdf074e150c3668d08822b203c2f788390dfe31e45d68c910f6622dc3a9811512a11d4e2e985a906724d442fb83a71902150c2a4849f190a31fc04d857118451bfe37f87528f474d6c4a847538bde203c3d988b7107252e45e346ff86ce1dfc47788f111ee44fc4cd890d10720d1c2d4880f0bde1ecc45b85cf074e117c2fa849f097e12e42a1947f1a1e33943668cf48837106c5e08c8b0efe23dc48685a9071e33f220dc839083631ec5d88cbf067632c220dc8390dfe1d4c1b2834708351d4e5d685a9071e320a393c3470ea61e2a37fc6ff0ea61dfa37fc5a9178e27cc3bf46f3871e326a375c293069223c437588d926611bae40088ef11e221d44cd939a8db716dca5246cb8d6e1e8a318c48124420ee431845b58cb616d2344c7e710a10d861b0833c8cb71a2432d87cc8d130ffc205840d1f71199e7e5945107f23efa2dad4911f9116b602883aa822f045c8204147801e051a2c7c0d3035a253227ec3590dfd0b962d8829b20aa0b3c092876905c913769e086f287a7171c17983d3290112ee2f58878807b111401e44b38f26395a1efd4a3109d0f4e3c88302873b15343ee43938d6e1aa21c4c48109060eec1b7c44700550cb637481d6860720b420f810685e71b64374810685d71a2415c42db8dd20f4a025c35f0b964aac02542b38882065a120c34705f209048ba426d85fe401a0e3c4d70a8e0b6a0e2c1c5038e21d20fec6eb03f909461a983511841088626b84fc8417135c45c9226836f175c0d2d345236e4a6a0cbc5d725ad01fe1a982f2804b01fc146802482a706cc61e40d987aa2ee2012c07f0516065c03f802518ce330c640883d0441009641e802518fa3174648836b01b2508461140d9975a02cc6488c83034a054a012c83d004a334c5d98c6306063312012c83d01b200941058c771756180433340d981b20d9c0db8843132d06de4218bc481b306cc41e80d918ee30fc5d5930d115621a49e98c6881b320f406c8343108634b42c78c5881b320f45e38ba9036e2ee2012c0d90d9600945d382eb185d091617e888a844333d432b8ce6832f065c145807e832f065c676807f191220e46908bbf0f5233ea105c5b307bd065e6658ced00fe2efc0cb820b1a3e24d495a420b9996347403f8bbf013e328441a8d21261223bc89f9327251d065e6658d1d19da2efc04f8ca105fe0d046448367070a23c44cd819727ee347a0cbcccb1a3a01fc5df809f19420d04644836705fe0e1447788351a9501fe03f8d1b032e332c5df809f19420d041058833104a3482105c07f19962efc04f8ca10682065c0de835f1a3633b40dd8807109e347497082ff041631bc67d8221050e3222110c2ff071a23d44bb888911e2236447788d1068212ec1b3870b24c2507c07193950e6a1a140538271236a0aca105c38d11e223242f684bb016609144ae888a81471c24440407f832e01fc41b80a3199a349c1b58c7119de082ca108c368417028c69380a318e233bc0d98c55178202cc0d28cfc81b330841c98baa81470a3c0518cc318c6) (ReplayFast.packedGroup 6 0x21441ac842506fe06f40318205041a0854109811d0f26376c39e8831259e0cc423a411d8bde06f44a680830bda171c1ac837f030215bca25832d067a09e408e948112860b2a08ec5c705921d84449846908ca1462031c3d3129a1df400985ef084a018c3c98ddb0e7a368400b83311b49018e4a683d30bda0dfc2f7856f2896018c08e832c80c7253404183d30bda171c1ac837f03023974904833d04f2018ca4082d1059e0e6c8d6821105974aec2d0841508c61462031c5c70ec2018c33882cd235a0b2c10d42cd86b2224c166846908ca083c28cc439290a12f485b904321fe24dc88b432d8b8e0cc414f829d050a111438e832d02ed142e44e92f724aa31d227ec4df030217043fe84450e7d13ae2ae923b089e04f401544e5845e25fa26cc2a7018217bc37b8065088206f2227c4df1b0d11061bf8899076604dc9e3839082e712dc0b943dfa73e050c9e641fd83fa47d21eec5f526ea404c9af8cf0879f18145e241a39a1a34243438c6a81d333346318cd12982130c5d9400d801a068a06fc0e901be305219fc5a90b4a343202fc3a12361003602f800d03150216042940e81834cfc013c027018231f219ac6250a450a963b382a4804f03040138c9482bb130c0ae43338d6e183a18ac3c9126616142904313a5464c8c05388e8856731ac9b68d08843f30843228c36835712bc071849a80ab294467740278356030401385ef037a087c1598851066a01545d98cc5199a333c661891d198d0c3e069839085670a3c10fc5ef037a087c662828d17660acc25785f912962224187939f014e1fba187c4af0bf2251c4cd883520fa0c3a10fc181101217b42f781bd106a22dc10f80650c3e0c54662883520fa174418943158bda20240c083dd066e1e5437043138bea251c4cd830f99a2331c6318a2b199d0ace2a58cce843f01941ab8543284e050c91d858d066d009e0d580c1061220e441985ef037a3314159802712c21ea4697907d0a3a17bc1cc81df176617bc10f80810d12086a013c839198a20cc6688c63004e3332159c8390c3e0a3a13ecc011c42388c4de8d8284572904673421f895e038c1e7889483db07b4100d343195506ae06081ab17660cec66941ab8182331209cc7cf0ab104561a1942a8183030463c811501822eb208ac0c1022a080409c861f191a152c03a85ef035620d40de8335043e01542b79241099e32046e489451ece3d8c64182b3190906ae09c85ef288e1b943c981ab051a01520d5cc811b92324425c94aa8273323409c85ed06b2201c0c0883518ba511c1a185cb043e320c64585d108ba32041158c850b4a153c13d85cd073e251c18c82f7089e232414d87bf26fe1edc27e87190da216843b081ab09d508ae28c809b0dee113ca4b421f898608aa09cc1391846087c62e422b895e373a10fcc83192212bc4fc832b18f616943e18c84827304e462e4201818204546469447191e0d1c2d48c83095e174422d865506ca321404d8c7a8273233c64840c1818204e45d7415d895e37d209cc0c10272057441a8c9b1052328a0e0c5eb06be201c0c08337142a1b820aecc9b067632a209cc0c1175e030409c895110da1dfc65341398182329c2d486f2818303040ae8115027201d437b85cf0bde511c1468055176e121c5dc85a70882259431e8945062a0c4c0cb8335177504e61b394470382080437b85cf027216945dd8ddb273e1adc05383331755080628c82010b4a2eea100c367027217445dc41dd8cae306a0e0ca1d0a323c3209cc9dd10b1030610f8075046e057440381150bde511c1468055099e121c19a856f289609542fc90ed12a224340ef822b10da000c4ea838d038219240ee830f0ab222bc31488290e1a1c3c42a8d091a461dac26c875c80ab03042e58359100e060437780e7018e461c9bb83df0f021e44970813914460b24165822b04022844697867104fa015219acddb04b64e7a122c043242d087e08a815d288e0d9c10f811502ba511c1228335067e13942d28d09105233da272c33f02ba0454a238245066a0d9c27984e51052275c63489eb0bf113966388d0919fa0d0c2a7895e867f057408a9447048a0cd441a833f0b4a33dc19d8d0e867f0cfc634833b18ed0cfe4f088f7121a0e3c4eb93511a050cd61ac87931bb6146404d939f28621adc37b80a7066614aca4b82fd18c10916122833f13c223dc48683350b4a3964414833b1ce220d4739433f9b3a20a419d8dad106a36ba19ac38f13ae2a7c9a88e67106a39aa122c3590f26376c9cf94310d6e029c1998d9d105236b210fc0650dee173c122821f13d2019437b854b0b9e4dd442c8945068644fc94988e518ed087e6ed809b273e1adc053833318ce087c630424598e633c41a185a70ffd057608a815d288e0cd403a812d0b9e0d9c5e18bc500ea3c34122433597ce2f0c5e283670b5205540c085ef071622fc1e28bc711ee1da42f6890d26ea1bdc03283dd177509160aa8a29178e0bf44b08bb082bb0454a23815d0c3e173c03a8367048a16a41a3845f0b9a216425784b92026152ca25817d119a392a122cd0110520a34692421f897252620aec3670bde057445b85cf043e16a41a3845f0c2e22fc42c849f095e12e435b87690a86152ca25817d2752392a10fc5cf06ce087c6808c751a1a12bc19f421f81364e7c0538d291a0232f425780e30489)) (q (ReplayFast.packedGroup 6 0x34a462c80b711de45145e28cd106d209d2231c01718be329c65184cb19350a861508a1288832f042658bb883571c2c3f781ab0e6a029c21f86b7272e1682215c70b0e91104e2098bae884b104c25783cf0d2633fa209cbc50d262f0a04ac09505bd0f9e00b8bae87bf4514a5940b380ca331466194630166169c93b84851129037e06f8bee87bb4e6496f856729610f4e5f7943b18290f160978cf6822b074408a43b785fe0e321d9c3d51a050e8e2d38d23066232321cdcca304ca329a1c9c26519710e26663836d84f23342198c4b70c790cb66408c8b0dea323a193c3410c790c7e6438c8f0d26323218bcc8718fa324445e8c8c82e732146438c8b191e15142e7817285b727f46e1836d1bfd05662a28158842316dc10841738b6605ca0d5c5d103550b460328cc8853b17041c442218b5e088204ac09505390b3e3b98316859b121c01242538a86196a01dc03b04a509b61a0826c859727a401242c983061e22101c18104050b064fd8024854b048415242bd88da17c2159c02f13750aae2d783c4853b0cc4215414f855a0aac0a740fd8b4a173c07e893a83ff0b7c0ff40db897217e44a58977128e23fc46480b30d920f9c97789f503aa509402b83a481ab035406d828282571dd426d812b254909fe3ba83a284f709ec71342778ba609da13dce3104f3206c1d3427786d6104a11cc3650471099e3b482ad07261b42102ce29040a361212ec3751489096e253826684770c64354423985fe0d041498875043a096c37d87350e6e08ec11c87d12565096e1c0828503e20b82106cbe1041a301a12bc5c10a2a145c27183bb0c4508c64158481103252c20aec15d046108ae3ba822a814b12b438380a484630b045f8422b85f64e8202fc6b7014e017a10fc29b26ad08461a9889d1336372c0c5420d980a132c60042059c4e132c70e41f38a120e2a0acc5a5074e135c0ac4017802e4cfa0f3cceb1a2e133463641a3a86a3532096c4cb1a0503a62e7806507b902c6271852c8137186430d82da80c717ec38f401780c6005c15380c10162026c30f85cf0512121c2f780e905ee06f42e2939f014e096ca5189fb0bee251c4a888ff10da0e346618ccd198a3344362890681d3018c05880170f1a0f7ca23409b802e02c42f79378802f083400b4055a90a11c43e987f50fc5005e0d1801700ca121c4fd812d0b9e17dc4a3899b0136015410f409b802e121c0d189fb00ca04b42e785f712a221b44a2913f00c602c43c6939f013603a4504884b09a6253413c832b04b9005e0d1806301621e3415380c10bde511c1ab814307660c2423a801705a60cc410782111b4a079c42641a38162018c4198ddb0f1a0a9c060837f06120b5c0d18611288e47ac9cf81431b56421c16983311c75068e058806306121e346ed86b706b220cc50a86d90266033437b944702861fdc16985f3097a07442a1829d0bf104ce2e18181097502c60d180650ea6018c15380c1040a02c441c8289107e09e437b89fb04ae0cac1db40b1854e030414381a3040a04cc03287530302511c058835713f603a42fb822b128e25441a380ed133621b41c5881706ca09e4807827e8163068c0328753040a04cca2386f700c6201c1ac878726fe1b4441986b7056616942a282bd04f501564fd85f7128e23fc44e84a100aa02c451f927682670a9c06081a300ca1d4c102828b054e030413b8231045e08a40d1806500c60dfc18486f703e627ec2fb894712a2266c099886d063e03a41158347102e0e2c1b2827f995e28f465c422b99e634945e2845d18e907ce19383310f0e07cc8f682ce82670a9c0608229064e0cc4115813284f309e463b41f386620604a5186d10b1207cc0d8427999ea1294696425798ea318ca5c8c7684ab0fdc88441a3841a068a00bc39b108e005a0f7c58b24d50736a508cc48347018c15380c10bde068c3d681bd11061e1c42641a3854e030414382a7018217bc0de84410dee173c1ab80630f9e0dfc18482c90bda20cc12b81b1278e054404181ef04f215b426884bd04aa434487f85f901d2251449481cd03f642dc42e917d06ca068a0e6c3b306ae073213cc6a30fd210e41d787ed270603ea0f3c37f030209e413f8d770436079c0bb42c980c60a9c06085ef037a110437b85c9109a528c35b84f3056616941d382bd928a254489f886d04020974135832b06ca32fa159cd09198e343c94c8cf6853b25144a38951227e2324436820104ba26d4354425d98c24d0c63b42018402334a12bc3b306ae03bc07881cd839a07d450042558a8a152466c413382662e9c92a8bc48267142c099422b8a3a1514a2f8c3105662eea10fc22b1a01018e031820d854e0a2c060420593a228ba0f7c20f04264faa0f2c6950d3a00e20b3cd291a4653346784133843e30ea031c4d90a3a0a9c060837f030217bc2128063050e214442783590bda06f42e5813301de09dc18f833d255a095c22586111bb60a72099c5ef0a3a0d640de828706fe06044a68133060a282444982bd0592397426e86d08267253428e816714124e7c28e877d141207bc03d84870bde15bca258255099e434409990fe82cf0a6c0f2816682671474504855911260f248d68435026507ce1ac825d0bd104762f7884e80c717bc21284d90a3a0a9c060837f030221441ac806301de03c413b81f3076606f2031c5ef109e) (q (ReplayFast.packedGroup 6 0x36c03c85a90682015c4de85cd06ca1eb463040db80f2013c2208baa80f3015c03a8079267e013c00280571066349406d8c7508ba33cc2e48383068205fc15388090b9e1f7c3d68cbd05260d9417c86bf0b9a0e7c477857d0afe150c2a4887519c608741d6936f0a220a940c9833c81b7015c03a805710660cfc00284c30682173c22d83650f5a32f203ac7ab0ded013e02b8839009e187c2e78057106600141a085ef01fa16a403a80c709e6036a03ac61f0b52173c1a082cd00e903f603c8057106600146928d01105203a61438c8e80eb18f4143832c809f015c41c933f0c3e173c03a827901fa015c00280e90b520d041538d09098618f40278c8481fb33a437a8d0881d3187c13c8bba80eb015c41c82a7267e01d402b8833000a187c2e780e906820cfc279863d009e323a074c3411c9e34946798331050e05ca03cc05710662f12002c0570f56015c41c8ccd0dee173c0028079050e03a407dc9bd18c503a602b883319a101e6002805710661cac143820c800b015c41986f70b9e1cac002827d041a12bc66894c118c5001602b88330dee173c074872b000a17bc0638079098633442d4834d01b717dc8e889470d6e266c9cc8815088a1da41ee83b901f501e639585cf0bde301c5f48c010b520d3438584ad225a47444a289470d6e47144cd9399102a10fc3b4849507ba0f2403c40058dee015c41985ef0732001441c827a800b015c99f88330b9e036c2f682a70e5603a400280fd009f0e0c404835b230e031c114876f029a013c13086ed0dba03ea002c72b000a03f61b68204800b173c07485c9098641f42fa894b12ee22244a291c502fe0a9c4049187018e0494002834d04f2474470e8dbd0d6e038c0d5870b09360af44924005898641f42e785f5129625dc4448947000a25148e288091c52388c6e084d709f60e840d540e999861bd466840db980e09e460140b78282246c05980ef01e221ba02bd44701d24cfc2f68057016e0a9c1af8835199e2f0c691834101b6050450a81c119fe20a464680fd073e0e342a1817d11de26dc46e8623026e054448d882319760d9417140fd860610da074d44700ae02dc41a8ccf1786342c69183410b4a036c0748c7300be1bdc51d8ccf0b9a0d943df8cba80bf169426183410b9e15141d384d70b9a0e7c4a3831906360c740a788c9000a099c44786a9047e13e421f805e81d3348c5e184c3199e187c14385cf064e323206dcd23199e2f0c0328cf10dee11742e78c73050e0e8a02bc057288d02ce05380bd0b1e042203cc3ad17fd015e99f80b7106a02cc02b82ff00f20704279949f0ded01e603282cd292e1bda02bd33f016e20d41af80b30b8613b41538bb3199a130c0748c6301b6070450a8cc50ea61bdc2a59241128a252c8e28929111225dc07e8c7d00ae0c0c22a4057816e4cfc05985c3176620d466684ed01d2318c06d8cc503821d4c37b854b098649044a291c51252252c444897701fa31f42f68141054e012c2f780570256064409d8623026e4f1c48d805d06164d8403c88f91f6210c410d412b86be28540e08893105a029c20f8109020e020c18590590926417202bc0b7267e02cc2e18835199a13b406d8cc503821d4c2a584c3248225148e28929129622244bb80fd18fa2524433894711920d7c50a82a7024a224c41680a7083e04240ea89f5020e015c185839d0fb633041d282b1075a427207ec4c30bda060440481ab03ce0eb466040db85a2330c2a580da81d302dc99f8bb3106a333426180b30b8617b40c088090c3e49044a2894b238a22244bb80e901ce0a1c8c38cc50a1e06ac63e40e9816e330c5d98835199a130c30f9241128a4714662876501ab0a1c63e40b3a88e02dc41a84f301660bfc05b883501aa33f468485d128ee256a06ac0b7106a02cc17f949f0c3e035437b838d11de23c447a88f7238a232446c8977121a17e42a78a1d1486275c2e8838f0af615f42bf87bf196608e417080d30d62222c24b802f204d03561c688f7121a17e42a78a1d13ae34244148c84816702cc99f80b7106a0e0c1538bb3284e331c6668775098617e44a3894b11b2222466280d50dee187c63183490f7e32ac21b8293056e049444980a7018602f4187810881ab20d466684c30bf22524433894b12ee22244a291c50eea172c2f681811012056407e822b0742049465581ab112631f405380c30212034c48d40b3816e20d403282cd0dee527c05b883500ca1bdc16580e9129622244a3800528960b345d98cc3198e333407e827f026204ac0928893014e03541438c630d9202ca06aca1f176631f49a080d513e9059e2c38e06816f02dca238275069a16a415380750c3e104c2e7869304f2333c685933f050233c40b384b9051217dc3d1831e850317b49ae8ccf230e04ec1408c8d01760bbc311428186ce173442c8d23119a05f213ac0b704ea323c6948cd105fe2f1430f854b073e0a246924275816e33446948367211623dc486861f084a49020f3c0e3062902de05b81e7178631cc13a8c8d19fe132c1458d2284eb333c30689e083cf02dc96489a510da0edc05b92c9134624345d98993198902de05b8cd11a520bfca23838d11de23c447b91c51336243413a806505824dd40f34275978a17b40bf8809079e340492085f9071e1bdc2a185530af60cfc1408ce3066e111c1da40b799a2) (ReplayFast.packedGroup 6 0x1464441cd800a341a0e0c005199506fe0028ca083570014523419f800a32da0c9c0051a4105f60028d1a82e7001461a415d800a347a0acc0051a3905560028cdc829f00145df414d800a33ea0a0c34f118d04ee2b18516826b03bc0d64133835a462a098d0ff1f424242096c9030a8104ae405880d007100960028024823b19c421340fd872a4f5413640fb8b6a094c07d87cd080643da07dc40f28e103b62d794a4814b0d9405240df900202de2d7820a814b0d341c388910afe1baa04fc547203e0882034c005013d019e1f4808880bf175c38580e30962269c29d873504de1cdc112849d0e0a18dc36980690aae49f202bc72522ad009e8028c2e800b0014a23401d81de4f1a00bd23b11be395a002c0a500ae017c00e8005002e009c17c80df0e4e3492013c3931979001602f8057004e174c033801d199a009c30f805f0ba6001426180b70b5217dc4a2913f040102de02b8cd0803b015c02f801d016e005a06fc05f0682015c89e82651a01005e00b839a816f13cc00e805700be02dc0768d24816f0d0402f8057227a03b4680401d804e017c2e98057003a019a059ca5718b1019e66880fb1999007600b8c9500ce461c06380270c3e00741bc805700be174c2f780b719a233340dd935d02760d34261813723a24f1c35b81ad0b264e62033c05700be174c00b82c1059a17dc4a3899b0166067c6538ca312da326202bc017003a0a1c02f806706d6174c33f826b00ae0e2a060c28918e5019e03380a585160072033cccd003a009c059828706be017c00b817f0986029499f837f00ce32546558c6306e20d2406f86f70266331c2d280c10269037e00b8c9519560a4c1b888071006001410089ab13624d2c486857f0b4a0f8c2fc885b198e33042a1821d0f0a0eb40a040a58166019c06f85a5014a1ecc37b40df86be04ac66340a580ce0d7c02f80a507c21adc0e640a58a3a17bc1cc805f014a3312060c707198902ce666802700be330c66280c10671019e002811c80bf007400280fd000a017c69680670c3e04b463b4067804e001402f8d2d003a173c4de80da80bf037c00280171952009c059805f107e34ac68182ff095e0e34a4b88f70dee24342fc89d900ce521a02fc005004e037c059801719520d7c1e88c5b0bde017c37b8131197e1afc47b890d109e04cc68785a513e104c6013805f0dee001469380b3003a037c1e88c5b002e32a470d80f101de1ecc0028d2b05fe0e7c4ec948700ba48ea02fc027000a349c261801d01be0a1c63b80b3002e32a41a4835f100e0f4462d837f02fe173ca4f805f1a56343c3c28131197e27dc1b286bf05260e7c3e588ef0a8615242be857f19ca21d41d6821d02834e74a56413181be0d7c00280271a4e130c00e828718ee02cc00b8ca9293e34ac02f8d0f02570f8436c8a150199037e0028cd3000a007406f80fd8516349a06fc00519ea009c00e845d01b70a1c63b40c1928a44fc8ca40b7802e0e2464a40578682317a013c027178a16a40028bc717660dac00e8057175652941458bc080af2ecc0028bc7004e2f142d4801d0512149a013c005004e2f1c5d98057175620fc5e08065a00a2ee202bc2870039009e0138005178e2f0c5e281551765009e1f380b700ae009c30f8bbd17662f0c5dc8bab00ca40145e08067176a515412d40b780ae2ecc5dd8bc3143a0d0417f85a504ed009e02b80db1765007600e80c1004e322c0028c9118fa0dac6438065190602dc30f84af18ba09ac19580ed11ee1694647890d190a20fc0338a390bf1009e99f8027003a31f41a08c83000a44f464840c1a67e147400e8027000a32446418bad18fa0c5c2578341227a322c41f80ed191d02de00e8bac80f330ec3d88d0c803b02dc00e83750ba64cfc01382a701820cec6628c2f00f216ac2ea91350836520c3bb8ce718d2150c25f8125078a1b9c0df8cd6818302dc00e933f004e2ecc06f8bb9174e1c444a940b7803a02dc19d83750ba64cfc0138cc525a201d205bc0df0b52007499f8027016e030407e82790256031c3738bb91776381c12e8bb4825700745d98bb90ad22eda06fc01d01be03f630f80c081bf007499f8027016e2f145d9883f01b722f45e140c197562ecc32b8bb8816f00742e9933f004e2ecc4c48bc0803b4cfc01380b7069a02cc2d48005178e007468140b7a67e009c00280b71a5a03045e38d03095e02cc1a0882913aa349c47a88f7107e1b8c444890d0fde17e40538e07290d0306002933f004e019437b85cf19ea2f1c2d384b9064e334a05bd33f004e001405983411a06343c2d28bc7003b17441b3801c81670014669407999fa262464d40758682275202bcbc7000b4cfc02b80050516009a02bc01700ae0014231800500ea015c30f85ef10a20574653845f06ca1eb46494057a88e0014651805700f20a1c4198075000a03041e88c43193602cc37b81c1000a32742d28a0714a502ce0028833194a001441984c31936012c1af9241292e25144a5895118be0bdc21b888910da0bcc05b81f904d60f0464e87b706360c743ce85a5032e12d432c843f043646c44c780b2818300145d74079800a328c03a800500f2317c5d7845d193101e6143805680eb001464a4057818200160029446809f1e3c06f400580ae20e402b8075000a01e402b85cf009e13cc22f83650f5a32e2027c04f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x6ae345897917b9044e3848d4881f703ec21e802281fb16f412940dd8792008a009c77d0026032206bc10302023e2a055c19f05f206fa046c43b04aa008a044c0a5033d01d600e81bc80ab030c2c381ad03222652025c0550045007612981bf03820d0400e8835107e064c1128279029900760e08253037e0d040be801d049a064a00ec14f02fa070403a81e7050e0814129804b106608940ac838d11ea23cc4bb8867003a1a1442f868f0fb100760e0838d11e6219c47a8977111223c446c88c911de05f40a684b1106605641bf81ab037e0074086888b03aa034c06b80dd011a1cd439b86b70d7a1a0c36887692566074c1418089052a21c4a0587fb02262012046c5ed06be201c9da82d50d85007601181c1071a23d44bb888911e223640be8025029a12c44198159003a06fc1a081ab014e224c092808d0e6a1ce438186fd0d0202ac3b487750da20734179805d061611da055c0ab056e0ae414a8297056626fc06e810a811b029c449812505a101d612981bf03820d04012844d030e053c1b381c502fa01d447788f511a2222414c8193106608940ac814d01c61c2c04584b101fa09c4085888b044600bc046887301710a660be824da27a05320e2c1c104a606fc1a08835107e064c112900711de44fc917814c835f02844e1419b86ae066a0b4c5c10b6e0d4c44e899b00fe063499185970d9505560b58e1b0d2218b2011ccc1049a008c672408b86ce27849a789a6804706bc6718023038a0d9c0d781691a820e2c1988ce111e2266c615890f077a0aac44e92a3014e506c09293230d6e055401282990c12022a14cc769248a4efc6c6408b8d6e1da4045860b03dd05a60aa81b3035e071418a8ce28047008c63f815502d20a640d9831599ae0f54624429999be0c5441a8ce282d305a40e2c02318fd05a60aa8315107a0d9c0e28c2b02d2338460783331c8616dc3bf9135171e091c17188f11b1e1da435b8125113a4a8c136c0a7277d07160d7831482d30cc418a400d871623bc4008179038a16dc3eb88f1113a4514006826680472ed40b4832d004505a61268ce51892055418b8155107a337c0d78023176a4db4671416383021794404855b066e058c0b4844f06dd06be41b815480470cbc12681550046364c0d788371b2106be14c8d5880472ed41978155062a20f40d78c2b1892337c0aa883719c60da41a38023071623bc478914511b24f6c71980bb06b605fc1c08229230e031c1368d7714460cac51087bb0ded09b6092829102aa09b48b483270ee6378a193d40b1bc506be1978c4902aa0c5441b8bb5065e06bc4b888ef228a4f6c1938e3e8667390c1be8dea8657167c19d41af82aa25c447788f1066645140d793db06550cce0aa883b19c223bc478914513364f6c19593451c6d0cae41b8e3e85330a6419588ee865f060419e8c2b18ca000418a832f066610b464b433398560c541978cad066233841b282fd005223c44cd88ef11ba055441b85e706650a7e1148a19053e1e6a199c0010452325c19f8ce3004a0ccc991433f86fe1acc50c93ab0c450cc641d8154865f055441b8ce30fae09b218acce5049b0c546248bb5049a0cb64528cd6849b09346324315976a09346328155062a0dac13588f1113a4dcc18b424d849a0c561988ce2849b0d1c0aa824d185606cc19f424d82aa0c54656824d19c20cb44228cde849b16dc1a3836b02aa0bf422c824d065e50dc98f85d90ed2049437b91531c6d0c561468315065a328c1a6c3050cc10c5618a8341067f2ed41968cdf18920a242f0842918fd0c561988ce302aa0cb41b581b318560df418a433182aa210c66f832d86d60cb419843398776021a198cc2b0c7223bc89f925f19ad0cb60128155067e272c198833922b60cb46c54339867a05544e583391ab10cc60aa89cb06622f8a19fcbb5067e0cf46b4915b1c7d0cfe1a3913d19ad0cf60d98154867708a46568001122221fc2164339a00a359a198d00518190cb68028cd6825f05cc0df812f03990a961528360865745145f193db1b150c9e62486f70bb60d1c5da914901c2335a18fc3ab299e0efa18bc1b318550c564808cde8503458432c81c90a0211141d5427d89ae26644cf9281032d09de3b4812504ed063e1a293ff26461da435b886122c604940c78a2284f716dc1a2838b171e23c43b4889d0e42218213cc5dd04f1095613d827d04aa0a047e0430f8c3a18ba17ac2f509450c0e33587f085eb189c028915285df082410a82f485d71ba428142e3868a21dc4ea42d58d6e1cb49fa86d085a31adc11e82ea8507505414142cd860a1d42165c355171e091c3b482d4858346ac16090e30e664382160d1ab05821cc486f42c18e5e46aa15ecd27191633f44568c54856333f42778c8284ff1bb413f428184fa0fd47e9427f875e48c213ec27b04aa102c1f98fc284ab103c2068254802b005491b427b8cce514420883fb220107ae6688c950ef2331a01dc1eb007509e61b592d284ef20240ef9449122100362ed800c84eb40a40af894c84db20ec670426786d236da132c305043d09760be936d02e5096e1a893dc84a701a40a7423fa29a4c8a11cc6191c2d018e8f580628457079c0a6819324b60812113c369055508960e08159029e0bfc03481be84431204012420d844e21d2105c42f008e4852002c00518a508160028c6e83cf) (ReplayFast.packedGroup 6 0x316c0188193036630f402b80d3004a03bc07880731116029c0578c7704521bbc1ae82c924623fec1304073900e00c41d98c5b19a60bdc17f821f195205ac1ac813080772f1c0c98d030962210c6934031832600ec6938031108634b2018c0db187a00ec693803119a632fc1b28bc70b6e0a2489a8c7680770ecc62d819302a62f1c02b83b318b600c468184b119a603c40778263197e0d940698a6102f20d140398d2d10021b6c2db8923071631dc12380a7015a02a447788f111ea1ae444e88892836042c0928007007632a41498127041900ee1bf818100760b2a039ccd3068a32fc1b28073070a27dc17e82991a5501ce6698345178e015c1d98c5b0062340c25880f101de0dfc65f80d30302064c01288f111ea23644448109014e02bc63b82030452210437780e706ba0a441308d2b0ed2074401d82fd056900c665f805701a62f1c6698c91006201cc693835f01b630f41a2811111de23d48e2888912ee04ec085427b85aa44a209dcbc706be324402b80d31a061b5c894833b0505044666981930efe239c69688411a55036e1d98c5b0366064a039c3b318b6064c0a980591a5a20046488cbf00ae034c5e38cd302f20a3463b937311420c8202cc843032500c66698365032600c44228d2b05fa210c0c98025098a0ecc62d8cd31a5a0d1c1c388f1133604ec2db81528063349c0c98025098a334c5e38c9106ca015c06983b318b6298468186d70e4a12c40d98c3d034e425c03988411a560bf446b86b129160b8c018805900ce02a4088885280e7334c5e383451a4e12c402b80d31a5a1dfc12a89230b6e407447788f5015a212436091c511121f3c141893d0215015e1688d2701b634b40c9802500e613145e383b318b606cc61e936d18ee0a1c02b40db8326009403984c505a2036c17b83b318b6179c6698807108234ac17e82ff197e32a41bd8e1b06b206c402b8131853607e42248e0901221f848a840738766316c0c981b3187a0b4469380db178e334c0398ca905fe34ac4208d2d26da0aec1f88c7680e70ecc62d81930bce01cc13d8e1b1a3206c40a882d11a4e2f1c1af8d0301ba0ca469688411a560cf4098432984f60ecc62d8193036630f45e382d11a4e4db41a68c7684f70ecc62d8193036630f46698bc705a2349c06d8cbf13ee0d9417e8d2b053234b49b6827b18ed01ce66982d101b60ecc62d837b13ee32fc17e8d2b05320dfc039805685a3064c42282d101b6064c5e383b318b6179c6698d2b05fa32fc1bd8e1b036234640a8833d1a060dbc06e813085a3036c1688d2d032600942648bc70766316c1f68c77108a06cc61e85b726e6467409dccd31a5a0d1c0c980251a564d141948d0e81b7064c09d8c770c160fb406d80579922349c5e380571a05036e09d80da87db064c304860b19a60ecc62d81b3187a210c4228d2d1a560fb41f8c8f107df1dfc1438c9087db334c012899b02d24d14687413b978e0ecc62d8cd3032604ec4218d2d03664f4461e413b8326182c6938cd3178e0d0c11b83b318b6064c01283ed0c1206cc1c68c3d11e223d405782c726da227444481890b6234b40928d0f108204ec69582d506be043486889051fda0ccca449211218d0fb66938cd3178e0d0c1d98c5b0326009430481b3071a30f447888f5015e0b1c9b6889d12ee06242d88d2d024a343c4208d2b02760e7416a835f0d6e376c1858e1b1a320cf410a911282770eb48ef813b07d720642ba43b38766349c0ce83ed18ee2f1c0c982871a0607f425883ea87670fb463b83b3051232421d9ccd30326210c1d943ed87da334a1d9c3b31a590fb65e388a51a05087e66982f705fe0bf4654821f197d0b46669883f05a234ac17f8ca8856b0ad465443eb8e5603e439286d7138d0fa61f48c4c804f009c61443e9988e30fc8028c5a87cf0d7c1b68bb887c71224245903087c3170423f43dd82d226aa1eac51f218d0f2623d83c887a33e3c16d8f90879f3fc47c682f91fe50f263a580fa87830f041e49045065640f21e4c2db066240e21e0d04320760cb482643b79f8e0c0c7e84379845e08a406441af8b72137c92b81af0b410ba62f18336806b00d431d82e9004a21c42268378876b131c0124379a37e0de21d3c1911c290e96007921487470d9c02f424b868a092a1cfc2951fa90e761af839887371ee4175409f813e489a1ccc2d50e7104c6305860902610e5616a911287271314415438f8f324d121c4c5b909ed0a5e2f1829724ad0df686e90c5062a433a1bcc3e92001008e203802286eb10240114371880a008a1b7c4ab00450db6254802286c31544011435f8982008a1abc40300450d4e200802286a31034011433d8a9a008a19dc3fd00450cce1fd802286630fe4011432f87ee008a196c3f500450cae1f98022864f0fc4011431787de008a18ac3ed00450c0e1f5802285f3104401142f3881e008a16dc40b00450b56342802280c301841814275883a09d20ebd49305b503f607e81d685a3210c129420b8c9e082a15cc83704a50ace07e948085332104129424186ca090203fc5b700fd03ce09580f2828f006c0a342978b72178c26f91530cf6144c8fb800f05010a561ff8022850712742c0849884e302ac0df8205039a067c3bc80a484ab49643bf424d8c1602320eac4210045074e24184450fe5035e47c80d70e2e3f820e2ce1b086d)) (q (ReplayFast.packedGroup 6 0xd144ea88ef238a208401d8d2902ba009419e883d098a02d402e93e1096210aa078cd1719a200941438c8f178a34042eb815d036630ec1a289d511e22274477892901e204940c581890af2029c29080dd016a2722078c821007634a466882fd004a0a1c647836702ba06cc61d83451182207c3b4828d0c12017428b83ad05a903be0ae81b318760e34479886711e222741a28821007634a42d8818d014e0f349d040db82ba0e341438c8f06ce23d44bb88ef238a2344410803b1a52017e02f80b7907a017205accd1068a34042eb8821007634a40c080250d6e02dc68685b1038e329c05d9353031631d409286e700ba12c405a838d11ea25dc39a870b01d102d6410803b1a520bdc17e80b511b632f205dc89b113a24a447889d5297e0e346478cbd05ee0a6c94e9356816f3404012815d107a017425880b7004a05742b183ad098a52c43af81f70ce2242205bc3ad0ac61adc2628393014e020c484892f0d02020448f8738812b0cf416a835f02ba340406e860b0106022e87f87f9220100d6045803501e207f2045c03501a6311c410803b000a00940fe838101160d9462281b502fe02dc61f835b0452031c05d827f054605dc04a40b7904200ec62b8005188e036c02e883718b2022c1b28c45036a1b1c05b89a111ea4d145019003071a313c621876912cd02de62380db00ba0094002803503fa20dc62c86c70dee208401d8c571752022c18c81b506360d1c40088cb12ee24c408081270e6a1a0462681330bae124405b8c4e811706d45d48c4701b601740128005104200ec62b803503fa20dc62c8c4d09620d1c155838b189e23d44bb81270d0204ca01ac0db104200ec02e800518ae03bc01a8c41106e31646238367000a009426281b50556313c1d6808b187e031c8c393770902049462186b7059d022e0458c4c806b036c02e8ba9006a12c46264035800a03bc41b8c591752311c37b8111036a208401d8c570d0200140128133189e4d1426b85af0a8e0e3c4d08889021604240038034826713142b183ad136e10cc07d80710122161c015882b01421392088c025000a03bc41b8c591752311c410803b18ae1bdc093811112fa21b44bd886b1752311c2a38c4f036a04241c680a705fe27b2093c005106e316406d805d0e721b1c1438c3e822313144ba897b133621ac9a28c4f0ac6444c821852f0216020449740ef81b6208401d805d18ae0b5407780f19752036c02e835f0dee0014626923701ba182c002883718b20174410803b18ae0b548808885050e440c3638c3e81df2ea437b8c41189a0d7c894870b12e647140ea40db907a0012059d15b178502ae222807c80e71d7c9ec405d82fa0174039817d122633f42ee8ccd0cfe18e4666407382fa01cc02ec031106e0172039c82118aa33f466682bd178222941438c7080bb3494666807300ba3152039cd25199a0da41a38bc128a60f7c477405d904200ec691880902fa06040d98bc1186e1f5c651805d1a121dc4155824f06ca0d9c6388cb9085a322a02ec8210076348c0be81b3186e1f5c6518bc1030217944048347004a16ec02e8cb905361efc37b807311e224ac4ea838d19160bdc50c81f9239a33f46388151034e175c12787690faa0b5c29281ad09aa429c27240738b6e22744cd937328364ffc13b8c7080bb208401d8d2302fa06cc61b87d7194616dc5e0834706ca0bf43c5896f226a091ca4588f10ed231c435b80a7113a506c02cc125277d015e0598bc4807700c441d81bb0062015c143803a80af20e441d8025029e05340f380e30f560e5c2eb883302ba05f4258870b038201a43bf836711ae06fc47788f5048e2e3c8e288890d6e1de424d81090f42073201dc03b1076081201dc83b1072053c419815d04a606fc0be86c7038200ec37d80570e6a12c40a6405782fa1b1c1a4897512fa23244cd886d20060e2c1c682ad047500ee012814f038220cc0ae817d0d8e097412981bf0bda0e0c3f487ad033e09c405587df0482231444682e1043a079c0a881f1050a03bc078805d04ad00c601d81930062210469640318766316c0c9815319a62f1c02c8d27006232a401d805701a60ecc62d8025032616ec8aa936d1a1e31dc2b2807311de23c447a91c5113a266c15d816900fe25dc24f84c509c60c4c35883bb026e04ea039c3ef19a5016601d8845032500c6669819300620ecc62d81b3187a0d1401d82991a5a060402c8c77021e0d546488307057d016601d82991a5a064c1d98c5b036630f45e3936d108a349a01dc03100ae2f1c1d98c5b19a6064c695803b1a5a016463b8073195206cc1828c3d0b6e093c89b82c70ed21dc4648821f1a1e0b5c09a40739a5600ec69683b318b6064c66987d702a50166695803b1a5a00c41d98c5b19a6064c0d98c3d0fae0d34654403b80ae0ecc62d8059192203bc01881930bce009401d8c77040608a4377835d054203140f0403b8076015c1d98c5b00b232440778cd3178e00c40c981b3187a034c0578939111616c417f821f1a1e32a409981450d750166669805900760ecc62d8193036630f41a289d511ea25dc681884304f6349a02cc03b19a62f1c1d98c5b0062064c0d98c3d101e0b6402b8025098a016469380731922340c1a289d511ea25dc47791c511a2034c39286d711ae069c1719097074609bc1d4912880e7334c5e3803b0766) (q (ReplayFast.packedGroup 6 0x85c077805b021903be0778faa80b703c40938fbf220a016c335927d21360b6408e9084824f03c448b885705b24f042988fa3064e420a08ec531278104469f190be80d3000c03c80690c8e043685f90c7064e3eba085c69d0c161d5a084c82d233d03c607890ed1f6a0ccc87240f181e2008c19390fe81e33efc18a8fc881b7036c87840efa1660c9c85a40e3878648da06dd103064e3f3205dc69900ba1a741f340b785fe4c4447588ef0aee4e1a05ac5ad0a1a015630c8055003247da03ec0fb00fa1202058cf6505e63dca052d05f20ae3ff47f394d920c501f68e086ab00f9027e30580fa812b3f54197910a80d301a48838fd1064e43d2045c08b21f20be487e408b86ea008c891408986ae0d4487c4081a22a446c198910280f3000c46a80411f6901a603490eb065e3ef2034c357076d015630d83b9089500a600b8013104200ec01280290366015403484c5075a158c2b88c2918722e9c61284b10ee60bfc1c688ef11e223cc8e2899b10ce23ec47087d90af615dc3968681275a1252034c8210076005c0d980290e5600942dd85ed00d21bdc2ad84df105e13f431391d923420cd40a391f7049901a61f388210076004c01480170366015406e8069199e2f0c61c936d18e6182c012860902d223c43bf8287191901a628e8083067a0b54305808a80ab331467f8c2f0fae326a014c025002e00a40d985bb002617b4404818100aa1684270806900f213141d68a25072615c45d38c2f0962020404184328103029c35b86810ce21ce4510897b291221ac47692fa80f301a402a8025002e00a4410803b0e56020c03c824d110a468c1dc860b1c7101e69d880f51b7e011c28d860b132101a6304801680ab005c012882100761cac02a405f86be2ee202ac6090b2e361c2cb8529088e00a42dd805f010606b402a813d124202c42308dbf2346023202ac08326c2015202fc5970a52111c4a68d7d00564ec403b80558c16023449791a2805317b440481810ab60cdc0b1844f1afa14f200bc82100762144012802904a606fc410803b02b2017c3df819f05f613f40098773029e070400b875909020154052820480bf094c0e68029104200ec0ac8013037e07049a289a510da1efc35f819e8053053c0a68821007605640098801004a0e5c11281c100d2175c1a381bf0ee6005c02f8029039a15bc37c934509ae16bc2a3809f071e3dec4cc88c3025e0e8421f945880bf1dcc2eb83b501ba0cf416e87db0af2262a014c82100760564009814f00d206fc3b98397029a00a42b9836f01ba0cf488c90ff066a48e2014c0250b82004c0a78017075a17ec23e85751c0e00942238013104200ec0ac814f00d206fc02a8083005101560e08025018e1f5c0b94029904200ec0ac814f038201a40df8773044a009410280a5033e1edc08387bd0d2e073c9d8804300aa032200bc821007605640e08069037e1dcc11280250dce1b5436f8205020e0222009c15d016e34045e28013194e0574410803b1a521cac2588029002e0b5402f8d0d0df20d843ba80790c0e447c66882ff042a436203cc013194e208401d8d290f7e449c88c8cbd04ea047417d910f21f60df419382191fb1017e410803b1a5200a400b82d50026329c0ae80250ab6137c0d987bf187632f427e834b05260bec31391d90ed2049415b88d9131a1f6200bc013194e208401d8d2902ba00940d9866d19a20bfc1c688f1113a236403c80170f7e0a4c65e4029978a004c6538821007634a40ae80251a2e33441a082ff036602541c68c3b098a02d447881c7113a34342b193e1075a165c516923080272f14009805f1a2e0574410803b1a5200a46868563107a025402e4029805231d40ae81b31876017c66893531a2e0d3c410803b1a5202ec2eb8d008027017c6688d1702ba06cc61d802918ea0d3c410803b1a52009441e805d178a340404a85d7016a004c14d808105ee375404180db1a1a02ec9a940db898a16ec9f080b1125e165c223829d10f60322040c15d004a017c68b802919a220f4410803b1a5201745e28095098a340425881b3187631d4057838d058e23d42d888891a1a04341d68083010210d2009c15d004a017c68b802919a220f4410803b1a5201745e28095098a340425881b3187631d40578cbd06ca0bf489a824b111616c409280d31a1a37f4009894c80bf00a463a815d036630ec410803b1a5220240c080250f7e32f45e28cd105fa218c478889d26a6050468681250ab6137c0b191df052d00a65e280290f7e32f40128821007605746688d2905fa06cc61d83450f1623c444e88ef11ba471402f84c5107a01741b285bb0bda0e0c40487bb0f6a0b0c510827f075e029c05f80c508fa34040c68391067e10fc258857701a638ac647405f80521efc65e8025104200ec0ae8cd11a520bf40d98c3b068a1e2c47a897711de237441e805d06ca17b4404835f05aa1eec6809129191e0a7c19f4029805232f40ef815d036630ec02f8d17104200ec694854709ae33441a28355178a0b9417b80db1a0100a60ae81b31876017c2d88d17104200ec694854709ae33441a282fd178a00a447788f1125222740c581251a02175c0778521016a037202fcd0d02ba06cc61d8cd1068a345c410803b1a520a1c6478367178a275447788f51a0223448e2897701c603c402f40e39a02038c68b85d719a2) (ReplayFast.packedGroup 6 0x6ec0d981390dee06340128d011a06080c61783dd252d04e637b8bb9198a31346808d03282601d43008cb119360aa4641407f83663314105807f036a00946268d0306d24d8c03a88ef193609ac9bb8c6880ff082c0dd818d00fe009461782691a0101fe0c5814d031a05dc10584df198a06cc0dd8155027201fc0128c2f1a0205a4332407f9cda06a46a48e0f00fe258a105ccc5036606ec101ccf71a02340c0fcc5af0ee251820c5c18b004907c60e3824a801303ec004808c8113007404441b9811e02320adc48d205504b624484932059040e0e782fd184d00361b482ab001904060de807e81c7057424140cb839a04b205ac10102060f42051cc4f17be2f6411d8bdc810304ac0c240578aaa067c02b805f8482017c02e4057808e05347758025024e015c28e8225043e00ec049805d0416485493d81ef0fd601bc8cf8081074e08ac39687010195015e37b80570cea028a04ac0952225015e37b8127008e024c00d80a323d6015a051c14d0146441488b851f212d028e02e803b01461c1c662828700d20d0c634405780ba00ec0a686f702fa05cc3f380970e4a188c02b4097810208ac3968203012b440428f90928117064c0d84089838e027a02ac7070e1634ea029c15d0cee018a019c3af03a9008e011815900a60cbc199814d2229008e011815900a6440c1a8803280a7008c0ac8fc51f9a0cac019c14d0129008e0198159029a014c7e680232229014e1d08089073d00ce012805500a6025c01980b502b64b6c89183510116446a05ac0330fce1d549324033804a015404b90fd0ce61f9c097818b21e2056c044401188ae073405a81f90022003c8fb80330c3206e428081f080a73dfc7a6864f00a5025e02a8fbb1fb6193c339809726660eaa04bc6730c9e3a7c96d949d2422479c192800f1f5a3e6490a820d08c211a47e687e71f2604043a08097129e3f7a02ac0551f76056c7ea82db1f9a3a7c96d8539011619ec91b80b523ee003c0fc408b82ba1184071405580aa022a05ac0b505cd015691b82f905e6056c88a8f7725b6073412b81bd09be168423080551021095e32f8f7725b6057423083c2849f053c1924141a3f648e430c83a481170bcc340808b028243c2126c2391039046e26f811a843b513c1854017849e0932005c5550013002400b92108013002422b800109be07340de80b10b4201541d585ad001e0872004c00b037200241df861926660232125c1cd037a20ba050c24b014103d63a5848081e303c407a80f104ae3edc1818fc084af03c4197835721cd094e093801c849f093c86d83152185093e1e38317049d093686590bd06e24322101d14f0e621cbc891409d8192033c04e82028497093416d824a849b0934195829521d1093612690ee849f430419890bc849b0c54880424b81420cc41b890e4819742e482f90d30196424a10ec1bd043a02c400889ee84830db41b78bc0844f2f3c5e48bd1044e2f320c2c15d030a463a11dc07917ad086626f8218846f411417c8f96845708ac11b91170662441211bc2db065a4432115d12522220cac88e40a1814243b4873832d21ed028605090ff062e444a050c30306a64422002c0a1000904360868004817702ec002422992ae0012020c041000901f603e8004844b52bc002421f8bfa001210ec389000908667d28004841b0ba400241af835e0012104c297000908168e08004840738e400241f9863e00120f8c2f5000907a613f800483cf289400241e188a200120ecc62700090756918800483a3472c00241cfa3c600120e6c5e30009071e2ad80048383158c00241bf8ac200120dec5b9000906ee4218004836720f400241ad906e00120cfc8450009064e2f38004831b06cc002418b899200120c4c4c5000905f6420800482ef180c00241738bfe00120b1c5bf000905762dd800482b3182c0024153800a16ec3378c0b0bf61c8a0a7c619242905363048004828b017401880578c8252e402b41418c0e0012025c4390095027e04f8004827b00140638a210c1618c209dc0050c1204d6126800482672614002412f803e1a9200bc00f1339001617680170009049e410803a823b175c1e5852080cf21c4033407780ee47fa088c6e10785028605080992395043627385fc821704240858e1105f2447a085c3510206413a084cfd91fba0b6c7e840f586a20cac14a8fb281df03ec14080b1816203bc7b582f91d2503be1a882db1d3502c60588e9681b7385428d40bb890607bc240844503d217f203cc3650f4d01d612f9308803b007c8d14017802e007414580750456053a01fc0f5007d01d6146801d837a007442640698bb20dac4c0406181ba442200bc075002d016e38d8707233101062dd856a803f082432880bb0216000c10a864f0c96193434c869d0c32007c86a90f1224242ec0208647115e457402d881d064a411c084806080b702ec085864b003e193c34e821701b5007e34c81090ca202ec0858003042a193c326869d0c3218d402d881d064a47dc899807900d203bc0868061205a412400f9008821b3eac011815b216d01860308fcf0046056c88b40efa16643cc030903680d322ec7fc81db022222ec7fc8f1f046e076c0ec80691f5e008c0ad90d080d30ab484f8ff520c20644a44405b8ca202ec10a864f0c9a1a7402d88bb1ff2085c034405b842a02ec327869d0d36)))) (q (q (ReplayFast.packedGroup 6 0x2f045d58bdd17da50ec609402d80060a3a00cc00317822f145d68bab17760d9c0764011a27a2ee2007c0031092000c5e08bc500522eb406c8ba88007003c0d9803100061bdca5c800f00061bdc0dd81b300620dac94b89b310da09ac1468c74801f0a3400881b300622ecc0608c628007003c0018011851631f2007c07f00060a340d980311766496c631400380fe000c145828d037606cc0188c750cae323a001c28b037606cc0cf83470032000c51a838b11de23c48a2899b006207f46ca80748007006402682f7068e0a2c14681b3033e0634012807f005a004470d81d7086e0e2c5c788ef11e21da489f889d1192000c053804925460b4c61081151845000e4cd800303660a2c0088e1b03ae01fc0c6874f051a003c0cf818b03aa01041d881f507220c8c92a882703463082008c74f0516003c0c58010803301a40c68019004901a60da80250e9e003c001827d02cd0136026807e802313c40208010809b06cc018834704f100b6145828d036616dc2d78c211a6a195c6a640198e9e0a340a680030d42062c0f38e07088e184c064401181ee003e0a680030d42062c1ec81b88017201c4a0400980d601b40454003800601a40da400382e60a2c0cf800303661d54004826302761cec0238eeb03620dec3e34009a46e000e0c6828d0006033ca44892702e64b6c0a68755000204d4104847923ee013426f814e800705cc03f818d25b60a2c146800f033e062c00891e7000606f40e384df03e206ec32981b30e8e1d3c3aa800900fa16740aa80230326075c05d8203035e032c33d87c5024a051c3ad82a700160dbc085824f079e18fc11b80ff1f563f3c7e581c30cc61a9c3e8877a801706ec1468bab001609ac6048bc919a2209c08089aa801723bc478913f113a209c60f941b17a5000e001818b0e9e0882001c01100fe0a2c146800f03161554389800b036605343a7875501c6008c21f800317562fac0ee8c0280070dbc00183cf047a35d44588da28017062c0a6800a8023004401240098316071c3aa800880231d54008814d02e605740c6828b033e062c046882f01b61414109820f0e761d1c16981c5025900460c5802509021d34130400f8eaa05cc03484ed033e003c06d80110e2614142aa80471dd64854049906d0c32186c00d81b504e2188c045872906f6513c1858437025900460128069001e00440c5874f090100461468926801f067c09d91e709da0824389821b00d206d400092db02820a2c0078619242a389470d830b054e0134028802d00221134146818b0e5606ec3a3874f029a008ca1c801900060f3c32181db047a22cc5d58969016a48fc8244019833e06ec276813b0412479c389821b0282003ca1c874f004605343a38619242a0134028828b1c4a01fc1b78019014a0bcc1a890af1fee114c89240a589da0824389818b021213d47d38f8f08a63f5a00cc18b014a0bcc16d8f9c801f01a40da84ed0e26067c8fb83250032003c70a8e1b22c208741c842098316092a098c305026103d618480f481af166406b40bb82ba02ea101c1c70411064e26f8192839b073410141f98d2207e2149c1df08e50a4603f82b0825b062c096428983124c620aac1c702a90a0e0df8a04850305348d741778a6605da050c433014109f60e089b684bf07048ef4225837a4c2a10cc15d0bf5080e03f8cfc83f3071c112418f837a14420adc15d04f903d62db818e81af166c152406382ba018a060d25b00fd01a6034819f037606cc01880c117762f0c5d981f9178903060d98031037601a40c680c101ae311c62c836b04d61dfc61f82891881035e03481bb036600c406083770406229c146899b033e035c6678cd118c650d466340d7833e09ac63a8c73268a31aa060c1bb033e063447788f1228a266c1018075988e313c62c934518ad01a60b98025033e06340b1817f031601a40e381f109be06cc07a865300620ee4148846902b64e7c21b830b00ea035c14580f880eb067c0c68ba917862ecc03a8bae80d301fc0dd86f701820dbc5d98bc5068e01a414140c184be1bdc03f819f031a062c0a681b30062086487f833d199e2f0c62b8281114a030210cc18b293a0abc4c3828b03fa08dc82140f58316086407d819101e90a460c581bb07921b9c233807c82571ebc09540b3816633fa0d1c1a31aa9093e1b78e108337058c0cd41af9c4a25ac0d7824e8327064c0c28338850706cc018428198ae22b4646427f8426023213dd27b04724cca05ac10b016a0f3c70880ff0f3d09de66886c718c5073668086c718d1023e048808f005502060679489037e073402487e509be04cc275852907ae02020e9c0cf009212cc3f2415b82ba1f040e9411b8236087a096c07f02b6431c09690d682b70f8c0ad90cc80930124a4680c884eb0f0c8ea4271808e36fa042c37b010909be10b826284d309bc134833106763a5a137cf731d360ccc7ac42699eaa0be4747426382b209860a680a084bf1bdc06e807e8457031c1154005800a452a12ec1730829095e1c6916b127d092e0a680fa835305cc0d4423b839a4f2c1ec812b149908ae0ae8039144252ea105c12b075e0002078c43501e1080e3a2807e8353057409591d30072006c222912e82ef0f9400d92ba825f19cc097413980f60232089c62b26f9015651b8055022634ca03fc19f19fe331403f818b029a) (q (ReplayFast.packedGroup 6 0x5cc09140b59c220032057c923001902b6346800c815744d400640a982e611e2052c17301e5027e0b981ca8133000c13940979b320032049d3f9001902268ad800c81034b54006407d8cd2003203dd353001901be9b6800c80d7455c0064007800e0032034c0a900190196056800c80bb02bc006404f81c20032026c0030e3d012e07f800c808705cc2d0403f89620032011c0030e49006e00188488033000c02e40118006004402e401799a209dc631825b198d004666786410075003e6678cff18724cbc018400d804a00440d68bc50022049c5e18003178200340088017024e2eac363800f075a062400c818d00860c7418d81ad1772006c3df8ba7177601a45de93370b6e1dc480b80a702b500660018017001e0eb45e08bb3001a00445d581ad17ce2ea4a2988f113360064363893f1775006600881ad1789003e0a68011002e06240d6800d003201f40078023247606440404023801e013c00840198006003c0088017035a00345d9801907ae0f6401181d503a21adc44b81f7088e395c01f804306ca1efc5d98011024e06b409f8bfd04ae2fea021cbb3001a004409381ad17ce0e2c478899b00d22f0a01fcbb3001a004409381ad17ce06340cd8ba90332514c478899b10262f12011c01707b22ecc0068011024e06b40218023088e1efc064808f04fa02d2011c17325b620240ae85a1023214d42c381b5048a253200cc14d002e06244e2400f802e05340c4800f0032271200fc1d50156074200cc00f029a005c0c484231211003e5d9800d0022049c0d6801f001e006200fc0170312053407d800d002206b403e92fb291203c4041801f000600440938bb3001a2eac0d68bc1006a2f0c5e283690b22501c5138105175d005e0088127029a005c01f8047000601ec00e8022808f000c0f88088807f4b6c0018bc11766003400881271756053400b81ad17ce00fc023836307020e2c02688f505aa25dc05283d30d8e01945dc40478006053400b8159002200340d6812717820ee41dd801d002a2ef491b808d1dd6024c836882d00de011c37886ad050a0a3a023c00300be025a00ac1730772202419b81f1088a0054046403f8006057409383b9077620240c6801d01b204d40888082804748dc02540178006005c0068011007e1eac5d5814d003a2f04023804b011a11bc0d680230d8e2f12023c011035a000c0238017001a2eac5e08bc50d8e09ec01140478006005c008803f0f56053400e809e802f000c01f80110f5600745e087bb103a1efc00b813f0cf220b41098159058100fe01f801100d601ec02392150132049c03d8047012641b410981fb002220b40ff93c08133000c006828e80f7261c137406ba46e053400881350006094a01fc0030022094c01f8fa10276000c01f8fa100221a7c1298262807f004401f806b00da024c0238017800600443d5814d003a1efc09f8213002d01ae0018173029a00443d5803f1012057400e853700d6023201fc07b0f7647da006c00d007e47e40018099029a0044006803f024e033a04cc03f013200340a080110f7e026400d40cf825e027a01fc011024e000c006801d029a04d407280cf013200340ae86790a0a03b4063918706b600fc14989b881db004400680e5008e0362072c00d04c5033e0a68159042a09fa04cc173001a0044404814d01321d7c06780e50f7628840ac8235027a036407740e5802206b4072800d0132033c91b8263077648149bb8011029a036409a40e5824e0042067c00301c902660ac8003001a00440a68127003a20b4507809907760ee400a80ce81b336fc0da40cf811a41b46df828703fa0f0204cc1d9246e0282006c011029a0624093800d075a026405189090ce23c1c3e484e1031d028e05183ad0312283c3db81070f7a2424510864d0451028e00183ad024e06240d680a3036a020c219828702a5028e00180c7273e0f84143833502261c8a04cc0110f7e000c0088127001a062409f8e57247626a40a68bc1105a137c16182250c9a0b02006c011001a013e3df801b80360042006c00d0022013c50781e901ed006e0d680d8801b05cc04c801b030600440c48809029a003431284e923a611e4050821701e100360b98011009e283c04c8183029a0624404800d08f20794484400d818e2ef40278a0f0132004409381ad0242030430c8107019e0e041c1800d0145033e04c81830022202412c40c1831200e451083af0ae90266008882d02e603040a6818900222024067818501da06d407e82c303d21bb40628099010e273207ec1890106023c07840ed941e00440d680c703d203b2067c0c1031200442ba86ed019d03de0d680ed8022041c06ccbb30022049c05a40cf85864aea060c3af0022049c0d68bb3009e283c08380b597762f145e180791761026601580eb01320102006c011035a0032027c82d002100365d981950022049c1338227009e00340d5403d875a06244038e57050600f41064065800609041cc4011800600445e0803100ca2ea45dc9143050e07f2032cbb300062f040328baa80232ecc0c68ba700060d145e08011006102960018bc117b62f7c5ea870b0482095203fc35905361f0472e839b01f9018600182d5003a0cf491b806080eb000c0b9880903820b5400e923701ba09041318f5909fe4402035c04b04d22192034cba71776487c5e2404d8006) (ReplayFast.packedGroup 6 0xc008806919a21dc401c803f009e067407c8c7d209601ac0728796807700e402785df001a452401d83111cea03a2034c06900710196001803902b205340d6806506c201a6663800d1a190196008801d0055018e0298025033a00541d68e57247618540a1850703a9005600881c702fe011c00e801480af00fc00c4053807200c4044801880a300e40568093110e0c641868e46807741ac37f9148807300e400c401582b2005201cc025198a000c33e803b007206741b4834728a60aac47888f5133625dc67b8003101e01240e680f2809300444078189075a0704024861502860f8404c81d4809307041d6818904be145c2ba87690d6e400a01dc021185e000c01c819d198a00941b48347055633dc9bb8287193607f405b40399a0200e40ce8c69050e06b414881fd1cca00c201ccd01198a279c4779363035a00c2019cc6900de0062015c00307ce0e52010c1870cf900463e78002801f00646148cd118c609dc03e4003801e000c6674009831205740a5809b00120bac01c8445043203848204009837e0f5c02882828007003c662800f000606340088053004a018c0158033001200840be87eb007500861d783b1031205740a6805702921e941eb8417004200e4222823a8013000c0078011004a018c01983af076205f4015818902ba014c3d5818d0302155402b80b109ce0124011837f026e002470d80eb072208bc03280d68093057400181810162139c0c681890056015c0be8cd1011e01242ca8065861200ea024c65d0d6e08cc31940338006003c008802500c600ac0c480530f56053403286a3014200cc00180490c3a05340c480a107ae05f40c6809119a201a40ea809d03c61f7c9b840698d6e288403e8c62809305340c480a107ae05f4015818d0f4a1fac01c8445141e0744024803a80cb06241404063804a06040008063041a11140b0406382b21fac029814d031a05f402c803b8032331c668915500de325463187b303be00ec00c8cc719a232ac8aa82c5192a26ac94882d280b3036c70a8059022e410427380ca80b303c490880fa80af053402886a30865014608b80510235014e0ce81ce80670c0480c805280571f7c72b4011801e000c0ce81cf02fa00ac00c800f19a201bc012803b18c600444d5922f01a900460a680108057000c007819d039e003c015817d19a100ae00c80030dee003c0c0802b2546506c03280690b2a16dc037880102f2175c50f8c63198e135c0948033135626b44cd888f042224b499183bd08861b043b6811c806700ec410922f0402043c63e402b803201bc40780030dee003c44d88a3227e26941de803b18c607b40f5400f80060634007802b0076006489e8347068a05f461d402b801e000c0c68025007600646178345285a23c444e899b02fa34040378c69005603d464d402b913a506c0a683c5002305640b4400f99fe006400781ad004a003c0ac880900220d140bc80030052004c685880100de16dc8aa8c73194a00ac37b80330716091c47788f10d6e065c44e843f27ca029c0714033800606041b38365191a10b465d402ba2aa32940378c730b6e0d143df8cbb06ca0e2c1238b8f11e21adc3b4889d27ca506c0538058801f000c0c6800e8023000c0c68c388007000c00c8011005600cc6b78057035a35ca02bd13d0e36401418889af1aba234c14380811ac100ce01581ad0062000c05980188057000c008802b19fe0034694402b8006315a002c809100e006a001c025036a053400c801102b205f43f38005005603ec05080710d5e146c2409187000500ae0028001029a049c0ac8163006600ac2aa804d09be05da015c14d02b200aa019c14d02b248dc015c057026900160ac817f02c60234002802b00660ebc233806307b60f6410581a90ec6010a031c46702fe058c8ea83d7041609d2019c14d00da0564046800502fa058c07d807100661854063846b0b0e03b406493ae8067053407d8071040a111c0cd890902fa049c1eb87a514421ecc0ba81f311de44fc01d935907d100ae1d6828904fa01c42c38205142e0782002c0050f4a01da002c08d02b2001406381e90cf608aa002c08d029a01b40938159016a18641d7803301f6001430a80c3017a01c49d7806300564b1410382df005902d60a6867b02fe058c01c8219088a0eb420c83b101c602f411d81a8811b05340368159011a02841d78077021a1e943d7822b016a02f404740b5829a02841d78633043e0434046812703de1ab404789ff01a600ec91e83e880ef1bdc0be812701f901b6036815902be05343f382610d3e04d2036c14d03121a8c036811f016a03ec1d780ff02e203340bf8163101a01da07fc189029a14fc04640b580da047c35180b50aaa14fc0c4814d121102d60c4817f02c6053405083af016205c405a880d019902d60b1817f0312053405083af016205c40218445019902c6095863300ef1114021406d829a0624351806d02de1ecc0b6406d80da04e2026c0fb01620f9c07f825d0152111403b83cf016a08dc025822d0cee0132080d07f07aa4342006c8b5001903fe0b986528007000c12640fd8006051202fc00300bd03de0b9818480a7000c02940f3873a003200ec003003903be452800c81db000c11c40638006018a02ac00300a900de01b800c81cb000c8cb40e182e6046206cc88b0019033e9ed800c8193))) (q (ReplayFast.packedGroup 5 0x6346178033002a000c96d8019198a06b4014801319ee01e43eb82ab1962326c1b3842d190500560038c47000e00540da8025006a008c0638159000207a41614023800e000c0da8015004a00d40118c59068e006461f86c70f7e31141b282fd070e50dc47888f5189e266c4bb804901e5008e0d680158006005424f8025003200c40c48022802b001c00c8015050e0fa2011c2d500710076008875f0f3a01cc32680fa802b03e4011400d850e3212000c011003a000c003800d029a000400c8025005605741b0833d189e1bdc0da84df03e20054026813a801b000c0a6805f0076006401882d500560d840068cc700b633da006c003029a017c00c802b067a1bdc16a80250302000400681f1041a11a40c98fcb079e07e40259044807700ec00182d5003100ee001814d035a06348898361067a1bdc3df8019002600a402c8c31198e32cc2db823f05fa0d9405588e311221adca458c6b193a1da41364039800e0064623805b1899008e0038c4d0032008c0358c40805f0a6c1bd82ef121100b61ac92db036a06b4403829b1baa00ec01c8781005e039c016403b802206d414d8dd500160d640ac814d25b606b44038039005e021401682491c2a034408b804525f500e61bd800b1c3601fc1784037831207041d6825f07d6145a017c13104c9008696d8189037e0ec401080bf0152139c047402181760104043401f875a06240e08230802f1e4c15986ad03820eb4367891507c20de480d400d8022011a003c021005e00ec0018019007200fc00382d5019e22ac4bb8737002e003402a4007802e00e4003801f005f005c6144007802e308c00c803906e600fc2ef86b5287600dc73a8093000e00bc11180b910fa019a006c019002e00e402785df001a452418883411cea34c415c8d388077005c01c801f81de0a1c610401780a6018c00f80110006006437b8039002e05340304017835a009400c803b031201b4001801900d233443b885af1002151c012803902f6005c631827702b6029c028401f8022000c03186f700a600e402181ad0032009403a80610076062405183ad18c609dc02880a7003e2422021c0630dee014c0bf816300ae00440ce817127824ab402140578072055c655800d035a32f2021c003101200e402785df034222a449680570086029404f84d50ce214942a1833d004a062447e40578072013c2ef81a1115621a421f807100ae0f1c03240578072013c2ef8057093501c601c804f00ae4cf2032c039009e067424480dd004a04cc0c4844722964022031c01900a6018c01c815900ca06b401d8071002e26648a287bf012e32aa038c1ad004a01b606381e9050e) (q (ReplayFast.packedGroup 4 0x4400a80050006006c0c68001003e00dc0e987430f8e005c005400580224b6c001801b0002039c002803d075a1f844844005802a0044001801b01ce1d7c0c68001000a1f1c18792a70f3a157c109802c800b004400a80030036039c3af86ef000a000400487c50ce219ec2af80210865002600880150006006c073875f0dde00140c6800102d602ec05f8009059a0594047801c800f00641b58345071644f4478871519ed000e00880150006001c002818d003200041c181ad105a00a40098023007e00343df87bb0f6a003c50782c3018207a407b80a7018a0e4406980af039e040c06c400f80060064007802b00f2309c0378c60801b004400a800300320014011803f035a004c014882d031a1bdc04185d7001a094401585471ec6445c87f848f01bd00ae0158018801b0054001801100320014011803f0dee020c0c68383035a20b401480130066069c0698001141e00342a38cc7186216dc05780a703d2041c659836505fa2e3c08087d1042a0252006c003002a004400281ad003200a4011803f031a0e0c41680130dee00cc0d38a0f005e445c88c870b0ee20032017c011002a000437c9439238607240174033802a000c2eb8019011605440358033050e32140d28c7c8067000c00c800f036e00ae618806f18d5008e00a81ad0026) (ReplayFast.packedGroup 1 0x4a05640a68015003206340018031000a00040038c690486318a003c019004e01740038cc5198e4654730807a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36476 : (runProg 6 (evenMask 217) (s36476,get4 s36476 0) p36476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h103 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s36476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3115 29) 45),Z7055,(R u1 Z3 1)⟩,⟨Z988,(R (R Z4051 u12 12) u76 76),Z988,Z988⟩,⟨Z1830,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1830,Z1830⟩,⟨(R u80 Z2476 80),Z5667,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z141,Z3382,Z7353,Z141⟩,⟨(R u88 Z1182 88),Z4178,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1973,(R (R Z4970 u12 12) u76 76),Z1973,Z1973⟩,⟨Z2628,Z5964,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3635,Z7770,Z357⟩,⟨(R (R Z1437 u12 12) u20 20),Z4479,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2170,(R (R (R Z5034 u12 12) u76 76) u103 103),Z2170,Z2170⟩,⟨Z2792,Z6352,Z2792,Z2792⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3837,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1594 93),Z4670,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2303 45),Z5452,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3211,Z7100,(R u65 Z28 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z4078 u12 12) u76 76) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1853,(R (R Z4906 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2510 113),(R (R Z5728 u96 96) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3456,Z7523,(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),Z4226,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2032,(R (R Z4986 u12 12) u76 76),Z2032,Z2032⟩,⟨(R u84 Z2673 84),Z6016,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3688,Z7809,(R u65 Z452 65)⟩,⟨(R u29 Z1483 29),(R Z4539 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2210 u59 59),(R (R Z5050 u12 12) u76 76),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z2835,Z6420,Z2835,Z2835⟩⟩,⟨⟨(R Z746 u16 16),Z3877,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1712,Z4724,Z1712,Z1712⟩,⟨(R u109 Z2328 109),Z5489,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2998,Z6770,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3302 128),Z7141,(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),(R (R Z4098 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 Z1873 45),(R (R Z4923 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2528 49),Z5779,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3505,Z7690,Z290⟩,⟨Z1341,Z4335,Z1341,Z1341⟩,⟨Z2049,(R (R (R Z5002 u12 12) u76 76) u96 96),Z2049,Z2049⟩,⟨Z2745,Z6116,Z2745,Z2745⟩⟩,⟨⟨Z503,Z3741,Z503,Z503⟩,⟨(R u29 Z1501 29),Z4604,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2237,Z5155,Z2237,Z2237⟩,⟨(R u128 Z2871 128),Z6536,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z3982 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1761,Z1761⟩,⟨(R u109 Z2360 109),(R Z5540 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u123 Z3045 123),Z6849,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3326,Z7269,(R u1 Z100 1)⟩,⟨Z1146,(R (R Z4117 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1951,(R (R Z4954 u12 12) u76 76),Z1951,Z1951⟩,⟨Z2575,(R Z5829 u103 103),Z2575,Z2575⟩⟩,⟨⟨Z309,Z3581,Z7719,Z309⟩,⟨(R Z1382 u59 59),Z4410,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨(R u109 Z2115 109),(R (R Z5018 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2773,Z6212,Z2773,Z2773⟩⟩,⟨⟨Z550,Z3797,Z550,Z550⟩,⟨(R Z1552 u96 96),(R Z4635 u103 103),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨Z2273,Z5232,Z2273,Z2273⟩,⟨(R u113 Z2927 113),Z6592,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z921 84),(R Z4022 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1813 u103 103),(R (R Z4802 u72 72) u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2398 45),(R Z5604 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u123 Z3080 123),Z6890,(R u123 Z3080 123),(R u123 Z3080 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u109 (R u93 Z3147 93) 109),Z7060,(R u1 Z10 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4056 u12 12) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1834,(R (R Z4858 u72 72) u96 96),Z1834,Z1834⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5682 u103 103),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3395,Z7364,(R (R Z165 u12 12) u20 20)⟩,⟨(R u88 Z1231 88),Z4187,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1983,(R (R Z4974 u12 12) u76 76),Z1983,Z1983⟩,⟨(R Z2650 u20 20),Z5988,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3642,Z7776,(R (R Z377 u16 16) u24 24)⟩,⟨(R u84 Z1454 84),Z4494,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2178,(R (R Z5038 u12 12) u76 76),Z2178,Z2178⟩,⟨Z2796,Z6368,Z2796,Z2796⟩⟩,⟨⟨(R Z692 u16 16),Z3854,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4687,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2313 109),Z5464,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2986,Z6692,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3235 u64 64),Z7104,(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),(R (R Z4083 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,(R (R (R Z4910 u12 12) u76 76) u96 96),Z1857,Z1857⟩,⟨(R u113 Z2514 113),(R Z5736 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z249,Z3463,Z7541,Z249⟩,⟨Z1316,Z4238,Z1316,Z1316⟩,⟨Z2036,(R (R Z4990 u12 12) u76 76),Z2036,Z2036⟩,⟨(R u113 Z2708 113),Z6048,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z3716,Z466,Z466⟩,⟨(R u93 Z1488 93),(R Z4559 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u123 Z2218 123),(R (R Z5054 u12 12) u76 76),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R Z2839 u103 103),Z6436,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z756 80),Z3881,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1735,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1735,Z1735⟩,⟨(R u45 Z2332 45),Z5501,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u123 Z3030 123),Z6809,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 (R Z3312 u96 96) 128),Z7148,(R u65 Z66 65)⟩,⟨(R u88 Z1122 88),(R (R Z4102 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1917 109),(R (R Z4927 u12 12) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2532 49),(R Z5792 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3528,Z7698,(R Z294 u72 72)⟩,⟨Z1349,Z4350,Z1349,Z1349⟩,⟨Z2070,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2070,Z2070⟩,⟨Z2750,Z6132,Z2750,Z2750⟩⟩,⟨⟨(R Z507 u76 76),Z3760,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1505 29),Z4610,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2247,(R Z5171 u103 103),Z2247,Z2247⟩,⟨(R u88 Z2876 88),Z6544,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3994 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R (R Z4757 u72 72) u96 96),Z1770,Z1770⟩,⟨(R u109 Z2364 109),Z5552,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u123 Z3049 123),Z6856,(R u123 Z3049 123),(R u123 Z3049 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,Z7312,(R u1 Z104 1)⟩,⟨Z1167,Z4130,Z1167,Z1167⟩,⟨Z1957,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1957,Z1957⟩,⟨(R u49 Z2587 49),(R Z5835 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z320,Z3591,Z7735,Z320⟩,⟨(R u123 Z1395 123),Z4429,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R u109 Z2128 109),(R (R Z5022 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2777,Z6240,Z2777,Z2777⟩⟩,⟨⟨Z556,Z3813,Z556,Z556⟩,⟨(R u29 Z1556 29),(R Z4642 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2285,Z5275,Z2285,Z2285⟩,⟨Z2946,Z6604,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z925 84),(R Z4030 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1818,(R (R Z4815 u72 72) u96 96),Z1818,Z1818⟩,⟨(R u109 Z2420 109),Z5612,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 (R u123 Z3084 123) 128),Z6951,(R u128 (R u123 Z3084 123) 128),(R u128 (R u123 Z3084 123) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3179 u64 64),Z7065,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4066 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1838,(R (R Z4879 u72 72) u103 103),Z1838,Z1838⟩,⟨(R u49 Z2494 49),Z5693,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3413,Z7370,(R u84 Z183 84)⟩,⟨Z1254,Z4204,Z1254,Z1254⟩,⟨Z1993,(R (R Z4978 u12 12) u76 76),Z1993,Z1993⟩,⟨(R Z2654 u20 20),Z5996,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u1 Z408 1),Z3651,Z7783,(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),(R Z4519 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2183,(R (R Z5042 u12 12) u76 76),Z2183,Z2183⟩,⟨Z2807,Z6380,Z2807,Z2807⟩⟩,⟨⟨(R u80 Z708 80),Z3861,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4698,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2317 109),Z5471,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2990,Z6725,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u123 Z3244 123) 128),Z7124,(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R Z4088 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1861,(R (R Z4914 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u113 Z2519 113),(R Z5748 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z262,Z3489,Z7580,Z262⟩,⟨Z1327,Z4248,Z1327,Z1327⟩,⟨Z2040,(R (R (R Z4994 u12 12) u76 76) u103 103),Z2040,Z2040⟩,⟨(R u113 Z2720 113),Z6072,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z479,Z3725,Z479,Z479⟩,⟨(R u93 Z1493 93),Z4587,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u123 Z2225 123),Z5102,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨Z2846,Z6504,Z2846,Z2846⟩⟩,⟨⟨Z776,Z3885,Z776,Z776⟩,⟨Z1751,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1751,Z1751⟩,⟨(R u45 Z2336 45),(R Z5521 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u123 Z3034 123),Z6832,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u128 (R Z3316 u96 96) 128),Z7175,(R u65 Z70 65)⟩,⟨Z1128,(R (R Z4107 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1937,(R (R Z4931 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2552 113),Z5806,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3536,Z7705,(R Z299 u72 72)⟩,⟨Z1356,Z4366,Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R (R Z5010 u12 12) u76 76) u96 96),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2757,Z6148,Z2757,Z2757⟩⟩,⟨⟨Z512,Z3764,Z512,Z512⟩,⟨(R u29 Z1509 29),Z4618,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2256,Z5184,Z2256,Z2256⟩,⟨(R u88 Z2882 88),Z6560,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z883,(R Z4010 u72 72),Z883,Z883⟩,⟨Z1787,(R Z4766 u72 72),Z1787,Z1787⟩,⟨(R u45 Z2384 45),(R Z5563 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3066,Z6860,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z7324,(R u65 Z118 65)⟩,⟨(R Z1172 u24 24),Z4152,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1963,(R (R Z4962 u12 12) u76 76),Z1963,Z1963⟩,⟨(R u123 (R u113 Z2603 113) 123),Z5847,(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z343,Z3615,Z7743,Z343⟩,⟨(R u123 Z1404 123),(R Z4440 u103 103),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2150,(R (R Z5026 u12 12) u76 76),Z2150,Z2150⟩,⟨Z2782,Z6256,Z2782,Z2782⟩⟩,⟨⟨(R Z561 u76 76),Z3825,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1566 29),Z4654,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2292 u76 76),Z5302,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2958,Z6620,Z2958,Z2958⟩⟩,⟨⟨Z936,(R Z4038 u72 72),Z936,Z936⟩,⟨Z1822,(R (R Z4830 u72 72) u103 103),Z1822,Z1822⟩,⟨(R Z2456 u64 64),Z5616,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u123 Z3088 123),Z7009,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3195 128),Z7096,(R u65 Z24 65)⟩,⟨(R u84 Z1035 84),(R (R Z4072 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1848,(R Z4887 u72 72),Z1848,Z1848⟩,⟨(R u113 Z2506 113),(R Z5712 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3427,Z7374,(R u65 Z221 65)⟩,⟨(R u29 Z1267 29),Z4218,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2000,(R (R Z4982 u12 12) u76 76),Z2000,Z2000⟩,⟨(R u84 Z2667 84),Z6004,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z440 65),Z3677,Z7800,(R u65 Z440 65)⟩,⟨(R u29 Z1474 29),(R Z4527 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2187,(R (R Z5046 u12 12) u76 76),Z2187,Z2187⟩,⟨Z2818,Z6408,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z712 80),Z3873,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4710,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2323 109),(R Z5483 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z6743,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3295 128),Z7137,(R u1 Z41 1)⟩,⟨Z1102,(R (R Z4094 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1868,(R (R Z4918 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2524 49),(R Z5762 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z272,Z3498,Z7606,Z272⟩,⟨Z1333,Z4318,Z1333,Z1333⟩,⟨Z2045,(R (R Z4998 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2736,Z6088,Z2736,Z2736⟩⟩,⟨⟨Z491,Z3733,Z491,Z491⟩,⟨(R u93 Z1497 93),Z4596,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u123 Z2232 123),Z5113,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6520,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R (R Z3975 u12 12) u72 72) u76 76),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1755,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1755,Z1755⟩,⟨(R u109 Z2356 109),Z5528,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u123 Z3041 123),Z6842,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3320,Z7239,(R u1 Z90 1)⟩,⟨(R u88 Z1135 88),(R (R Z4112 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1946,(R (R Z4935 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2556 113),(R Z5820 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3564,Z7709,Z305⟩,⟨Z1360,Z4387,Z1360,Z1360⟩,⟨(R u45 Z2089 45),(R (R Z5014 u12 12) u76 76),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2768,Z6192,Z2768,Z2768⟩⟩,⟨⟨(R Z533 u12 12),Z3773,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1533 93),(R Z4627 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2268 u12 12),Z5212,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6578,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4015 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,(R (R Z4773 u72 72) u96 96),Z1800,Z1800⟩,⟨(R u45 Z2394 45),Z5578,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3074 u59 59) u64 64),Z6866,(R (R Z3074 u59 59) u64 64),(R (R Z3074 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,Z7328,(R u65 Z128 65)⟩,⟨(R u88 Z1178 88),Z4162,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1968,(R (R Z4966 u12 12) u76 76),Z1968,Z1968⟩,⟨(R u113 Z2614 113),Z5868,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3619,Z7749,(R (R Z350 u72 72) u103 103)⟩,⟨Z1414,Z4458,Z1414,Z1414⟩,⟨Z2157,(R (R (R Z5030 u12 12) u76 76) u103 103),Z2157,Z2157⟩,⟨Z2786,Z6272,Z2786,Z2786⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3830,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z4660,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),Z5433,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2965,Z6640,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z967 84),(R Z4044 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1826,(R Z4836 u72 72),Z1826,Z1826⟩,⟨(R (R Z2460 u16 16) u64 64),Z5648,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3095 128),Z7040,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3121 29) 45),Z7057,(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4052 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1831,(R (R Z4852 u72 72) u96 96),Z1831,Z1831⟩,⟨(R u128 (R u80 Z2477 80) 128),Z5670,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z148,Z3385,Z7354,Z148⟩,⟨(R u88 Z1184 88),Z4180,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1974,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1974,Z1974⟩,⟨Z2633,Z5968,Z2633,Z2633⟩⟩,⟨⟨Z360,Z3637,Z7771,Z360⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4482 u103 103),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2171,(R (R (R Z5035 u12 12) u76 76) u103 103),Z2171,Z2171⟩,⟨Z2793,Z6360,Z2793,Z2793⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3840,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1595 93),Z4675,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2305 45),(R (R Z5456 u96 96) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2982,Z6664,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3232 u59 59) u64 64),Z7101,(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),(R (R (R Z4079 u12 12) u76 76) u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1854,(R (R Z4907 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2511 113),(R (R Z5730 u96 96) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3458,Z7531,(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),Z4228,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2033,(R (R Z4987 u12 12) u76 76),Z2033,Z2033⟩,⟨(R u84 Z2674 84),Z6020,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z455,Z3708,Z7818,Z455⟩,⟨(R u93 Z1484 93),(R Z4543 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2211,(R (R Z5051 u12 12) u76 76),Z2211,Z2211⟩,⟨(R Z2836 u103 103),Z6424,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z747 u16 16),Z3878,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,Z4728,Z1723,Z1723⟩,⟨Z2329,Z5493,Z2329,Z2329⟩,⟨(R u123 Z3026 123),Z6771,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 Z3304 128),Z7145,(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),(R (R Z4099 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1885 45),(R (R Z4924 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2529 49),Z5784,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3506,Z7691,Z291⟩,⟨Z1342,(R Z4338 u103 103),Z1342,Z1342⟩,⟨Z2050,(R (R (R Z5003 u12 12) u76 76) u96 96),Z2050,Z2050⟩,⟨Z2747,Z6118,Z2747,Z2747⟩⟩,⟨⟨Z504,Z3756,Z504,Z504⟩,⟨(R u29 Z1502 29),Z4606,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2242,Z5158,Z2242,Z2242⟩,⟨(R u88 Z2873 88),Z6540,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z3983 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1762,Z1762⟩,⟨(R u109 Z2361 109),(R Z5541 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u123 Z3046 123),Z6850,(R u123 Z3046 123),(R u123 Z3046 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3327,Z7279,(R u1 Z101 1)⟩,⟨Z1148,(R (R Z4118 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1953,(R (R (R Z4955 u12 12) u76 76) u96 96),Z1953,Z1953⟩,⟨(R u49 Z2576 49),(R Z5830 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z310,Z3585,Z7723,Z310⟩,⟨(R Z1383 u59 59),Z4414,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨(R u109 Z2116 109),(R (R Z5019 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2774,Z6216,Z2774,Z2774⟩⟩,⟨⟨Z551,Z3799,Z551,Z551⟩,⟨Z1553,(R Z4636 u103 103),Z1553,Z1553⟩,⟨Z2279,Z5234,Z2279,Z2279⟩,⟨(R u123 (R u113 Z2933 113) 123),Z6601,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u84 Z922 84),(R Z4023 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1814 u103 103),(R Z4803 u72 72),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2409 109),(R Z5609 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u123 Z3081 123),Z6893,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u109 (R u93 Z3150 93) 109),Z7061,(R u1 Z11 1)⟩,⟨(R u84 Z1024 84),(R (R Z4062 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1835,(R Z4859 u72 72),Z1835,Z1835⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5683 u103 103),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3397,Z7365,(R (R Z166 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4194,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1984,(R (R Z4975 u12 12) u76 76),Z1984,Z1984⟩,⟨(R Z2651 u20 20),Z5990,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3644,Z7777,(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1462 u76 76) u96 96),Z4496,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨Z2179,(R (R Z5039 u12 12) u76 76),Z2179,Z2179⟩,⟨Z2797,Z6370,Z2797,Z2797⟩⟩,⟨⟨(R Z694 u16 16),Z3858,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4688,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2314 109),(R Z5465 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2987,Z6720,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3237 u59 59),Z7119,(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R (R Z4084 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1858,(R (R Z4911 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2515 113),(R Z5743 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z250,Z3464,Z7542,Z250⟩,⟨Z1321,Z4244,Z1321,Z1321⟩,⟨Z2037,(R (R (R Z4991 u12 12) u76 76) u96 96),Z2037,Z2037⟩,⟨(R u113 Z2713 113),Z6052,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z469,Z3718,Z469,Z469⟩,⟨(R u93 Z1489 93),Z4570,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2220,(R (R Z5055 u12 12) u76 76),Z2220,Z2220⟩,⟨Z2840,Z6440,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z757 80),Z3882,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1736,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1736,Z1736⟩,⟨(R u45 Z2333 45),Z5502,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u123 Z3031 123),Z6810,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u128 (R Z3313 u96 96) 128),Z7149,(R u65 Z67 65)⟩,⟨(R u88 Z1124 88),(R (R Z4103 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1920 u103 103),(R (R Z4928 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2549 113),(R Z5793 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3531,Z7699,(R Z295 u72 72)⟩,⟨Z1353,Z4352,Z1353,Z1353⟩,⟨Z2073,(R (R (R Z5007 u12 12) u76 76) u96 96),Z2073,Z2073⟩,⟨Z2754,Z6134,Z2754,Z2754⟩⟩,⟨⟨(R Z508 u76 76),Z3761,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1506 29),Z4611,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2248,Z5173,Z2248,Z2248⟩,⟨(R u128 Z2877 128),Z6548,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3998 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z4758 u72 72),Z1782,Z1782⟩,⟨(R u109 Z2365 109),Z5554,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u123 Z3050 123),Z6857,(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z7321,(R u65 Z115 65)⟩,⟨(R Z1169 u24 24),Z4134,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1960,(R (R Z4959 u12 12) u76 76),Z1960,Z1960⟩,⟨(R u49 Z2588 49),(R Z5836 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z321,Z3595,Z7738,Z321⟩,⟨(R u123 Z1396 123),Z4434,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2133,(R (R Z5023 u12 12) u76 76),Z2133,Z2133⟩,⟨Z2778,Z6242,Z2778,Z2778⟩⟩,⟨⟨Z557,Z3817,Z557,Z557⟩,⟨(R u29 Z1557 29),(R Z4644 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2289,Z5279,Z2289,Z2289⟩,⟨Z2949,Z6606,Z2949,Z2949⟩⟩,⟨⟨Z926,(R Z4034 u72 72),Z926,Z926⟩,⟨Z1819,(R Z4819 u72 72),Z1819,Z1819⟩,⟨(R u109 Z2421 109),Z5613,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u128 (R u123 Z3085 123) 128),Z6960,(R u128 (R u123 Z3085 123) 128),(R u128 (R u123 Z3085 123) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3180 u64 64),Z7082,(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4067 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1845,(R (R Z4880 u72 72) u103 103),Z1845,Z1845⟩,⟨(R u49 Z2496 49),Z5697,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3417,Z7371,(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z4206,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,(R (R Z4979 u12 12) u76 76),Z1996,Z1996⟩,⟨Z2660,Z5998,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z415 1),Z3671,Z7797,(R u1 Z415 1)⟩,⟨(R u29 Z1471 29),(R (R Z4522 u96 96) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2184,(R (R Z5043 u12 12) u76 76),Z2184,Z2184⟩,⟨Z2810,Z6384,Z2810,Z2810⟩⟩,⟨⟨(R u80 Z709 80),Z3864,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2319 109),Z5472,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,Z6726,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3291 128),Z7125,(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R (R (R Z4090 u12 12) u76 76) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1865,(R (R Z4915 u12 12) u76 76),Z1865,Z1865⟩,⟨(R u113 Z2521 113),(R Z5753 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3491,Z7589,Z263⟩,⟨Z1328,Z4250,Z1328,Z1328⟩,⟨Z2042,(R (R Z4995 u12 12) u76 76),Z2042,Z2042⟩,⟨(R u113 Z2726 113),Z6076,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3726,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1494 93),(R Z4591 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u123 Z2229 123),(R Z5107 u103 103),(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z2852,Z6508,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z807 80),Z3886,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1752,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z1752,Z1752⟩,⟨(R u45 Z2337 45),Z5522,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u123 Z3035 123),Z6839,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,Z7180,(R u65 Z71 65)⟩,⟨(R u88 Z1132 88),(R (R Z4108 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1940,(R (R Z4932 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2553 113),Z5807,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3540,Z7706,Z300⟩,⟨Z1357,Z4370,Z1357,Z1357⟩,⟨(R Z2082 u72 72),(R (R (R Z5011 u12 12) u76 76) u96 96),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2759,Z6156,Z2759,Z2759⟩⟩,⟨⟨Z525,Z3765,Z525,Z525⟩,⟨(R u29 Z1510 29),Z4619,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2259,Z5189,Z2259,Z2259⟩,⟨(R u128 Z2883 128),Z6572,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z900,(R Z4011 u72 72),Z900,Z900⟩,⟨Z1788,(R Z4767 u72 72),Z1788,Z1788⟩,⟨(R u45 Z2385 45),(R Z5564 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3067,Z6863,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,Z7325,(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),Z4155,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1964,(R (R Z4963 u12 12) u76 76),Z1964,Z1964⟩,⟨(R u113 Z2604 113),Z5851,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3616,Z7744,(R Z347 u72 72)⟩,⟨(R u123 Z1406 123),Z4442,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2151,(R (R Z5027 u12 12) u76 76),Z2151,Z2151⟩,⟨Z2783,Z6260,Z2783,Z2783⟩⟩,⟨⟨(R Z562 u76 76),Z3826,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1567 29),Z4655,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2293 u76 76),Z5311,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2959,Z6630,Z2959,Z2959⟩⟩,⟨⟨(R Z957 u20 20),(R Z4040 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1823,(R Z4831 u72 72),Z1823,Z1823⟩,⟨(R Z2457 u16 16),Z5618,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3089 128),Z7010,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3197 128),Z7097,(R u65 Z25 65)⟩,⟨(R u84 Z1039 84),(R (R Z4074 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1849,(R Z4888 u72 72),Z1849,Z1849⟩,⟨(R u113 Z2507 113),(R Z5720 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3451,Z7493,(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),(R Z4222 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2001,(R (R (R Z4983 u12 12) u76 76) u103 103),Z2001,Z2001⟩,⟨(R u84 Z2669 84),Z6006,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z441 65),Z3679,Z7803,(R u65 Z441 65)⟩,⟨(R u29 Z1475 29),(R Z4531 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2188,(R (R Z5047 u12 12) u76 76),Z2188,Z2188⟩,⟨Z2828,Z6412,Z2828,Z2828⟩⟩,⟨⟨Z722,Z3874,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4711,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2324 109),(R Z5484 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2995,Z6756,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 Z3296 128),Z7138,(R u1 Z42 1)⟩,⟨Z1105,(R (R Z4095 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1869,(R (R Z4919 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2525 49),(R Z5763 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3500,Z7607,Z281⟩,⟨Z1335,Z4322,Z1335,Z1335⟩,⟨Z2046,(R (R Z4999 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2737,Z6092,Z2737,Z2737⟩⟩,⟨⟨Z492,Z3735,Z492,Z492⟩,⟨(R u93 Z1498 93),Z4599,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2233,Z5114,Z2233,Z2233⟩,⟨Z2867,Z6524,Z2867,Z2867⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R (R Z3976 u12 12) u72 72) u76 76),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨Z1756,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1756,Z1756⟩,⟨(R u109 Z2357 109),Z5531,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u123 Z3042 123),Z6843,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,Z7240,(R u1 Z91 1)⟩,⟨(R u88 Z1137 88),(R (R Z4114 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1947,(R (R Z4936 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u113 Z2557 113),(R Z5822 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z306,Z3566,Z7712,Z306⟩,⟨Z1362,(R Z4390 u103 103),Z1362,Z1362⟩,⟨(R u45 Z2090 45),(R (R Z5015 u12 12) u76 76),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2769,Z6200,Z2769,Z2769⟩⟩,⟨⟨(R Z534 u12 12),Z3774,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1534 93),(R Z4628 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2269,Z5216,Z2269,Z2269⟩,⟨Z2893,Z6580,Z2893,Z2893⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4018 u72 72) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1801,(R (R Z4776 u72 72) u103 103),Z1801,Z1801⟩,⟨(R u45 Z2395 45),Z5580,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3075 u59 59) u64 64),Z6869,(R (R Z3075 u59 59) u64 64),(R (R Z3075 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,Z7329,(R u65 Z129 65)⟩,⟨(R u88 Z1179 88),Z4164,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1969,(R (R Z4967 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u123 (R u113 Z2615 113) 123),Z5874,(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3620,Z7751,(R (R Z351 u72 72) u103 103)⟩,⟨Z1417,Z4464,Z1417,Z1417⟩,⟨Z2158,(R (R (R Z5031 u12 12) u76 76) u103 103),Z2158,Z2158⟩,⟨Z2787,Z6276,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3831,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z4662,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2299 45),Z5436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2970,Z6641,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z968 84),(R Z4046 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1827,(R Z4842 u72 72),Z1827,Z1827⟩,⟨(R (R Z2461 u16 16) u64 64),Z5649,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u128 Z3096 128),Z7044,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u45 (R u29 Z3124 29) 45),Z7058,(R u1 Z7 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4054 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1832,(R (R Z4855 u72 72) u96 96),Z1832,Z1832⟩,⟨(R u128 Z2478 128),Z5671,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3392,Z7362,(R (R Z162 u12 12) u20 20)⟩,⟨Z1200,Z4183,Z1200,Z1200⟩,⟨Z1975,(R (R Z4972 u12 12) u76 76),Z1975,Z1975⟩,⟨Z2645,Z5976,Z2645,Z2645⟩⟩,⟨⟨Z366,Z3639,Z7772,Z366⟩,⟨(R u84 Z1441 84),(R Z4483 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2176,(R (R Z5036 u12 12) u76 76),Z2176,Z2176⟩,⟨Z2794,Z6364,Z2794,Z2794⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3847,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4679,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2306 45),(R Z5457 u96 96),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2984,Z6676,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3233 u59 59) u64 64),Z7102,(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1855,(R (R Z4908 u12 12) u76 76),Z1855,Z1855⟩,⟨(R u113 Z2512 113),(R Z5733 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3460,Z7539,Z244⟩,⟨Z1304,Z4232,Z1304,Z1304⟩,⟨Z2034,(R (R Z4988 u12 12) u76 76),Z2034,Z2034⟩,⟨Z2675,Z6036,Z2675,Z2675⟩⟩,⟨⟨Z459,Z3710,Z7819,Z459⟩,⟨(R u93 Z1485 93),(R Z4546 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2212 u59 59),(R (R Z5052 u12 12) u76 76),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z2837 u103 103),Z6428,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),Z3879,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1733,Z4730,Z1733,Z1733⟩,⟨(R u45 Z2330 45),Z5499,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u123 Z3028 123),Z6798,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 Z3307 128),Z7146,(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),(R (R Z4100 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z4925 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2530 49),(R Z5790 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3524,Z7694,Z292⟩,⟨Z1343,Z4342,Z1343,Z1343⟩,⟨Z2067,(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),Z2067,Z2067⟩,⟨Z2748,Z6120,Z2748,Z2748⟩⟩,⟨⟨Z505,Z3758,Z505,Z505⟩,⟨(R u29 Z1503 29),Z4607,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2243,Z5160,Z2243,Z2243⟩,⟨(R u128 Z2874 128),Z6541,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z3984 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1763,Z1763⟩,⟨(R u109 Z2362 109),(R Z5543 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u123 Z3047 123),Z6851,(R u123 Z3047 123),(R u123 Z3047 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3328,Z7307,(R u1 Z102 1)⟩,⟨Z1161,(R (R Z4119 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1954,(R (R Z4956 u12 12) u76 76),Z1954,Z1954⟩,⟨(R u49 Z2578 49),(R Z5831 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z315,Z3586,Z7733,Z315⟩,⟨(R Z1386 u59 59),Z4418,(R Z1386 u59 59),(R Z1386 u59 59)⟩,⟨(R u109 Z2121 109),(R (R Z5020 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2775,Z6220,Z2775,Z2775⟩⟩,⟨⟨Z554,Z3800,Z554,Z554⟩,⟨(R u29 Z1554 29),(R Z4638 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2280,Z5257,Z2280,Z2280⟩,⟨(R u123 (R u113 Z2934 113) 123),Z6602,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4027 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1815,(R Z4804 u72 72),Z1815,Z1815⟩,⟨(R u109 Z2411 109),Z5610,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u123 Z3082 123),Z6907,(R u123 Z3082 123),(R u123 Z3082 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3151 93) 109),Z7062,(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),(R (R Z4063 u12 12) u76 76),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1836,(R (R Z4860 u72 72) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2490 49),(R Z5685 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3399,Z7366,(R (R Z167 u12 12) u20 20)⟩,⟨(R u88 (R u84 Z1240 84) 88),Z4198,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1987,(R (R Z4976 u12 12) u76 76),Z1987,Z1987⟩,⟨(R Z2652 u20 20),Z5992,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3647,Z7778,(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z4498,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2180,(R (R Z5040 u12 12) u76 76),Z2180,Z2180⟩,⟨Z2803,Z6372,Z2803,Z2803⟩⟩,⟨⟨(R Z695 u16 16),Z3859,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4694,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2315 109),Z5466,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2988,Z6723,Z2988,Z2988⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u123 Z3242 123) 128),Z7120,Z35⟩,⟨(R u93 Z1077 93),(R (R Z4086 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1859,(R (R Z4912 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z5744 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z258,Z3465,Z7543,Z258⟩,⟨Z1322,Z4246,Z1322,Z1322⟩,⟨Z2038,(R (R Z4992 u12 12) u76 76),Z2038,Z2038⟩,⟨(R u113 Z2714 113),Z6060,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z3719,Z476,Z476⟩,⟨(R u93 Z1490 93),Z4576,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u123 Z2223 123),(R (R Z5056 u12 12) u76 76),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨Z2841,Z6496,Z2841,Z2841⟩⟩,⟨⟨(R u80 Z758 80),Z3883,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1749,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1749,Z1749⟩,⟨(R u45 Z2334 45),Z5503,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u123 Z3032 123),Z6813,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u128 (R Z3314 u96 96) 128),Z7152,(R u65 Z68 65)⟩,⟨(R u88 Z1125 88),(R (R Z4104 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2550 113),Z5797,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3533,Z7701,(R Z296 u72 72)⟩,⟨Z1354,Z4354,Z1354,Z1354⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5008 u12 12) u76 76) u96 96),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2755,Z6136,Z2755,Z2755⟩⟩,⟨⟨(R Z509 u76 76),Z3762,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1507 29),Z4615,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2250,Z5177,Z2250,Z2250⟩,⟨(R u88 Z2879 88),Z6552,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4006 u72 72) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1783,(R Z4761 u72 72),Z1783,Z1783⟩,⟨Z2382,(R Z5561 u103 103),Z2382,Z2382⟩,⟨(R u123 Z3051 123),Z6858,(R u123 Z3051 123),(R u123 Z3051 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,Z7322,(R u65 Z116 65)⟩,⟨(R Z1170 u24 24),Z4138,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1961,(R (R Z4960 u12 12) u76 76),Z1961,Z1961⟩,⟨(R u49 Z2591 49),(R Z5837 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z323,Z3613,Z7741,Z323⟩,⟨(R u123 Z1401 123),Z4435,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2136,(R (R Z5024 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2779,Z6244,Z2779,Z2779⟩⟩,⟨⟨(R Z559 u76 76),Z3818,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1564 29),(R Z4646 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2290 u76 76),(R Z5286 u103 103),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2952,Z6608,Z2952,Z2952⟩⟩,⟨⟨Z927,(R Z4035 u72 72),Z927,Z927⟩,⟨Z1820,(R Z4823 u72 72),Z1820,Z1820⟩,⟨(R u109 Z2424 109),Z5614,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u123 Z3086 123),Z6984,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3181 u64 64),Z7086,(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4070 u12 12) u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1846,(R (R Z4881 u72 72) u103 103),Z1846,Z1846⟩,⟨(R u49 Z2497 49),Z5698,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z194,Z3418,Z7372,Z194⟩,⟨(R u29 Z1260 29),(R Z4210 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1998,(R (R (R Z4980 u12 12) u76 76) u96 96),Z1998,Z1998⟩,⟨(R u84 Z2664 84),Z6000,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z429,Z3672,Z7798,Z429⟩,⟨(R u29 Z1472 29),(R (R Z4523 u96 96) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2185,(R (R Z5044 u12 12) u76 76),Z2185,Z2185⟩,⟨Z2813,Z6388,Z2813,Z2813⟩⟩,⟨⟨(R u80 Z710 80),Z3866,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4706,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2320 109),Z5476,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,Z6737,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3292 128),Z7128,(R u1 Z39 1)⟩,⟨Z1091,(R (R (R Z4091 u12 12) u76 76) u103 103),Z1091,Z1091⟩,⟨Z1866,(R (R Z4916 u12 12) u76 76),Z1866,Z1866⟩,⟨Z2522,Z5759,Z2522,Z2522⟩⟩,⟨⟨Z267,Z3495,Z7597,Z267⟩,⟨Z1329,Z4251,Z1329,Z1329⟩,⟨Z2043,(R (R Z4996 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2731,Z6080,Z2731,Z2731⟩⟩,⟨⟨(R Z481 u12 12),Z3729,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1495 93),(R Z4592 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2230,Z5108,Z2230,Z2230⟩,⟨(R (R Z2864 u24 24) u64 64),Z6512,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R Z3899 u12 12) u76 76),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨Z1753,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1753,Z1753⟩,⟨(R u45 Z2338 45),Z5526,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u123 Z3037 123),Z6840,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩⟩,⟨⟨⟨Z88,Z3318,Z7207,Z88⟩,⟨(R u88 Z1133 88),(R (R Z4110 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1943,(R (R Z4933 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2554 113),Z5808,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z303,Z3542,Z7707,Z303⟩,⟨Z1358,(R Z4378 u96 96),Z1358,Z1358⟩,⟨Z2083,(R (R Z5012 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2763,Z6180,Z2763,Z2763⟩⟩,⟨⟨Z530,Z3767,Z530,Z530⟩,⟨(R u93 Z1531 93),(R Z4623 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2266 u12 12),Z5191,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6574,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨Z901,(R Z4012 u72 72),Z901,Z901⟩,⟨Z1789,(R Z4770 u72 72),Z1789,Z1789⟩,⟨(R u45 Z2386 45),Z5567,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3068,Z6864,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,Z7326,(R u65 Z126 65)⟩,⟨(R u88 Z1175 88),(R Z4158 u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1966,(R (R Z4964 u12 12) u76 76),Z1966,Z1966⟩,⟨(R u123 (R u113 Z2612 113) 123),Z5863,(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3617,Z7745,(R (R Z348 u72 72) u103 103)⟩,⟨Z1407,Z4450,Z1407,Z1407⟩,⟨Z2152,(R (R Z5028 u12 12) u76 76),Z2152,Z2152⟩,⟨Z2784,Z6264,Z2784,Z2784⟩⟩,⟨⟨(R Z563 u76 76),Z3827,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),Z4658,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2294 u76 76),Z5424,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2962,Z6632,Z2962,Z2962⟩⟩,⟨⟨(R Z959 u20 20),(R Z4042 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1824,(R Z4834 u72 72),Z1824,Z1824⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5628 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3090 128),Z7013,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3200 128),Z7098,(R u65 Z26 65)⟩,⟨Z1042,(R (R Z4075 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1850,(R Z4901 u72 72),Z1850,Z1850⟩,⟨(R u113 Z2508 113),(R (R Z5725 u96 96) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3452,Z7512,(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),(R Z4223 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2002,(R (R Z4984 u12 12) u76 76),Z2002,Z2002⟩,⟨(R u84 Z2670 84),Z6008,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3680,Z7804,(R u65 Z446 65)⟩,⟨(R u29 Z1476 29),(R Z4534 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2189,(R (R Z5048 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2831,Z6416,Z2831,Z2831⟩⟩,⟨⟨Z724,Z3875,Z724,Z724⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4714,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2325 109),(R Z5485 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2996,Z6757,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 Z3298 128),Z7139,(R u1 Z43 1)⟩,⟨Z1114,(R (R Z4096 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1870,(R (R Z4920 u12 12) u76 76),Z1870,Z1870⟩,⟨(R u49 Z2526 49),(R Z5764 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z282,Z3501,Z7688,Z282⟩,⟨Z1336,(R Z4326 u96 96),Z1336,Z1336⟩,⟨Z2047,(R (R Z5000 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2738,Z6104,Z2738,Z2738⟩⟩,⟨⟨Z495,Z3737,Z495,Z495⟩,⟨(R u93 Z1499 93),Z4602,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u123 Z2234 123),(R Z5146 u96 96),(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u128 Z2868 128),Z6533,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R Z3978 u72 72),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨Z1759,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1759,Z1759⟩,⟨(R u109 Z2358 109),(R Z5535 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u123 Z3043 123),Z6845,(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3324,Z7244,(R u1 Z92 1)⟩,⟨Z1139,(R (R Z4115 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1948,(R (R Z4952 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2558 113),(R Z5823 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z307,Z3572,Z7715,Z307⟩,⟨Z1368,Z4394,Z1368,Z1368⟩,⟨(R u45 Z2095 45),(R (R Z5016 u12 12) u76 76),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2770,Z6204,Z2770,Z2770⟩⟩,⟨⟨(R Z536 u12 12),Z3793,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1535 93),(R Z4630 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2270,Z5219,Z2270,Z2270⟩,⟨(R Z2916 u59 59),Z6584,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z908,(R (R Z4019 u72 72) u103 103),Z908,Z908⟩,⟨Z1811,(R Z4781 u72 72),Z1811,Z1811⟩,⟨(R u45 Z2396 45),Z5588,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3077 u59 59) u64 64),Z6871,(R (R Z3077 u59 59) u64 64),(R (R Z3077 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3373,Z7344,(R u65 Z130 65)⟩,⟨(R u88 Z1180 88),Z4170,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1971,(R (R (R Z4968 u12 12) u76 76) u96 96),Z1971,Z1971⟩,⟨(R u123 (R u113 Z2616 113) 123),Z5956,(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨(R Z352 u103 103),Z3632,Z7754,(R Z352 u103 103)⟩,⟨Z1420,Z4466,Z1420,Z1420⟩,⟨Z2159,(R (R (R Z5032 u12 12) u76 76) u103 103),Z2159,Z2159⟩,⟨Z2790,Z6280,Z2790,Z2790⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3832,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1592 93),Z4667,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2300 45),Z5441,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2975,Z6644,Z2975,Z2975⟩⟩,⟨⟨(R u84 Z970 84),(R Z4047 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,(R Z4847 u72 72),Z1828,Z1828⟩,⟨(R u80 Z2470 80),(R Z5658 u96 96),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3097 128),Z7047,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 (R u93 Z3141 93) 109),Z7059,(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4055 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1833,(R (R Z4857 u72 72) u96 96),Z1833,Z1833⟩,⟨(R u80 Z2479 80),Z5675,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R Z164 u20 20),Z3393,Z7363,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4186,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1976,(R (R Z4973 u12 12) u76 76),Z1976,Z1976⟩,⟨Z2649,Z5980,Z2649,Z2649⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3641,Z7773,(R (R Z374 u16 16) u24 24)⟩,⟨Z1443,(R Z4484 u103 103),Z1443,Z1443⟩,⟨Z2177,(R (R Z5037 u12 12) u76 76),Z2177,Z2177⟩,⟨Z2795,Z6366,Z2795,Z2795⟩⟩,⟨⟨Z671,Z3848,Z671,Z671⟩,⟨(R (R Z1628 u24 24) u64 64),Z4686,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2312 45),(R Z5459 u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2985,Z6680,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3234 u59 59) u64 64),Z7103,(R u65 Z31 65)⟩,⟨Z1065,(R (R Z4082 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1856,(R (R Z4909 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u113 Z2513 113),(R Z5734 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3462,Z7540,Z247⟩,⟨Z1307,Z4234,Z1307,Z1307⟩,⟨Z2035,(R (R Z4989 u12 12) u76 76),Z2035,Z2035⟩,⟨(R u49 Z2682 49),Z6040,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z3715,Z7820,Z465⟩,⟨(R u93 Z1486 93),(R Z4550 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2217,(R (R Z5053 u12 12) u76 76),Z2217,Z2217⟩,⟨(R Z2838 u103 103),Z6432,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z755 80),Z3880,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1734,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1734,Z1734⟩,⟨(R u45 Z2331 45),Z5500,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u123 Z3029 123),Z6799,(R u123 Z3029 123),(R u123 Z3029 123)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3311 128),Z7147,(R u65 Z65 65)⟩,⟨(R Z1121 u24 24),(R (R Z4101 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z4926 u12 12) u76 76) u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2531 49),(R Z5791 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3527,Z7697,Z293⟩,⟨Z1345,Z4343,Z1345,Z1345⟩,⟨Z2068,(R (R (R Z5005 u12 12) u76 76) u96 96),Z2068,Z2068⟩,⟨Z2749,Z6128,Z2749,Z2749⟩⟩,⟨⟨(R Z506 u76 76),Z3759,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1504 29),Z4608,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2245,(R Z5168 u103 103),Z2245,Z2245⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6542,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3990 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1765,Z1765⟩,⟨(R u109 Z2363 109),Z5545,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u123 Z3048 123),Z6853,(R u123 Z3048 123),(R u123 Z3048 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,Z7311,(R u1 Z103 1)⟩,⟨Z1166,(R (R Z4120 u12 12) u76 76),Z1166,Z1166⟩,⟨Z1956,(R (R Z4957 u12 12) u76 76),Z1956,Z1956⟩,⟨(R u49 Z2579 49),(R Z5832 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z316,Z3589,Z7734,Z316⟩,⟨(R u123 Z1390 123),(R Z4427 u96 96),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R u109 Z2122 109),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2776,Z6224,Z2776,Z2776⟩⟩,⟨⟨Z555,Z3811,Z555,Z555⟩,⟨(R u29 Z1555 29),(R Z4640 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2282,(R Z5269 u103 103),Z2282,Z2282⟩,⟨(R u113 Z2939 113),Z6603,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4028 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1817 u103 103),(R Z4811 u72 72),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2412 109),Z5611,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u128 (R u123 Z3083 123) 128),Z6911,(R u128 (R u123 Z3083 123) 128),(R u128 (R u123 Z3083 123) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3158,Z7064,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4064 u12 12) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1837,(R Z4864 u72 72),Z1837,Z1837⟩,⟨(R u49 Z2493 49),(R Z5686 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3410,Z7367,(R u84 Z177 84)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z4200,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨Z1989,(R (R Z4977 u12 12) u76 76),Z1989,Z1989⟩,⟨(R Z2653 u20 20),Z5994,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z406,Z3649,Z7779,Z406⟩,⟨(R u29 Z1469 29),Z4510,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2182,(R (R Z5041 u12 12) u76 76),Z2182,Z2182⟩,⟨Z2806,Z6376,Z2806,Z2806⟩⟩,⟨⟨Z696,Z3860,Z696,Z696⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4696,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2316 109),Z5469,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2989,Z6724,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u123 Z3243 123) 128),Z7121,(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),(R (R Z4087 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1860,Z1860⟩,⟨(R u113 Z2518 113),(R Z5746 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z3488,Z7546,Z261⟩,⟨Z1323,Z4247,Z1323,Z1323⟩,⟨Z2039,(R (R Z4993 u12 12) u76 76),Z2039,Z2039⟩,⟨(R u113 Z2719 113),Z6068,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3722,Z478,Z478⟩,⟨(R u93 Z1492 93),Z4584,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2224,Z5097,Z2224,Z2224⟩,⟨Z2843,Z6500,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z759 80),Z3884,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1750,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1750,Z1750⟩,⟨(R u45 Z2335 45),Z5507,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u123 Z3033 123),Z6831,(R u123 Z3033 123),(R u123 Z3033 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u128 (R Z3315 u96 96) 128),Z7155,(R u65 Z69 65)⟩,⟨Z1127,(R (R Z4106 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1936,(R (R Z4930 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2551 113),Z5800,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3534,Z7702,(R Z297 u72 72)⟩,⟨Z1355,Z4362,Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R (R Z5009 u12 12) u76 76) u96 96),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2756,Z6140,Z2756,Z2756⟩⟩,⟨⟨(R Z511 u76 76),Z3763,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1508 29),Z4616,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2254,Z5183,Z2254,Z2254⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6556,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4007 u72 72) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1786,(R Z4765 u72 72),Z1786,Z1786⟩,⟨(R u45 Z2383 45),(R Z5562 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3052,Z6859,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z7323,(R u65 Z117 65)⟩,⟨(R Z1171 u24 24),(R Z4146 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1962,(R (R Z4961 u12 12) u76 76),Z1962,Z1962⟩,⟨(R u113 Z2602 113),Z5843,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3614,Z7742,Z340⟩,⟨(R u123 Z1402 123),(R Z4438 u103 103),(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2144,(R (R Z5025 u12 12) u76 76),Z2144,Z2144⟩,⟨Z2780,Z6252,Z2780,Z2780⟩⟩,⟨⟨(R Z560 u76 76),Z3823,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1565 29),(R Z4647 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2291 u76 76),(R Z5289 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2953,Z6616,Z2953,Z2953⟩⟩,⟨⟨Z934,(R Z4036 u72 72),Z934,Z934⟩,⟨Z1821,(R Z4824 u72 72),Z1821,Z1821⟩,⟨Z2435,Z5615,Z2435,Z2435⟩,⟨(R u123 Z3087 123),Z6985,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3182 u64 64),Z7087,(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4071 u12 12) u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1847,(R Z4886 u72 72),Z1847,Z1847⟩,⟨(R u49 Z2505 49),Z5701,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3422,Z7373,(R u1 Z195 1)⟩,⟨(R u29 Z1261 29),Z4215,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1999,(R (R Z4981 u12 12) u76 76),Z1999,Z1999⟩,⟨Z2666,Z6002,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z434 65),Z3675,Z7799,(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),(R Z4526 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2186,(R (R Z5045 u12 12) u76 76),Z2186,Z2186⟩,⟨Z2815,Z6392,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z711 80),Z3868,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4708,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2322 109),(R Z5481 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,Z6740,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 Z3293 128),Z7129,(R u1 Z40 1)⟩,⟨Z1095,(R (R (R Z4092 u12 12) u76 76) u103 103),Z1095,Z1095⟩,⟨Z1867,(R (R Z4917 u12 12) u76 76),Z1867,Z1867⟩,⟨(R u49 Z2523 49),(R Z5761 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z268,Z3496,Z7605,Z268⟩,⟨Z1330,Z4314,Z1330,Z1330⟩,⟨Z2044,(R (R Z4997 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2734,Z6084,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z3732,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1496 93),Z4595,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u123 Z2231 123),Z5111,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6516,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1754,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1754,Z1754⟩,⟨(R u45 Z2339 45),Z5527,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u123 Z3038 123),Z6841,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3319,Z7221,(R u1 Z89 1)⟩,⟨(R u88 Z1134 88),(R (R Z4111 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1945,(R (R Z4934 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2555 113),Z5810,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z304,Z3543,Z7708,Z304⟩,⟨Z1359,Z4386,Z1359,Z1359⟩,⟨(R u45 Z2084 45),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨Z531,Z3771,Z531,Z531⟩,⟨(R u93 Z1532 93),(R Z4624 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2267 u12 12),Z5192,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u88 Z2885 88),Z6576,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4014 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1799,(R Z4772 u72 72),Z1799,Z1799⟩,⟨(R u45 Z2393 45),Z5577,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3072,Z6865,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z7327,(R u65 Z127 65)⟩,⟨(R u88 Z1177 88),(R Z4159 u103 103),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1967,(R (R Z4965 u12 12) u76 76),Z1967,Z1967⟩,⟨(R u113 Z2613 113),Z5865,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3618,Z7748,(R (R Z349 u72 72) u103 103)⟩,⟨Z1413,Z4454,Z1413,Z1413⟩,⟨Z2156,(R (R (R Z5029 u12 12) u76 76) u103 103),Z2156,Z2156⟩,⟨Z2785,Z6268,Z2785,Z2785⟩⟩,⟨⟨Z564,Z3829,Z564,Z564⟩,⟨(R u29 Z1569 29),Z4659,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2297 45),Z5426,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2964,Z6636,Z2964,Z2964⟩⟩,⟨⟨(R Z960 u20 20),(R Z4043 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1825,(R Z4835 u72 72),Z1825,Z1825⟩,⟨(R (R Z2459 u16 16) u64 64),Z5639,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3091 128),Z7016,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3209,Z7099,(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4077 u12 12) u76 76) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1852,(R Z4903 u72 72),Z1852,Z1852⟩,⟨(R u113 Z2509 113),(R (R Z5727 u96 96) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3455,Z7514,(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R Z4224 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2030,(R (R Z4985 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2671,Z6012,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z447 65),Z3684,Z7805,(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R Z4538 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2198,(R (R Z5049 u12 12) u76 76),Z2198,Z2198⟩,⟨(R Z2834 u103 103),Z6418,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z745 u16 16),Z3876,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4716,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2326 109),(R Z5486 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2997,Z6766,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3301 128),Z7140,(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R Z4097 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,(R (R Z4922 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2527 49),(R Z5766 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z283,Z3503,Z7689,Z283⟩,⟨Z1337,Z4334,Z1337,Z1337⟩,⟨Z2048,(R (R Z5001 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2743,Z6108,Z2743,Z2743⟩⟩,⟨⟨Z502,Z3739,Z502,Z502⟩,⟨Z1500,Z4603,Z1500,Z1500⟩,⟨(R u123 Z2235 123),Z5148,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u88 Z2870 88),Z6534,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z830,(R Z3979 u72 72),Z830,Z830⟩,⟨Z1760,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1760,Z1760⟩,⟨(R u109 Z2359 109),(R Z5537 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u123 Z3044 123),Z6848,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3325,Z7266,(R u1 Z99 1)⟩,⟨Z1140,(R (R Z4116 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1950,(R (R Z4953 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2574,(R Z5828 u103 103),Z2574,Z2574⟩⟩,⟨⟨Z308,Z3575,Z7718,Z308⟩,⟨Z1374,Z4402,Z1374,Z1374⟩,⟨(R u109 Z2110 109),(R (R Z5017 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2772,Z6208,Z2772,Z2772⟩⟩,⟨⟨(R Z537 u12 12),Z3794,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1536 93),(R Z4634 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2271,Z5229,Z2271,Z2271⟩,⟨(R u123 (R u113 Z2921 113) 123),Z6588,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4020 u72 72) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1812 u103 103),(R Z4782 u72 72),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2397 45),(R Z5598 u96 96),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R u123 Z3079 123) 128),Z6874,(R u128 (R u123 Z3079 123) 128),(R u128 (R u123 Z3079 123) 128)⟩⟩⟩,⟨⟨⟨Z139,Z3375,Z7345,Z139⟩,⟨(R u88 Z1181 88),Z4175,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1972,(R (R Z4969 u12 12) u76 76),Z1972,Z1972⟩,⟨(R u113 Z2617 113),Z5960,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3633,Z7769,Z354⟩,⟨Z1426,(R Z4470 u96 96),Z1426,Z1426⟩,⟨Z2164,(R (R (R Z5033 u12 12) u76 76) u103 103),Z2164,Z2164⟩,⟨Z2791,Z6284,Z2791,Z2791⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3833,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1593 93),Z4668,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2301 45),Z5449,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2978,Z6656,Z2978,Z2978⟩⟩,⟨⟨Z979,(R (R Z4050 u12 12) u76 76),Z979,Z979⟩,⟨Z1829,(R (R Z4849 u72 72) u96 96),Z1829,Z1829⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5662 u96 96),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3105,Z7054,Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36476 ok36476)
