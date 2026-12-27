import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s24032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084252365015470014480) (lf 57349) (lf 57349)) (node (lf 105014031999119) (lf 1966192) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276964864197) (lf 1153059506470518852) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1080994218402152620)) (node (node (lf 84122371432581) (lf 9372026932528314974224) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390292621) (lf 7896125297933001785398) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040648847) (lf 8707610875103090622472) (lf 16040648847) (lf 16040648847)) (lf 16577650871)) (node (node (lf 10671480967) (lf 1277980) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 698136016963354636) (lf 16308936883) (lf 16308936883)) (node (lf 1843413) (lf 8707908119275567382548) (lf 1843413) (lf 1843413)) (lf 3178765)) (node (node (lf 7822230220957885309060) (lf 7379517371482252951582) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564861) (lf 1130538756467507222) (lf 1564861) (lf 1564861)) (lf 1990891) (lf 3539285))) (node (node (node (lf 4630585349) (lf 95667175669776) (lf 4630585349) (lf 4630585349)) (node (lf 1946361873) (lf 105564659515436) (lf 1946361873) (lf 1946361873)) (node (lf 40136939708425) (lf 1153059508886437992) (lf 40136939708425) (lf 40136939708425)) (lf 9372026984762366017710)) (node (node (lf 1155085) (lf 7822131139562495524888) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 123158187999296) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079625) (lf 8560172030501967134728) (lf 16175079625) (lf 16175079625)) (lf 2105577)) (node (node (lf 97316511015049) (lf 7084369465202851627036) (lf 97316511015049) (lf 97316511015049)) (node (lf 103915996881045) (lf 1130533258238197772) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827019) (lf 9445777883324803252246) (lf 1827019) (lf 1827019)) (lf 3490077)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 1130538757407031332) (lf 4362575925) (lf 4362575925)) (lf 15638241445) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 7822194185559232315408) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 7896071250339426730030) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 1153059509825962102) (lf 15638012101) (lf 15638012101)) (lf 17248952559)) (node (node (lf 95117487743109) (lf 7379562404179991855128) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959233624260750) (lf 131955623329876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916741) (lf 8781713103371979554824) (lf 14295916741) (lf 14295916741)) (lf 9445881521099197104318)) (node (node (lf 15944596496403) (lf 8855355975473992138780) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015777091751) (lf 1130534357884059662) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 9445624775231123537968) (lf 14832803997) (lf 14832803997)) (lf 3457327)) (node (node (lf 31337759301641) (lf 109962840309806) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341879) (lf 891809493645049904) (lf 8523341879) (lf 8523341879)) (lf 7986798631) (lf 3482023))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (node (lf 126456052433063) (lf 7822284277342989189172) (lf 126456052433063) (lf 126456052433063)) (node (lf 13758980237) (lf 8707529810309797806088) (lf 13758980237) (lf 13758980237)) (lf 13724904574675183108148)) (node (node (lf 17043571204107) (lf 6420178592157042720796) (lf 17043571204107) (lf 17043571204107)) (node (lf 132503030849709) (lf 792718755695558664) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134423) (lf 8707538824106122330132) (lf 14430134423) (lf 14430134423)) (lf 3187075)) (node (node (lf 117108525670547) (lf 109961766567966) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405158271937331252) (lf 1130534358286712852) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17114587295) (lf 9445624786226239815748) (lf 17114587295) (lf 17114587295)) (lf 3506497)) (node (node (lf 237595) (lf 123157516910646) (lf 237595) (lf 237595)) (node (lf 70922862534705) (lf 1062950677531951160) (lf 70922862534705) (lf 70922862534705)) (lf 13282160193960349040712) (lf 3506559)))) (node (node (node (node (lf 1161938600137375748) (lf 85771570872336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 999903581552459918) (lf 7822203208151649861676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026937276964839556) (lf 1130533262130511942) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1957999)) (node (node (lf 900803497552822404) (lf 6346382606463792283672) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915728511117) (lf 7822338327135587500096) (lf 103915728511117) (lf 103915728511117)) (node (lf 1974477) (lf 8560081958509419560968) (lf 1974477) (lf 1974477)) (lf 2023669)) (node (node (lf 9346855575561) (lf 7527046286976412385308) (lf 9346855575561) (lf 9346855575561)) (node (lf 1482805) (lf 1130493675819008012) (lf 1482805) (lf 1482805)) (node (lf 1843401) (lf 7305739397988488773654) (lf 1843401) (lf 1843401)) (lf 3293453)) (node (node (lf 47832447000599) (lf 7379562407478526738462) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056381) (lf 1130500274499485732) (lf 2056381) (lf 2056381)) (lf 7852597349) (lf 3359067))) (node (node (node (lf 4630683653) (lf 109960827043856) (lf 4630683653) (lf 4630683653)) (node (lf 6509797393) (lf 8265060173910305767468) (lf 6509797393) (lf 6509797393)) (node (lf 13490512069) (lf 1130537662727225452) (lf 13490512069) (lf 13490512069)) (lf 62129856946225)) (node (node (lf 42334217707533) (lf 98966247473176) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169870) (lf 139650862661696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 9445615746041636225032) (lf 5839167571) (lf 5839167571)) (lf 1153056760913526968)) (node (node (lf 9731940489) (lf 9371765730346996776988) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 1153006726154289164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056403) (lf 8707755005684329529380) (lf 2056403) (lf 2056403)) (lf 3227941)) (node (node (lf 6715326495144419672198) (lf 131951999451166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094009373) (lf 1130511269750145062) (lf 4094009373) (lf 4094009373)) (lf 16443547845) (lf 3260777))) (node (node (node (lf 2617319431) (lf 7084333429808762830864) (lf 2617319431) (lf 2617319431)) (node (lf 125355869642884) (lf 109962840309806) (lf 125355869642884) (lf 125355869642884)) (node (lf 1646729) (lf 5460875831733246869512) (lf 1646729) (lf 1646729)) (lf 17248952557)) (node (node (lf 112711552868493) (lf 7822320290746845429784) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695688749) (lf 139653010145376) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832804037) (lf 9445804897225986129928) (lf 14832804037) (lf 14832804037)) (lf 70927023743041)) (node (node (lf 29139004497941) (lf 8855392004271011168284) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 738675560972320788) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523620447) (lf 7305793459875714990136) (lf 8523620447) (lf 8523620447)) (lf 3309873)) (node (node (lf 3825410057) (lf 100067638165556) (lf 3825410057) (lf 3825410057)) (node (lf 12953575607) (lf 1062946279485440048) (lf 12953575607) (lf 12953575607)) (lf 15638257863) (lf 3252619))) (node (node (node (lf 13355901063) (lf 8855301925681393827856) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 9371810779537410097204) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 9445399573259522048008) (lf 15906480269) (lf 15906480269)) (lf 1103514964915290292)) (node (node (lf 9961448974183116652550) (lf 7379409283991684235292) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132504104607917) (lf 1130511267736879112) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 7305739396888977145876) (lf 14430036119) (lf 14430036119)) (lf 3260675)) (node (node (lf 117108525703317) (lf 139648580960286) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115288719541) (lf 738675561106538518) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843421) (lf 9445777908613570691140) (lf 1843421) (lf 1843421)) (lf 3195205)) (node (node (lf 1269899) (lf 112163071557696) (lf 1269899) (lf 1269899)) (node (lf 141300197695665) (lf 1130538758749208632) (lf 141300197695665) (lf 141300197695665)) (lf 1080992019110461640) (lf 83572547584016)))) (node (node (node (node (lf 1138823) (lf 7084261372214724771856) (lf 1138823) (lf 1138823)) (node (lf 4362330141) (lf 7822230229749414133804) (lf 4362330141) (lf 4362330141)) (node (lf 12027736550504451858438) (lf 1130538759688732742) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 13503584177088541573166)) (node (node (lf 1006739467) (lf 7526974227183351070744) (lf 1006739467) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 9371864829330008408128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646737) (lf 7305739390291907379208) (lf 1646737) (lf 1646737)) (lf 2023657)) (node (node (lf 26939175854089) (lf 7084333436405832597532) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 1130500272888872972) (lf 64325255864357) (lf 64325255864357)) (node (lf 778315) (lf 8560172038198548529174) (lf 778315) (lf 778315)) (lf 3195157)) (node (node (lf 87421443301523) (lf 105563719991326) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056383) (lf 1130511269615927332) (lf 2056383) (lf 2056383)) (lf 7315693637) (lf 3473761))) (node (node (node (lf 11074084997) (lf 131951059927056) (lf 11074084997) (lf 11074084997)) (node (lf 6510092313) (lf 139649520484396) (lf 6510092313) (lf 6510092313)) (node (lf 15638012103) (lf 1130538762238869612) (lf 15638012103) (lf 15638012103)) (lf 70926084186217)) (node (node (lf 81000834017446539126980612) (lf 131951596797976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 123158724870216) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 9002902895471056437256) (lf 14430134419) (lf 14430134419)) (lf 2056427)) (node (node (lf 1204243) (lf 7896071240443822080028) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 792718756098211854) (lf 1499191) (lf 1499191)) (node (lf 9224371956932425629850) (lf 7305739412282139934768) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 105564659515436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 1130533259983028262) (lf 12685058221) (lf 12685058221)) (lf 7449944167) (lf 3195245))) (node (node (node (lf 4764852231) (lf 7084360451406527102992) (lf 4764852231) (lf 4764852231)) (node (lf 1324087980348203014) (lf 9371900848231422787630) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1679563) (lf 8707502788712033533960) (lf 1679563) (lf 1679563)) (lf 17248952497)) (node (node (lf 112711552966797) (lf 112160387203096) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 1130481580922486792) (lf 35737416605713) (lf 35737416605713)) (node (lf 16443416725) (lf 9076861010750892507148) (lf 16443416725) (lf 16443416725)) (lf 17249067233)) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1130504671472320532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843423) (lf 8707755016679445807160) (lf 1843423) (lf 1843423)) (lf 3211577)) (node (node (lf 10268893333) (lf 116560312827956) (lf 10268893333) (lf 10268893333)) (node (lf 12819292335) (lf 1098975076504469552) (lf 12819292335) (lf 12819292335)) (lf 16040911015) (lf 3187075))) (node (node (node (lf 40133852274697) (lf 7822320286348798918672) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772000427) (lf 139650057355316) (lf 15772000427) (lf 15772000427)) (node (lf 1663175) (lf 8559964864919107715080) (lf 1663175) (lf 1663175)) (lf 13798700558169410289718)) (node (node (lf 9731956875) (lf 94568469331996) (lf 9731956875) (lf 9731956875)) (node (lf 1080969475564880044) (lf 1062934733338279944) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804116066455) (lf 9076626827968315326484) (lf 135804116066455) (lf 135804116066455)) (lf 3449251)) (node (node (lf 117108525670533) (lf 6715398556030482104350) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526455) (lf 1130504671606538262) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 9076843028238220197958) (lf 942181) (lf 942181)) (lf 3162439)) (node (node (lf 103914386137229) (lf 139650862661696) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 1044942876092203076) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 9224444023324234301610) (lf 7822104113566684741648)))) (node (node (node (node (lf 1089541) (lf 8264852992934283558928) (lf 1089541) (lf 1089541)) (node (lf 6509813785) (lf 7527136367765052981292) (lf 6509813785) (lf 6509813785)) (node (lf 15503777927) (lf 1071984265065775208) (lf 15503777927) (lf 15503777927)) (lf 17114718443)) (node (node (lf 13624254603) (lf 6715326495137909162008) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 9371900858127027437632) (lf 1433647) (lf 1433647)) (node (lf 13758963857) (lf 9002839845076273135624) (lf 13758963857) (lf 13758963857)) (lf 17248985273)) (node (node (lf 3288473613) (lf 9371729701549977747484) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447589) (lf 1130512367516958732) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 8707754997987748134934) (lf 1810643) (lf 1810643)) (lf 3211543)) (node (node (lf 100615985504407) (lf 8265060166213724373022) (lf 100615985504407) (lf 100615985504407)) (node (lf 1400987) (lf 1062939682415673380) (lf 1400987) (lf 1400987)) (lf 6778560549) (lf 3162467))) (node (node (node (lf 13221601413) (lf 6641602564839673528336) (lf 13221601413) (lf 13221601413)) (node (lf 1315106069726666756) (lf 7822239238048180518958) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 128106595147913) (lf 1153052356893474926) (lf 128106595147913) (lf 128106595147913)) (lf 13577380161132323242032)) (node (node (lf 112709673787531) (lf 95667712540696) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384938639) (lf 116561923440716) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 8781695088973470040072) (lf 64327135158341) (lf 64327135158341)) (lf 115457138711704186097745982)) (node (node (lf 14161191059) (lf 109961632350236) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 1130512367651176462) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321693) (lf 8560172052492199690288) (lf 6510321693) (lf 6510321693)) (lf 3326247)) (node (node (lf 13745439023113) (lf 1409068) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592311) (lf 1153059504457252902) (lf 4362592311) (lf 4362592311)) (lf 7986864231) (lf 3285391))) (node (node (node (lf 9597689991) (lf 7084369458605781860368) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912193109417990) (lf 7084369478396991160372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 59928551661581) (lf 6789068426640514777096) (lf 59928551661581) (lf 59928551661581)) (lf 16577880275)) (node (node (lf 7527046286980976582794) (lf 123155503644696) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124826914795126800) (lf 1130485978969063432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 65426780905495) (lf 8707908115977032499214) (lf 65426780905495) (lf 65426780905495)) (lf 17248952513)) (node (node (lf 83418980840616371656237060) (lf 95668115193886) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953558581) (lf 1130531059751780372) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 9445840952411284226104) (lf 17114587351) (lf 17114587351)) (lf 3506491)) (node (node (lf 10268876937) (lf 139650057355316) (lf 10268876937) (lf 10268876937)) (node (lf 17114325167) (lf 882806692436803640) (lf 17114325167) (lf 17114325167)) (lf 9076870068535266164902) (lf 3383707))) (node (node (node (lf 9740205143286557491204) (lf 9371900831738748370960) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416805) (lf 8855301946572114755638) (lf 59926672416805) (lf 59926672416805)) (node (lf 1958087) (lf 9445408580458776805384) (lf 1958087) (lf 1958087)) (lf 17114783975)) (node (node (lf 10671497359) (lf 105563585773596) (lf 10671497359) (lf 10671497359)) (node (lf 1080969475564863632) (lf 1130537656016338952) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1843415) (lf 8560181044298291658772) (lf 1843415) (lf 1843415)) (lf 3227913)) (node (node (lf 7822122132367603810436) (lf 7084360459103108497438) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 1130531059885998102) (lf 12416622745) (lf 12416622745)) (node (lf 1925349) (lf 9076861061328427384936) (lf 1925349) (lf 1925349)) (lf 3342663)) (node (node (lf 990895282651873420) (lf 1638472) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 1071964473856475204) (lf 46734412161093) (lf 46734412161093)) (lf 110016382146554406048989228) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 7379400270195359711248) (lf 155653) (lf 155653)) (node (lf 855771350710796430) (lf 139654083887216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954875284611965060) (lf 1044943972181000219) (lf 954875284611965060) (lf 954875284611965060)) (lf 1080994218401956012)) (node (node (lf 684626317392527492) (lf 139647641436176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 112162400469046) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770662473870) (lf 6789194527430081380360) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9372058511608756486326)) (node (node (lf 11745353871) (lf 6420241642551826022428) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 698139315498287116) (lf 16308953267) (lf 16308953267)) (node (lf 15101239449) (lf 9076843000750429503508) (lf 15101239449) (lf 15101239449)) (lf 3195149)) (node (node (lf 1237015) (lf 7527091324072197799966) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 1153059503383511062) (lf 1548467) (lf 1548467)) (lf 133056612319460) (lf 3408215))) (node (node (node (lf 2483134469) (lf 98965710602256) (lf 2483134469) (lf 2483134469)) (node (lf 4362313753) (lf 9371810775139363586092) (lf 4362313753) (lf 4362313753)) (node (lf 57729259986953) (lf 1071986464089030764) (lf 57729259986953) (lf 57729259986953)) (lf 1974385)) (node (node (lf 15944059559947) (lf 8264852997332330070040) (lf 15944059559947) (lf 15944059559947)) (node (lf 34637770711055) (lf 9371954901322555981888) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174882961) (lf 8707745983091911983112) (lf 16174882961) (lf 16174882961)) (lf 17248886969)) (node (node (lf 9731956873) (lf 7527091322972686172188) (lf 9731956873) (lf 9731956873)) (node (lf 134702322458773) (lf 1071941932861472780) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 9076861016248450646038) (lf 2056415) (lf 2056415)) (lf 3244321)) (node (node (lf 100615985488007) (lf 9371909846634584522782) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575917) (lf 1153059504323035172) (lf 4362575917) (lf 4362575917)) (lf 16443613413) (lf 3178857))) (node (node (node (lf 1105927) (lf 8855211853688846254096) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 8855301942174068244526) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 5460866824533992112136) (lf 13490495625) (lf 13490495625)) (lf 16175194289)) (node (node (lf 112709673787525) (lf 8265006119719660945432) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (node (lf 16443416787) (lf 9003074032256896827400) (lf 16443416787) (lf 16443416787)) (lf 9408965512754617893054)) (node (node (lf 29138736029715) (lf 112160655638556) (lf 29138736029715) (lf 29138736029715)) (node (lf 101717107859607) (lf 1130538755930636302) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832738461) (lf 9003074054247129382960) (lf 14832738461) (lf 14832738461)) (lf 3178801)) (node (node (lf 1677893641) (lf 131953073193006) (lf 1677893641) (lf 1677893641)) (node (lf 4228243487) (lf 1130512369932877872) (lf 4228243487) (lf 4228243487)) (lf 6912794663) (lf 3178869))) (node (node (node (lf 11208351879) (lf 7527136352371890192400) (lf 11208351879) (lf 11208351879)) (node (lf 126455515504774) (lf 7896071253637961613364) (lf 126455515504774) (lf 126455515504774)) (node (lf 14832738501) (lf 8781316786604770230280) (lf 14832738501) (lf 14832738501)) (lf 16443662517)) (node (node (lf 25840603766799) (lf 6641539521041959993372) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 1130500272620437512) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038151) (lf 6789194534027151147028) (lf 14967038151) (lf 14967038151)) (lf 3195139)) (node (node (lf 117110136283283) (lf 117658348077086) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445291032) (lf 1130537656821645332) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843297) (lf 8707908145663846449220) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 1286299) (lf 131953610063926) (lf 1286299) (lf 1286299)) (node (lf 8657575993) (lf 1130533261190987832) (lf 8657575993) (lf 8657575993)) (lf 1621353597059760200) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 9371648630159615164432) (lf 1106053) (lf 1106053)) (node (lf 8191210140077751713934) (lf 8855220876281263800364) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 1071965573368102982) (lf 1630279) (lf 1630279)) (lf 69826572574823)) (node (node (lf 900803498022609030) (lf 6641530511643681980440) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130304007577741) (lf 7896125303430559924288) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679505) (lf 8707655911099364409352) (lf 1679505) (lf 1679505)) (lf 16577896633)) (node (node (lf 1140973581) (lf 7822194192156302082076) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 747682759690207244) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843353) (lf 8781478923887937257494) (lf 1843353) (lf 1843353)) (lf 3162383)) (node (node (lf 47830836371475) (lf 7527136360068471586846) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 828752501791981604) (lf 1564851) (lf 1564851)) (lf 7047258181) (lf 3318163))) (node (node (node (lf 4630814725) (lf 112159850332176) (lf 4630814725) (lf 4630814725)) (node (lf 6510092317) (lf 112161729380396) (lf 6510092317) (lf 6510092317)) (node (lf 13490512069) (lf 1108015258624950299) (lf 13490512069) (lf 13490512069)) (lf 70926084202601)) (node (node (lf 42334217805837) (lf 100065759117336) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510375) (lf 112163608428616) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430150867) (lf 8560181037701221892104) (lf 14430150867) (lf 14430150867)) (lf 1040507)) (node (node (lf 11879456909) (lf 7379562406379015110684) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 1153059502712422412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728667) (lf 9076861023945032040484) (lf 1728667) (lf 1728667)) (lf 3260709)) (node (node (lf 7895918115861830975622) (lf 139648580960286) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 1130512369261789222) (lf 12953559221) (lf 12953559221)) (lf 16443547813) (lf 3309929))) (node (node (node (lf 4764803079) (lf 7822203192758487072784) (lf 4764803079) (lf 4764803079)) (node (lf 125356406513796) (lf 112161863598126) (lf 125356406513796) (lf 125356406513796)) (node (lf 15638012041) (lf 7231763262812585050120) (lf 15638012041) (lf 15638012041)) (lf 16175177905)) (node (node (lf 95118293049477) (lf 7896107267041817853976) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622097) (lf 139654083887216) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832803989) (lf 9445840926023005159432) (lf 14832803989) (lf 14832803989)) (lf 70927023611969)) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 1130493676355878932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338079) (lf 8560172056890246201400) (lf 6510338079) (lf 6510338079)) (lf 3424567)) (node (node (lf 10330428896601853558792) (lf 105565196386356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575599) (lf 1130533260654116912) (lf 12953575599) (lf 12953575599)) (lf 15638257831) (lf 3277175))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 7822338320538517733428) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 6789077433839769534472) (lf 121509793800333) (lf 121509793800333)) (lf 2023543)) (node (node (lf 9961448981879765196810) (lf 7526983236581629083676) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 132503030833297) (lf 891797947497889800) (lf 132503030833297) (lf 132503030833297)) (node (lf 16577650839) (lf 8560117993903508357140) (lf 16577650839) (lf 16577650839)) (lf 3293443)) (node (node (lf 99516071190661) (lf 6420241643651337650206) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 1130493676490096662) (lf 101717107974297) (lf 101717107974297)) (node (lf 2105569) (lf 9076861041537218084932) (lf 2105569) (lf 2105569)) (lf 3227973)) (node (node (lf 1286173) (lf 116561118134336) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 1153059505665212472) (lf 869299194305118384) (lf 869299194305118384)) (lf 7449976939) (lf 6641512492847125954576)))) (node (node (node (node (lf 1204359) (lf 7379409277394614468624) (lf 1204359) (lf 1204359)) (node (lf 6509813789) (lf 8264952087519248678956) (lf 6509813789) (lf 6509813789)) (node (lf 1468229559387742214) (lf 1153059506604736582) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 13503584177088541540398)) (node (node (lf 2885804043) (lf 8264843990133075312664) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488486564) (lf 7896161332227578953792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1974497) (lf 8560117987306438590472) (lf 1974497) (lf 1974497)) (lf 2023609)) (node (node (lf 3288473615) (lf 7527055294175667142684) (lf 3288473615) (lf 3288473615)) (node (lf 64325255864341) (lf 828747552983023628) (lf 64325255864341) (lf 64325255864341)) (node (lf 778267) (lf 8707745990788493377558) (lf 778267) (lf 778267)) (lf 3277077)) (node (node (lf 100615582834835) (lf 9371810767442782191646) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466539) (lf 891802896575283236) (lf 1466539) (lf 1466539)) (lf 7315693605) (lf 3490145))) (node (node (node (lf 13221568645) (lf 1179664) (lf 13221568645) (lf 13221568645)) (node (lf 6510092305) (lf 7084360467899201519662) (lf 6510092305) (lf 6510092305)) (node (lf 13490512009) (lf 1153059509154873452) (lf 13490512009) (lf 13490512009)) (lf 62129722695729)) (node (node (lf 81000834017453136398098436) (lf 1245208) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384971431) (lf 131954818023496) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 9076689871766028861448) (lf 16309182611) (lf 16309182611)) (lf 70927023792239)) (node (node (lf 1543675923) (lf 8265006121918684200988) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1130500273023090702) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 8560118009296671146032) (lf 1810525) (lf 1810525)) (lf 3227943)) (node (node (lf 7896026205551422750854) (lf 109962706092076) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 1130534359494672422) (lf 12685058205) (lf 12685058205)) (lf 7986815079) (lf 3244397))) (node (node (node (lf 2617434119) (lf 7527082309176361648144) (lf 2617434119) (lf 2617434119)) (node (lf 1324114369164197927) (lf 117659421818926) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1925323) (lf 5534689829625983565832) (lf 1925323) (lf 1925323)) (lf 9445818464107210014896)) (node (node (lf 6346382602072256233604) (lf 116558433779736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 698139315229851656) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 7305793436785970806798) (lf 134704470204565) (lf 134704470204565)) (lf 17249067201)) (node (node (lf 83417800140907063963435012) (lf 131951865233436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 882790749048438804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 9445624779629170049080) (lf 17114603743) (lf 17114603743)) (lf 3277113)) (node (node (lf 10268893321) (lf 123157382692916) (lf 10268893321) (lf 10268893321)) (node (lf 12819292319) (lf 1130537658700693552) (lf 12819292319) (lf 12819292319)) (lf 16577781959) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 109960827043856) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981860438154) (lf 7527136373262611120182) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1958091) (lf 8707538817509052563464) (lf 1958091) (lf 1958091)) (lf 17114783987)) (node (node (lf 87420906365063) (lf 95667980976156) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080961229026328720) (lf 1130533257969762312) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798001593970114710) (lf 7305793440084505690132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 117110136348821) (lf 8855220868584682405918) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639129) (lf 882790749182656534) (lf 12416639129) (lf 12416639129)) (node (lf 876647) (lf 9445777909713082318918) (lf 876647) (lf 876647)) (lf 3211591)) (node (node (lf 846763051944411276) (lf 117661166649416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231119024) (lf 1130531062973005892) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941613) (lf 8264825971336519286800)))) (node (node (node (node (lf 872488965) (lf 8855148803294062952464) (lf 872488965) (lf 872488965)) (node (lf 4362330129) (lf 7822284272944942678060) (lf 4362330129) (lf 4362330129)) (node (lf 1035945575462789254) (lf 1130534363923857512) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17114718439)) (node (node (lf 11476787339) (lf 7084261376612771282968) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 8855401031261475225664) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079629) (lf 9076626821371245559816) (lf 16175079629) (lf 16175079629)) (lf 2007273)) (node (node (lf 3288473609) (lf 7084360458003596869660) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 1044920335097200652) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 9445624760937472376854) (lf 1810635) (lf 1810635)) (lf 3277079)) (node (node (lf 118208171548823) (lf 112160789856286) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056363) (lf 1130533259848810532) (lf 2056363) (lf 2056363)) (lf 15906709733) (lf 3195235))) (node (node (node (lf 11074183301) (lf 6715389541134645952528) (lf 11074183301) (lf 11074183301)) (node (lf 1315106070263537668) (lf 7896026214343152943150) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1646789) (lf 1153059509289091182) (lf 1646789) (lf 1646789)) (lf 16175194349)) (node (node (lf 95118293049483) (lf 98966247473176) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 117661435084876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 9003056017858387312648) (lf 64327135043605) (lf 64327135043605)) (lf 115457101795695841518534718)) (node (node (lf 12013723795) (lf 7822338307344378200092) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1130531059349127182) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820749) (lf 8707746005082144538672) (lf 6241820749) (lf 6241820749)) (lf 3375405)) (node (node (lf 31337759301653) (lf 98967723868206) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592303) (lf 1130504673351368752) (lf 4362592303) (lf 4362592303)) (lf 7449927751) (lf 3309935))) (node (node (node (lf 10134560903) (lf 7527091316375616405520) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 7822239241346715402292) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285601153036) (lf 7231790284410349322248) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577880243)) (node (node (lf 7527046286980775231620) (lf 131951596797976) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 738675560167014408) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248672278) (lf 9076861011850404134926) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17248821441)) (node (node (lf 86321931657363) (lf 98966650126366) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 1062934734143586324) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038111) (lf 8707755023276515573828) (lf 14967038111) (lf 14967038111)) (lf 3522875)) (node (node (lf 12416393365) (lf 105565330604086) (lf 12416393365) (lf 12416393365)) (node (lf 17114325151) (lf 1130511270958104632) (lf 17114325151) (lf 17114325151)) (lf 1908841) (lf 3408255))) (node (node (node (lf 9740205143287027277830) (lf 117657408552976) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 59926672416781) (lf 105565330604086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630351) (lf 8707601867903835865096) (lf 1630351) (lf 1630351)) (lf 17114783959)) (node (node (lf 96217938911371) (lf 109961632350236) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 1107970729612066824) (lf 3691421747) (lf 3691421747)) (node (lf 15101255833) (lf 8707754996888236507156) (lf 15101255833) (lf 15101255833)) (lf 3260681)) (node (node (lf 7822230220957885309074) (lf 7527082316872943042590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526425) (lf 1062934734277804054) (lf 12953526425) (lf 12953526425)) (node (lf 1990885) (lf 9076870070726705397868) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 8117414155484147122316) (lf 139651399532616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940561512800755716) (lf 1130534361507938372) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 132507057873069) (lf 6346382602065745772560))))) (node (node (node (node (node (lf 90119) (lf 7822122127965194256400) (lf 90119) (lf 90119)) (node (lf 999886538786652302) (lf 2080894) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026932878649892996) (lf 1130531063107223622) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1067481769849749676)) (node (node (lf 7379382255801213173892) (lf 5829873772398985314328) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390243469) (lf 131953610063926) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679561) (lf 7231916385199915925512) (lf 1679561) (lf 1679561)) (lf 17249001717)) (node (node (lf 6420178585566483398790) (lf 6641602571436743295004) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 1130484879725854732) (lf 16308920467) (lf 16308920467)) (node (lf 1745097) (lf 9076861015148939018260) (lf 1745097) (lf 1745097)) (lf 3244301)) (node (node (lf 30238650343447) (lf 7896026205547059920926) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548459) (lf 1130494776941264932) (lf 1548459) (lf 1548459)) (lf 1876069) (lf 3424599))) (node (node (node (lf 4630618117) (lf 100065222246416) (lf 4630618117) (lf 4630618117)) (node (lf 6509797401) (lf 7527172396562072010796) (lf 6509797401) (lf 6509797401)) (node (lf 57729259970569) (lf 1130534364192292972) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281)) (node (node (lf 24740957921293) (lf 8855148807692109463576) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 16175079569) (lf 8781532959386884407304) (lf 16175079569) (lf 16175079569)) (lf 2105529)) (node (node (lf 11879456911) (lf 7822239228152575868956) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 1130534357749841932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826971) (lf 9445795897723312766998) (lf 1826971) (lf 1826971)) (lf 3178789)) (node (node (lf 118208171532423) (lf 8855446048566051340318) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074925) (lf 1130504672680280102) (lf 4094074925) (lf 4094074925)) (lf 15906676933) (lf 3211625))) (node (node (node (lf 1006706695) (lf 94567664025616) (lf 1006706695) (lf 1006706695)) (node (lf 98967590576260) (lf 105564793733166) (lf 98967590576260) (lf 98967590576260)) (node (lf 128106595131529) (lf 8707493781512778776584) (lf 128106595131529) (lf 128106595131529)) (lf 16175177961)) (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737416622125) (lf 131955757547606) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916693) (lf 9076861008551869251592) (lf 14295916693) (lf 14295916693)) (lf 2105473)) (node (node (lf 29139004465171) (lf 9371864809538799108124) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 1153059502846640142) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008927826794610844) (lf 9076861030542101807152) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3211569)) (node (node (lf 3825410069) (lf 1425454) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 1044931880975925296) (lf 8523341871) (lf 8523341871)) (lf 16040927463) (lf 3195253))) (node (node (node (lf 13355835527) (lf 7822284257551779889168) (lf 13355835527) (lf 13355835527)) (node (lf 126456052375686) (lf 8855301945472603127860) (lf 126456052375686) (lf 126456052375686)) (node (lf 15906480325) (lf 9002677715489687502856) (lf 15906480325) (lf 15906480325)) (lf 16443547829)) (node (node (lf 25840603750411) (lf 6715326497336932417564) (lf 25840603750411) (lf 25840603750411)) (node (lf 132504104607919) (lf 1130504670667014152) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038103) (lf 8707655917696434176020) (lf 14967038103) (lf 14967038103)) (lf 3219847)) (node (node (lf 86321931657349) (lf 131951999451166) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405158271937331224) (lf 1130538756333289492) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1585337444088922204) (lf 8781695121958818873412) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3547567)) (node (node (lf 1302683) (lf 1490998) (lf 1302683) (lf 1302683)) (node (lf 8657575985) (lf 1130534360702631992) (lf 8657575985) (lf 8657575985)) (lf 16175145191) (lf 5756068777307456864272)))) (node (node (node (node (lf 1138821) (lf 86871082516496) (lf 1138821) (lf 1138821)) (node (lf 2080612377) (lf 95669054717996) (lf 2080612377) (lf 2080612377)) (node (lf 47833655336967) (lf 1130534361642156102) (lf 47833655336967) (lf 47833655336967)) (lf 69826572574767)) (node (node (lf 900803498022609028) (lf 7084252369413516525592) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 103915460010125) (lf 8265060184905422045248) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843401) (lf 9445525674049088651272) (lf 1843401) (lf 1843401)) (lf 2105591)) (node (node (lf 26939175854093) (lf 94568469331996) (lf 26939175854093) (lf 26939175854093)) (node (lf 33538930286629) (lf 1130494775330652172) (lf 33538930286629) (lf 33538930286629)) (node (lf 1646745) (lf 9445561710542689075222) (lf 1646745) (lf 1646745)) (lf 3244303)) (node (node (lf 47832447049751) (lf 7896071241543333707806) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1130504672546062372) (lf 1564843) (lf 1564843)) (lf 7047258149) (lf 3375457))) (node (node (node (lf 9463472261) (lf 116557896908816) (lf 9463472261) (lf 9463472261)) (node (lf 4362280977) (lf 116559775957036) (lf 4362280977) (lf 4362280977)) (node (lf 128106595147973) (lf 1108015261108060268) (lf 128106595147973) (lf 128106595147973)) (lf 62129856913457)) (node (node (lf 80999653353768227677749252) (lf 105563317338136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155303) (lf 8855401035659521736776) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916691) (lf 8707754990291166740488) (lf 14295916691) (lf 14295916691)) (lf 2089211)) (node (node (lf 11879456905) (lf 7527136358968959959068) (lf 11879456905) (lf 11879456905)) (node (lf 9002857884217955877012) (lf 1130485979371716622) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056395) (lf 8707655927592038826022) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 7896026205551489900690) (lf 95669054717996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559213) (lf 1130531060959739942) (lf 12953559213) (lf 12953559213)) (lf 15369543845) (lf 3342697))) (node (node (node (lf 1543626759) (lf 8855220860888101011472) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682631049348) (lf 7896161322331974303790) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15638012041) (lf 7305550239107557474312) (lf 15638012041) (lf 15638012041)) (lf 17248952553)) (node (node (lf 112710479093893) (lf 109961363914776) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 698134917183275016) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443416773) (lf 8707502790911056789516) (lf 16443416773) (lf 16443416773)) (lf 70926084087873)) (node (node (lf 46732801155093) (lf 9371900838335818137628) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1130494775867523092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604055) (lf 8707746009480191049784) (lf 8523604055) (lf 8523604055)) (lf 3506487)) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575583) (lf 1071953478740197424) (lf 12953575583) (lf 12953575583)) (lf 16577847527) (lf 3309943))) (node (node (node (lf 1122313) (lf 9371810759746200797200) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 112162266251316) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 7231799291609604079624) (lf 130305886822541) (lf 130305886822541)) (lf 69826975260759)) (node (node (lf 9961448981879765196806) (lf 8264852999531353325596) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 132504104607889) (lf 1130512367248523272) (lf 132504104607889) (lf 132504104607889)) (node (lf 118211661586583) (lf 8707691946493453205524) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 117110136316053) (lf 7527046288075924013086) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639157) (lf 1130494776001740822) (lf 12416639157) (lf 12416639157)) (node (lf 843877) (lf 8707908146763358076998) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 1946329101) (lf 123158187999296) (lf 1946329101) (lf 1946329101)) (node (lf 9445602264933595545776) (lf 891820488761327684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040960235) (lf 7084234350616960499728)))) (node (node (node (node (lf 1204363) (lf 7526983229984559317008) (lf 1204363) (lf 1204363)) (node (lf 2080579601) (lf 98967589650476) (lf 2080579601) (lf 2080579601)) (node (lf 15503909063) (lf 1062977065811017832) (lf 15503909063) (lf 15503909063)) (lf 17114734831)) (node (node (lf 9597722763) (lf 85772107743256) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 8855392024062220468288) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1843345) (lf 8707691939896383438856) (lf 1843345) (lf 1843345)) (lf 17248985321)) (node (node (lf 1140957193) (lf 7822203199355556839452) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 882790748511567884) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 9445615753738217619478) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293461)) (node (node (lf 118207768879251) (lf 109961766567966) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466523) (lf 1130512369127571492) (lf 1466523) (lf 1466523)) (lf 7852564549) (lf 3514795))) (node (node (node (lf 10000375941) (lf 139647641436176) (lf 10000375941) (lf 10000375941)) (node (lf 10625612833327407104016) (lf 98967723868206) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 15638012103) (lf 1130537662861443182) (lf 15638012103) (lf 15638012103)) (lf 70926084186161)) (node (node (lf 86321394720907) (lf 6715389545532692463640) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971407) (lf 9372026963314640552008) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771796639890) (lf 9445624753240890982408) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 115457138711704186634747966)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 882790748645785614) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 8707691961886615994416) (lf 6510321749) (lf 6510321749)) (lf 3260711)) (node (node (lf 1253401) (lf 112161729380396) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 1130537658029604902) (lf 12684992669) (lf 12684992669)) (lf 7047274567) (lf 3162479))) (node (node (node (lf 4764917767) (lf 7822230214356251344912) (lf 4764917767) (lf 4764917767)) (node (lf 1324114368627269638) (lf 131953073193006) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1663115) (lf 6051198663690790535176) (lf 1663115) (lf 1663115)) (lf 7986913395)) (node (node (lf 7526974222789667537028) (lf 117657945423896) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 1130484879457419272) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 8560172033800502018062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358904001)) (node (node (lf 83418980840616371656237074) (lf 9372026939125384740892) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653868811560468630) (lf 1130511268542185492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 9445777902016500924472) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 12416393367) (lf 131953475846196) (lf 12416393367) (lf 12416393367)) (node (lf 17114325175) (lf 1130538758212337712) (lf 17114325175) (lf 17114325175)) (lf 16577781927) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 112159850332176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 7822284278442500816950) (lf 1417261) (lf 1417261)) (node (lf 1663119) (lf 8781325793804024987656) (lf 1663119) (lf 1663119)) (lf 16577880279)) (node (node (lf 9731956871) (lf 98966515908636) (lf 9731956871) (lf 9731956871)) (node (lf 8855301943827497320592) (lf 1071941932593037320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101255893) (lf 8560172037099036901396) (lf 15101255893) (lf 15101255893)) (lf 3178761)) (node (node (lf 117110136283269) (lf 95668115193886) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288703129) (lf 1130511268676403222) (lf 106115288703129) (lf 106115288703129)) (node (lf 1594336947366314084) (lf 9076861042636729712710) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3227975)) (node (node (lf 990878240020267148) (lf 123158724870216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620096901296) (lf 1062957274601717828) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 62129722466349) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 86871082516496) (lf 1409359877) (lf 1409359877)) (node (lf 6509813777) (lf 7896071249239915102252) (lf 6509813777) (lf 6509813777)) (node (lf 1646665) (lf 1130537662458789992) (lf 1646665) (lf 1646665)) (lf 16040911023)) (node (node (lf 13624270987) (lf 7379409281792660979736) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060967) (lf 117660629778496) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101173905) (lf 9445561702846107680776) (lf 15101173905) (lf 15101173905)) (lf 16443580601)) (node (node (lf 97316511015053) (lf 7822230220953321111580) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025317) (lf 1130531059214909452) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 8707908120375079010326) (lf 2056413) (lf 2056413)) (lf 3522841)) (node (node (lf 100615582834823) (lf 8855392005370522796062) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056347) (lf 1071946881670430756) (lf 2056347) (lf 2056347)) (lf 16443580645) (lf 3228003))) (node (node (node (lf 13221666949) (lf 7084324422609508073488) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608644) (lf 100067235512366) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15638012101) (lf 1130538762775740532) (lf 15638012101) (lf 15638012101)) (lf 16175194345)) (node (node (lf 112710479093899) (lf 7379517368183718068248) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 131955086458956) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879364) (lf 9076842994153359736840) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9445881521099734106334)) (node (node (lf 14161207443) (lf 7896125283639350624284) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1062934733740933134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 9445615768031868780592) (lf 15101305045) (lf 15101305045)) (lf 3506477)) (node (node (lf 1677910025) (lf 100067235512366) (lf 1677910025) (lf 1677910025)) (node (lf 8523358271) (lf 882802294390292528) (lf 8523358271) (lf 8523358271)) (lf 7449927719) (lf 3342703))) (node (node (node (lf 11208302727) (lf 7822239221555506102288) (lf 11208302727) (lf 11208302727)) (node (lf 127005875298439) (lf 7896026217641687826484) (lf 127005875298439) (lf 127005875298439)) (node (lf 13758980293) (lf 7305577260705321746440) (lf 13758980293) (lf 13758980293)) (lf 9224480056519836713138)) (node (node (lf 7527046286980976582788) (lf 139648178307096) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106114751783085) (lf 1130493675550572552) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134471) (lf 6789077440436839301140) (lf 14430134471) (lf 14430134471)) (lf 1157564758318907584)) (node (node (lf 99516071190675) (lf 100066161770526) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 1130533258775068692) (lf 35737953558553) (lf 35737953558553)) (node (lf 2089183) (lf 8781541999571487998020) (lf 2089183) (lf 2089183)) (lf 3350935)) (node (node (lf 12416393353) (lf 109963377180726) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 1130512370469748792) (lf 1581121) (lf 1581121)) (lf 13282160193960349040712) (lf 3441023))) (node (node (node (lf 9740205143287027277828) (lf 123154966773776) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403915789) (lf 7896107283534492270646) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958031) (lf 9076536749378697986056) (lf 1958031) (lf 1958031)) (lf 17114783927)) (node (node (lf 10671480971) (lf 116558702215196) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 1130538755527983112) (lf 12282405043) (lf 12282405043)) (node (lf 1761481) (lf 9076689878363098628116) (lf 1761481) (lf 1761481)) (lf 3293449)) (node (node (lf 7822230218758660702340) (lf 98966650126366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864792845495992472) (lf 1130533258909286422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1925351) (lf 9076897092324469669996) (lf 1925351) (lf 1925351)) (lf 3490125)) (node (node (lf 1302559) (lf 1753174) (lf 1302559) (lf 1302559)) (node (lf 11953940565910847266820) (lf 1130537660042870852) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 132507057823917) (lf 6641530507245635469328))))) (node (node (node (node (node (lf 155659) (lf 8264843985735028801552) (lf 155659) (lf 155659)) (node (lf 999903581552459926) (lf 7084333445201925619756) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404100) (lf 1062958374113345606) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1080994217999302828)) (node (node (lf 900799099506311300) (lf 85772107743256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577765) (lf 109964048269376) (lf 130304007577765) (lf 130304007577765)) (node (lf 1843405) (lf 7305703361494888349704) (lf 1843405) (lf 1843405)) (lf 16577896681)) (node (node (lf 1187857) (lf 7379472334386467536924) (lf 1187857) (lf 1187857)) (node (lf 1089971177462849682) (lf 738675560435449868) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1745049) (lf 7231952421693516349462) (lf 1745049) (lf 1745049)) (lf 3260685)) (node (node (lf 47830836387863) (lf 100066161770526) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548443) (lf 792723704772952100) (lf 1548443) (lf 1548443)) (lf 7315726437) (lf 3490135))) (node (node (node (lf 2483200005) (lf 105562780467216) (lf 2483200005) (lf 2483200005)) (node (lf 4362313745) (lf 109962706092076) (lf 4362313745) (lf 4362313745)) (node (lf 1477220814650114056) (lf 1099008061853302892) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 70926084202605)) (node (node (lf 42333143965709) (lf 86871619387416) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943850287122169894) (lf 9372026958916594040896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069563076752) (lf 9076680864566774104072) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 1908921)) (node (node (lf 97316510998665) (lf 100066027552796) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424759972) (lf 1098963530625744908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728715) (lf 8707745998485074772004) (lf 1728715) (lf 1728715)) (lf 3195173)) (node (node (lf 118209782210711) (lf 123155906297886) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 882796796832153638) (lf 4094074909) (lf 4094074909)) (lf 15906676901) (lf 3228009))) (node (node (node (lf 1543577607) (lf 9371720687753653223440) (lf 1543577607) (lf 1543577607)) (node (lf 125356406571173) (lf 9371810776238875213870) (lf 125356406571173) (lf 125356406571173)) (node (lf 1908937) (lf 9076428662987640897544) (lf 1908937) (lf 1908937)) (lf 132507057856689)) (node (node (lf 112710479126669) (lf 9371810764144247308312) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365777) (lf 131956428636256) (lf 26941189365777) (lf 26941189365777)) (node (lf 117112149942421) (lf 9445795890026731372552) (lf 117112149942421) (lf 117112149942421)) (lf 70927023743073)) (node (node (lf 46731190509587) (lf 7896161312436369653788) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 698140415546802196) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 9445795912016963928112) (lf 6510338135) (lf 6510338135)) (lf 3244337)) (node (node (lf 31337759285257) (lf 139649654702126) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 1130531061630828592) (lf 8523341855) (lf 8523341855)) (lf 16577798375) (lf 3309941))) (node (node (node (lf 11208417415) (lf 8265006115321614434320) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531652230) (lf 105565196386356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758931085) (lf 9076464691784659927048) (lf 13758931085) (lf 13758931085)) (lf 16443416757)) (node (node (lf 81604190059559036492267526) (lf 7084261378811794538524) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751766673) (lf 882790748243132424) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577650887) (lf 7231952420594004721684) (lf 16577650887) (lf 16577650887)) (lf 3227907)) (node (node (lf 99516339658901) (lf 1294366) (lf 99516339658901) (lf 99516339658901)) (node (lf 1405158271937314840) (lf 1153059503249293332) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1843423) (lf 9076843027138708570180) (lf 1843423) (lf 1843423)) (lf 3178821)) (node (node (lf 1269907) (lf 109964048269376) (lf 1269907) (lf 1269907)) (node (lf 96718788228421268288241712) (lf 1130537659237564472) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15638257865) (lf 5829855753602429288464)))) (node (node (node (node (lf 1204357) (lf 6715326490739862650896) (lf 1204357) (lf 1204357)) (node (lf 2080612369) (lf 7084360466799689891884) (lf 2080612369) (lf 2080612369)) (node (lf 1468229558448218118) (lf 1130537660177088582) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 13503521126143666995246)) (node (node (lf 1138699) (lf 7379400274593406222360) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 112163071557696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974473) (lf 7231952413996934955016) (lf 1974473) (lf 1974473)) (lf 17249001657)) (node (node (lf 1140973577) (lf 9371720694350722990108) (lf 1140973577) (lf 1140973577)) (node (lf 31339638464533) (lf 792718755963994124) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008923978503880856) (lf 7305793441184017317910) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3293455)) (node (node (lf 84022336846697872777953286) (lf 8265006123018195828766) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564827) (lf 882795697320525860) (lf 1564827) (lf 1564827)) (lf 7852630117) (lf 3408225))) (node (node (node (lf 10000343173) (lf 123154966773776) (lf 10000343173) (lf 10000343173)) (node (lf 6509764625) (lf 131952938975276) (lf 6509764625) (lf 6509764625)) (node (lf 1646791) (lf 1108015258960576620) (lf 1646791) (lf 1646791)) (lf 70926084202545)) (node (node (lf 81000833945388945089052676) (lf 109961363914776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 117661166649416) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 8781541966586139164680) (lf 16309215443) (lf 16309215443)) (lf 2056435)) (node (node (lf 792713258540826760) (lf 7822284264148849655836) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424645268) (lf 1130494775464869902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1663131) (lf 9076861025044543668262) (lf 1663131) (lf 1663131)) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 98967589650476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559197) (lf 1062940781927301158) (lf 12953559197) (lf 12953559197)) (lf 1892455) (lf 3178861))) (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 116559910174766) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 8559928836122088685576) (lf 1663051) (lf 1663051)) (lf 16175145137)) (node (node (lf 112711552835717) (lf 7822338305145354944536) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695688721) (lf 1130480481410842632) (lf 62125695688721) (lf 62125695688721)) (node (lf 14295802005) (lf 8707655913298387664908) (lf 14295802005) (lf 14295802005)) (lf 17249067249)) (node (node (lf 29139004465157) (lf 8855401011470265925660) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 792718756500865044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523603999) (lf 9445615772429915291704) (lf 8523603999) (lf 8523603999)) (lf 3178809)) (node (node (lf 101715094462613) (lf 112162266251316) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 1130534360165761072) (lf 17114341567) (lf 17114341567)) (lf 16040911047) (lf 3449251))) (node (node (node (lf 40133852209159) (lf 7527172381168909221904) (lf 40133852209159) (lf 40133852209159)) (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 7305586267904576503816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826975031351)) (node (node (lf 87420906365067) (lf 86871887822876) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446912544912) (lf 1130531058946473992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804116164759) (lf 9002839851673342902292) (lf 135804116164759) (lf 135804116164759)) (lf 3326211)) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288719513) (lf 792718756635082774) (lf 106115288719513) (lf 106115288719513)) (node (lf 876645) (lf 9003056051943247773766) (lf 876645) (lf 876645)) (lf 3342661)) (node (node (lf 85837127663780156267462668) (lf 1572928) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151800) (lf 1130512371275055172) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943787) (lf 7526956208386795044880)))) (node (node (node (node (lf 80273610948740) (lf 7822131135164449013776) (lf 80273610948740) (lf 80273610948740)) (node (lf 4362330137) (lf 7084369473998944649260) (lf 4362330137) (lf 4362330137)) (node (lf 14430036103) (lf 1130533264412213352) (lf 14430036103) (lf 14430036103)) (lf 16175194287)) (node (node (lf 11476770955) (lf 86871619387416) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 116561118134336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1974417) (lf 8781478916191355863048) (lf 1974417) (lf 1974417)) (lf 2105589)) (node (node (lf 26939175837705) (lf 95667980976156) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 891797947766325260) (lf 101716973740197) (lf 101716973740197)) (node (lf 1827037) (lf 8560181045397803286550) (lf 1827037) (lf 1827037)) (lf 3162391)) (node (node (lf 87421443301511) (lf 7896125284738862252062) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056371) (lf 1130531060825522212) (lf 2056371) (lf 2056371)) (lf 7852564517) (lf 3539297))) (node (node (node (lf 11074117765) (lf 6420241635954756255760) (lf 11074117765) (lf 11074117765)) (node (lf 1315079681447600132) (lf 7084369475098456277038) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13490512009) (lf 1130538762373087342) (lf 13490512009) (lf 13490512009)) (lf 70926084153393)) (node (node (lf 95117487743115) (lf 7822203197156533583896) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458746023) (lf 139651399532616) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 8707908112678497615880) (lf 1744981) (lf 1744981)) (lf 115457138711704186634616894)) (node (node (lf 12013707411) (lf 9371810766343270563868) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 1130511268139532302) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 7305793455477668479024) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 1677910037) (lf 131952938975276) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 1130538757541249062) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3211631))) (node (node (node (lf 4765048839) (lf 98965710602256) (lf 4765048839) (lf 4765048839)) (node (lf 1324114369164140550) (lf 139649654702126) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1679437) (lf 6493920521460625080328) (lf 1679437) (lf 1679437)) (lf 16443662547)) (node (node (lf 7527046280383705464964) (lf 8855446045267516456984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 698140414741495816) (lf 62126769446929) (lf 62126769446929)) (node (lf 1761367) (lf 8560181040999756775438) (lf 1761367) (lf 1761367)) (lf 141304358772929)) (node (node (lf 83418980840614172431630340) (lf 139648446742556) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 1130512368053829652) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 9076861034940148318264) (lf 1827031) (lf 1827031)) (lf 3391803)) (node (node (lf 101715094446217) (lf 1474612) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 1153059505128341552) (lf 12819226783) (lf 12819226783)) (lf 15503777959) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 116557896908816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 7896071254737473241142) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827015) (lf 9076473698983914684424) (lf 1827015) (lf 1827015)) (lf 16577880247)) (node (node (lf 96217938927759) (lf 100066027552796) (lf 96217938927759) (lf 96217938927759)) (node (lf 1080969475564880016) (lf 1130534357481406472) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761493) (lf 8707745989688981749780) (lf 1761493) (lf 1761493)) (lf 3211529)) (node (node (lf 6641530511650192507012) (lf 6715425577628246376478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 1130512368188047382) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 9445840960107865620550) (lf 1892581) (lf 1892581)) (lf 3293511)) (node (node (lf 990895282651873428) (lf 131954818023496) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 1130533261996294212) (lf 1613893) (lf 1613893)) (lf 13429734148749317144620) (lf 5829873768000938803216)))) (node (node (node (node (lf 2483101701) (lf 94567664025616) (lf 2483101701) (lf 2483101701)) (node (lf 6510092319) (lf 8855301941074556616748) (lf 6510092319) (lf 6510092319)) (node (lf 57729259987013) (lf 1130538761970434152) (lf 57729259987013) (lf 57729259987013)) (lf 17114718383)) (node (node (lf 7453250302387237781643) (lf 7526983234382605828120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 9371909865326282195008) (lf 61026184060943) (lf 61026184060943)) (node (lf 16174915729) (lf 7305793433487435923464) (lf 16174915729) (lf 16174915729)) (lf 2007225)) (node (node (lf 9731956877) (lf 98966515908636) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 1062934733606715404) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 9076843001849941131286) (lf 1810587) (lf 1810587)) (lf 3391773)) (node (node (lf 100615985488019) (lf 116558836432926) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 1130537657895387172) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15638241477) (lf 3309923))) (node (node (node (lf 13221798021) (lf 7379472327789397770256) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 7822284274044454305838) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495625) (lf 1153059509691744372) (lf 13490495625) (lf 13490495625)) (lf 132507192074417)) (node (node (lf 86321394720901) (lf 100065759117336) (lf 86321394720901) (lf 86321394720901)) (node (lf 8781505959783715651726) (lf 139651667968076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544200348022960848916) (lf 9445777875628221857800) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9445881521099733975230)) (node (node (lf 7748434236364146507923) (lf 8265060165114212745244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1130533258372415502) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 8560181059691454447664) (lf 15101304989) (lf 15101304989)) (lf 3359023)) (node (node (lf 3825410071) (lf 105564793733166) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 1130511270421233712) (lf 4228309039) (lf 4228309039)) (lf 7986798663) (lf 3375473))) (node (node (node (lf 13355786375) (lf 7896026197850478526480) (lf 13355786375) (lf 13355786375)) (node (lf 100067236438150) (lf 7527136372163099492404) (lf 100067236438150) (lf 100067236438150)) (node (lf 15906480331) (lf 8559955857719852957704) (lf 15906480331) (lf 15906480331)) (lf 2007157)) (node (node (lf 1171471) (lf 86871887822876) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 1130494775062216712) (lf 97318524526737) (lf 97318524526737)) (node (lf 16577650899) (lf 7305586274501646270484) (lf 16577650899) (lf 16577650899)) (lf 3162371)) (node (node (lf 99516339626131) (lf 105563719991326) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 1071941933398343700) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826975) (lf 9076689904751377694788) (lf 1826975) (lf 1826975)) (lf 3375425)) (node (node (lf 828746454143238280) (lf 117659958689846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543153) (lf 1130531062167699512) (lf 4362543153) (lf 4362543153)) (lf 1621357445551800420) (lf 3473791))) (node (node (node (lf 84122371432583) (lf 131951059927056) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238059478307651596) (lf 109963377180726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040681615) (lf 7231871349203642138632) (lf 16040681615) (lf 16040681615)) (lf 16577781943)) (node (node (lf 96217938911367) (lf 117658213859356) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 1153059502443986952) (lf 12148170899) (lf 12148170899)) (node (lf 1761433) (lf 9445624759837960749076) (lf 1761433) (lf 1761433)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 7084369466302363254814) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 94905178124558540946620442) (lf 1130534358420930582) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990887) (lf 9445840980998586548332) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 2080563215) (lf 1835104) (lf 2080563215) (lf 2080563215)) (node (lf 117111747289221) (lf 1130538759554515012) (lf 117111747289221) (lf 117111747289221)) (lf 1080994218402152652) (lf 6715317483540607893520))))))
set_option maxRecDepth 524288 in
private def p24032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd961f083649d2718fc2f44e8b838e0c4c74547b18fa61ec2748c4510a613a3e019859f1bf2141c0444e8d8b2a12ec3304e8b866a379c03d4e8981d21c2e3e8870a9d0f09ec2c884591c7d1d3e39787d10e9e39ba742c1d91ce91ef630787390eba1ef2733c59f1ccd3a0e0ff80ec800f001c0c74e67899e399a3aac7d90eaa0dfa740c4bb13a139fe1998e6c9cfb076401780849cc7015c7318e6c9cf713fc20d4e799c8603a273bc1cd0111398e73187389ceb00bc044477581d21c343ba4e738a8207d238bc7d10e2d1db6199825688db00e423645718ae215b426c8e4f066e1ddc3b686709ce30a744e34e3f8bd617e2256c5c9086a38fa235c59f007210b4202840708d6005c25685309bab0abc6ea446d88da1012709c5bb0c1d1f362dd840e8f8f10b42f4479b8fa61e6c2ba476d8f161f322e0c7c70ed901f6024807b8b82384a000c07b000201f26e3c02107f9073e0e78dc69cdf0f7c1b24e058b8637fa3b4ce050ed1399e01e8e669cdb170c12b4e6b8b961c52734c5cb04c9399e22084069ccb0a6c12a4e578eee395c12a4e638eba1de47074e618562375272fc1dd011539761ed8561040d396e3d585e28f5b1eb439c478f86660c4c6f3878e9cb3002c2d484cd080d0a26267817885030a24140839e9caf1e2c39b44e58eee395c2ee44e189ca13842984e578f161eaa72ac29d04a9394e2d484cd1bf139460de80788f5b1d743d685de9c9f16fc26c84109c9b38cc02587ab00f2392e3c586fc9c93074c02d808886a7174c02f841a86a30d441c583529c8f06bc0d6800f01f20212722c29b04aa039c721c7330e1b1f243864e418afe38fe274841a9c7b003c00581a89c77002c0d54e3984aa382403c478f8b6e014c12b471b8f721c6a197c44d01150cae19783830655187e035878e87b30f6430f41b193fe1b2c50241ad8362004c0d64e37806e091271ac13502ed181e00a80bd1b2d180e30385790c0538ce2da85e29c6316b41264e2f812a034a104c387070215541044e2d81fa005a715c3d307ae099a714c1350355363610a822f134d0aa615486ab1b19389e3ae87ac9c4b1b842f14e23804609f411c4e21826a05f26d0c0950209269604a80d691af07946d08530914b269446b821d1149269610a822f1349387e11987cf845e23121fac3f51c3d1d6e3f1837f0eca1d6a3a5c33d0fba1f3c3a54e1f9c3a224c10788a29c3b085411088ec9c37386c70e8233043a226a70ece1b1146086c4614e1b842a08bc116898e9b630f5c6d846e18dc21e8a0fcc1e303f106060c08233045e08a44464e199c3208b410d82271109386670c888d041e226a70cc2150442239a70bc1e903c603523e2c7d30f89385613780169bfb103c6fe807a9bff012c6ff4e13866a095a708c04b003e37fa707c5c3081d383601e81789c1717442c14e099b1e1bd2703c13d09c212d2370c6e10ee2103a702c7d30ded1d1e3e487469c07178412a8e019b1e1e8a6ffc40f00ee37f63b887d10de937ee5f3830f16c537e62218033080d204e0ff88129bef160c35786590a6137d61dd83e692571f443b848e9866a2772447c92b11d2085c4474df380b602126f8c1ed0ff133760e181bd039233726f7c7e704221fb25a3c1ff10192b5e5a38ad7036e2b4a5a3c1c3037a2d1a32bc6af0cae14c26f6c30f0b1a37ae013823a9bd3014c19982551bcf0d8c39787d10e9d379609a817881bb15841ed86c081b3036400680dc9b2b0f4c6ca420783ca081a6f0c5531bc1378e29a85649bc31ab436b8ddf879e1b02564c22f045222521fac22f0452087444243f395422b1c3648ac883030604449822711850606110822d126505ee0bd800f030102361fa838107e5022e046800b01151b9601e84028dc7002437286e29bbb026423080d69b4f361c3c642dd85ba369a6edc5a10bd137662c682389baf175c131471586860992376c72d02a61bb438a4dd58b96098a6e9c4311ba3172420d4dcf85fa0d326e6c03d02f9372e01e84d302f91d4639387509b931f443d14dc7826a06ba361c6ad0d851d4e3dc87529b8b00fc00b47118fa61c426e1c7a30f6b1f443da47c78dda1f1a276c47108ee13b42984dc18b5a00fc20247278fa61c9a6dfc35911510ab6274842f0835027e0f4809e85570ab4155839e9b7b1efc1fe4dbb88f611e415f4db98d5a099c2e885d50d8536de09a81a883ef14fc0fb4db582060afa6d9c3b502d105860b88161002d05a62a081689b63157c0f281030411360e0f18d828c3f1ab42ae861f0d8136be2eb82669b5b0ebc1f84dab875a0fba382c7c90e091c4e3dc87128f671f243d94da98fa61da23c7c5d704c91e1e1fd87b30f921daa38fc71f0f1d1e163ca87868de31bc43c2474d8f0e1e543a64d838a860ebc0fc47d78a86360a3dfc7690fa61e9231cc6390fae1f643df4da7875a0faa6c2c3751b09369606681f88e3f1f5438f4da38746289a6d0c13d040d367e25484da819f033c11f82969b3b0bf413683b1073d366e25a85309b330ecc0b38d809b2f07e40fa83b302f936560f28199040d364e2d484069b231c946c7c7d10e5d1d8e3f183e70de71bcc3b147998dc21e642ba4d8d8d721f7c3a0c7c10e811cfe3ec873e9b1704d400b4d8983ca08226c3c7d90fad36161d583ea9b07078c06881f7876a07e20b4c1e302d207da6c0c1e303ed) (q (ReplayFast.packedGroup 6 0x1b9e74f8d5681cf024413b8023009a04cc0f686e70159001e026870b0e2e001c0734eeb9dd61c92788c1cd01053c3e1878ded1e1b1d441b34f0b8c5a3c02774c28d0489204e6b5859f1d9d1d662e585a104ca098c125875904911f062d6824a8ddb0eb41f5838d05291b9e38286e680131f0466d8813083a1bb4697805d025a021c0168cd1012200c4695808b036a00647748d051cbe074c6ab8d23061e07b4026813300113c1e0ff88149dbb3a0c69148139e0e33443768d2f00ba1f0466d812d0892022c0e98edd1a46042c4094f098c9e17a2783c6ed1a5e017401681270892021a782c5ad049137c614282489303334468281f3021637c2376c449025a1bb412787c119b6397c6ab808b03a6348c1a881ff06661c6674989808ddb1074096808b0e3234ac3768d6b0b3210740968e5f1aae3ba46828029061e08ec39287170f82336c02781d31a4607fc199818e8e333ba468286ed1ad600a420e812d1cbe355c3e08cdb009e00c40438e4900be348c6ba8133066607fc20f818f1af21c642d086e3049202441428cd08ddb10740968e5f1aae093c7748d050f82336c3768d2b1b8216b42338ec11bf2334469183511ce60ccc08581ed0ffd1bb67748d05083a04b472f8d571ca635f418980330f82336c02780270b2e08ec3928d8f1e0635e42cf86ed1d9e3342781c78f1d56016c6914f0188f235ea774c02f03b23ba46ba805f086e0222774c12d03b2022c2218d6b089a35e43e08cdb083a3ba24eec55f040d1e3e0198085036a394c73e81d30f1d1f0609080590f8235ac0198443010d1f0609087c1003200c4017802d1a563414668859908921bb60458e5f036a074c6ab8d23061e07b409986ed04751f26389872a8f83048402c8087083a1f02222c033088a021a3e0c7c103ba074c6ab8d230f9234bc1a8844913b91f2622487c88f1f348c682878f1af93bfe0b383b30a863602763c4811af5228e01583fd047612dc76344cb8b86015c14e8e7e898b04d40778e2885730ae445141bb899613120c7c1330376063a77ec36f07d51dd602887cd053e1dd277dc1351b991e2617e83248ce3175413140ed8ce21e243d440eb81da001407544e589ca103a77cc29f0c1d15f62be85fe812f17bc04b82729d07013474147bf8f7e177277bc3cd07e13bd61e68e1c9de70fa417c4ef18b4a17fa777c29905ed3bb60298eaa9dd724ac7074ee980a23afe2da8ebe9dcf162c2f14ee58b12178a771c59507f93b8626784069c730a6c71c4edf837e0cdc44c4edd84060f4c1eb825e9db7185c1314ed9875e360276bc3d304053b5617f813e9da700b40434ecb80ba021a4eec33313b93b262aa82049d7b134c6c94e9d80be37425c9cb93172a14c2749c55f040936f6743858b005236f2747c04f1d393a2e2db82549d0f162c2f04e7f9cae383a726c1351c55391e05a80169c8b15546c44e438a7e07d271cc0e91c860952461c2b11147174413141538abe0f6c6c4400982a61c4c00448939186228c10888929c5706ac0d783d31c3b157c6c440e581ca1b8a701c04f1c8936960308e469b2f012471c47d9884639323eac1e31b2d1f4e2db8e028fa316dc75e47cb83ca38aa220c4411d1d15c602a85708f93018c76547c180b23b223dcc0451d391e862e28e928f3f0124745479d8c523a1a3cac0491cc91e4e02b8e7e8f1708bc70e47658a8636920f7c1e103dd1ad635586b48d771aac35d46b78d561ada35cc6ab0d711c763b2871c8efb1e543c9475d8f2a1df2377c75d0ddd1bfe3ae86fe8dd71e2c37547778f161dda387c78b0e1d1c263c587088ef71f043bd437f8faa0dfa28ac7d90a291e263dc87ca8e471f2439147038fa61c0a36fc7d10dbd15d63d085748eaf1e7c2ba46e98f3a15d228ac7890a290dfe3ab837e80131ba400446e78dce002236fc6df00111bae37580088ddf1bbc0044ed18b021802739c1e31ce51f3602887cc9c8301a4720432f83ba0cba736c0571cd9388e2c98e229c1f015c70742dd87960b726efc6ad1bbd1c560338714855b01a41564ddb8b96376a0fbc1e303ed04fe0f3813e8cbb1abc32e46bd8d5a1af235fc6ad0d7d1b0635686c083e7078c0f941f583c607d20fdc1e303f517c635885f0840b0794102420b83ca082a101c1e5040513c62e984f09cd7019c7354dd580c6375206ec6ad01b936be0358dae9d9f119c2024ecd8322005a765c121010d03be07780169d9304840414b4782262d1a6e4c09101d1367600a80d286a710dc27383528e5f16d43978dc91c6511b62d2846c8eb30f446ce47218e420dfc3ca87589d8f0c240be477183fe225a39cc75d0e711cbe397877104ae10441988ec589ae06ba761c1ed015d380e14e862d1c053b0601984431c911b862da86e09d7f162c7124ebd80f638042f14e2b9c56080a75dc52709e529f619b84d914f93ae614c80e89d6f0994131833f0555181e2a186069d6b13a4751477f8faa1dfa37ec78b022a1bf40004eb38cae14c4758c13d09693abe15282549d5b175c20d4eab8b6e1db2754c11500ed3a9e08480769d4b16d42074ea380d2106a750c5cf08353a7e1a1861e9d3b16dc7324099813214c274dc58b0b6218b42f04e99822e01da74bc1c300f139d63df8e329c4f1bfc71385e083af075c73a44ad80d212b2262c4c50a6113c603484f108353a560ff82a512e1) (ReplayFast.packedGroup 6 0x168416dc31b0495023e0048cc5011e008400e8f00811f27546688009198a0d8c6a281111af60a7c02287c90dee1bd43938d8f12561ed40758d2f05b635d421a808f0ae6188c3178ddb1afe34ac34a80931af90b6e3d487cc81d716f43ca4093862210c2047c3631a8a35ec6178c2b053e0024662811113aa01143e486f70dea1be43a3870b01d603a404982db0c5e188c21a808f1b1e1c9c6688c31185a153c1e3860b0d6e39943ed8d2f00d6376c695847708e211ac6b5859904760c34185837e85b70f7c16d45738c2215cc30949d5801233141b18d45022235ec14f80450036024470187c98012331403b80730382071c6918d05095a399c6ba84211ad51cae2de801b02123b1a218c59704750d8e2188d2b001233141b18cd100361f2432786a70d421a6c6ab8d7f1afa0c442cb823b0e561cb43a98e4b13aa399c6b581c91d0527566ab8d2b1afa0c440048cc51a0a0cac0e388a913aa0d9c28586cd13a510c60048cc506c633446f984310b923c92218c5a10c9e17a46f98009198a0d8c66884311e4b35d408a8f249e4f35f434e8d569e4b35ec2dd8009198a0d8c6688f23803637fa78fc64f1e3b10f42f44df38b420024662841d0d4e355c6f98d6b007e399c2038d05038e141c4594df3883a002466284211be53c5e17e834e9e0704941794e838012331400d807900e6108408484379d0635d21b1c009198a0d8c00c801f086e34aa1b1cf030c9e1f246bd8009198a0d8c69785bd1e3a1bd403c841d0f5235d42e4847b0bd2336c2d082a51a563c5c12a4f1d9af616f43e48d8f125609541528cdb08f635d43d4840e86c71a9c6ab8f030c9e1f246bd8009198a172c6ea8cdb1e3a01e437a86fb12561d4c3e68d750862187c6ed85e9066234ac2ce8363062235f278ec5cb083a1ea46ed85e91aea34ac2c2859d0c3e35f4198831104763c6e3a883628f9300246628049008a34bc6ea8cda82af1f240ab4f039e06204a78bc009198a007c39b8e4b00f201cc3d48f0b9e1635d23d4c009198a1ea421080391ad53c2e0048cc508f6043c66d4f03801207246624f019ad6399c6824ee98b3e35aa763c2a500ee382412a4eb78256193c17c4e89801204546624e8388f6336a712c009198a06e42568d229c073a2437a4df9801233146f5c4ad1bd537ce6ba85c91e1137ae0de8d229b4b002466281c10372355c18d8d0490271a9c6ab47a98012331420e842110251db63868e82886f0a1478a42ab87a20a141248e370aee15e418b8eb705560044130827306820e7a1e8c3191dd1002600483d11aae077422481290115002621b8d2319a20f446ab81dd00123514224808b020e048c66d809103fe1db402f805d1aea34bc2e18e028f1f1a9c6bc476d87a2355c0ee84490116048c66d8107086e348c66880091a8a075c0448d050062039c6954437889233447608d6b004a016c1e88d5703ba00246a281d7011639246828107006234ac13b859908861ca4382812319b602440f680ac8827074c6f943d187a234bc20985c30b7a3c046ba4413886e104a221c02304ee08e221bc585086e34ac2cb85990f5110de21b8d79001235141e88d2f0062110c1258d2306120ccc02987350d423c72209c4371af200246a283d11a5e104c691833300a61cc439a87270ea61db469580310b42092c35083091e3635fa3b6c4371af21db46b58e531cce35f468283131bd51db621b8d79005608ec18884818d3635f2209c4371af200246a283d11a5e074c2568d7500ae104c66d8e650e621c9c7608d6b088634ac226802b1a0a08ec017813506120c440be84d11af91136014830f0475110e22680311c91104e21b8d79095a35d422683d11a5e048c02b805b03a600246a28085003200c40168d2b19a209dc11c87251b1e24ac73683311b4a135c209405380a61db221bc0091a8a0f4469785b7088635d421b8f0b1bf2177c3d18d8f1d1e1e3c66d80530902348c6bd81d309d20a7412983311b4937e62c585890f5335ac7298d7c8f1f16dc747825519b60a74763444387a234bc2db80091a8a015c3d48d6b1ca6110c6be85891bf21e3c78180591b1e336c3d185df0c4618dc6bf856b094e119c6688091021a38e26fcc0570b6e00246a28107024604a466d8cd1012238e23d4c3d11a5e015c2db858b083e38921e8c4491e2e35e43d4805d1d0a341479189cd1e3e0f4404485770bae141c6fc8d75083e35aa791c313061e35f469580311e4316ac12543d180ba099413183d10012351478b8d790f520d5c78f8e49069e0e0c1ef83eb13953c7e01980311ad63c7c6954f1780ba00246a28c31185a113478b85cb1d0a1104695869b04ca34146b58599005635f4198831504761a843958f1d9afe1d4c78dc3e106c11ea678e87a90d3635e23d4cf1d1ca635ac184805d06ae162c78f8d2b00623c6c6ba841f1c661ea43a98f2108920222790c0091a8a06d41ef83669e3f162c0048d4500563c4c11d8d750e4e3c2c3d285df0b623c0278ec05d06ae3c7478f832a9e2700ac20f8f1304753c7e2248e849e3b35f4184805d06ae00246a28c31185a00c478b8d790b123c6c6ba85b5089202240da850707be0d9c3a987a90bc6107c6b585ad1bf13c6e018805d086e175c30f8e4904c60bf41e8834e9e3315dc1244195832a04fa78bc03100ba1d6278ac5a104913c4e39387a51c65))) (q (ReplayFast.packedGroup 6 0xc662d6803f08110c5e1e48d8484c3336c1558d45011e098431e8d7884c300246628111011e17441308edb00123314022806b00ce35d469184230b6a07046fe4261801233143118111011e17440228c31185a355c18c82610c3e099415b82b31aea004c005833f1a560d041cf8317060e15ec12543199aae002466286230222023c30b8318868300246628045067e34ac1e883e919a10cfe2da842308610c6619f8341011e17440048cc5008a098c008800b00d635d421185b5063234ac218c01f0b1a132218ccc31185a0c641f48cd107a2182a1f4c5b5001233142118f228633091412483190af209cc1cf42f18bde09ca155c08f0ba2336c2188d791cc218fc03580671aea348c37382ab0dee1c9c1788009198a1a9c2868d57038222ca178c08f0ba20ac4130863f001233146ed85e91a5616142bc859d003e08e411d86211afa09d42ae83d506220bc41f486be8dcf0024662841d08423ba42f44431811e336c0048cc508620aac2b7c42309c711e46ba42ab801233140228d8b19a20aac695801f0f510aae04782b10ba200246628c31185a0a1401b826304920aac03385ad1aae348c6b581c108ef008403c44318012331466d8045086110de2988139096910c60048cc50dea24ac04782b10ba2098c0358d7508463a92047c431011e336a218c4310ade2752218c009198a01140258436811f023c6bc84e31a56163423b843119a235ec2d88009198a1b9c6c54df9855e3c0a6c5c01b008a3a9a271c4771af6023c6bc85b109c6392c3d58d8b1dce35aa6f9c135063605f26c5cd7b011e35e42718e4b0f5611dc2d885ad007e10ec20384cd1dca35f2271c4e31a46002466289d50092012c6978d8b1ae937ae274842b1d59362e2eb82ac93ab11dc0048cc50862334400d8ea889c711dc0048cc50862334400d804709c639423acc31d04951cae2668613807e101a271c6f50e1624ac6c78009198a011c23b843119a235ec2b78cdb0f9a0244084872b1aea34bc27185d71d72098a2b7c6f5125611dc6bd808f1af216c423d84dd881e35d2264ce2700ed11de0478d7909ba348c23b8d2b0b1a132223bc009198a10740478d79084635d42128d6b186230b42d68dc1007e11742318407098211dc29844dd886233440478d79001233142118d751d1235ec15685d708f634bc66d8049054a024473c8794899310c46688009198a3a2400d8047099206f403944c9801233140478d79084a35ac2118d75083a10c4668801b186230b437b86f50e4e363c11d84e30ade132423884dc8993118c26484010dca16a468283151af9138e0478d791af601ac03284e28adf0024662808f1af2108c6ba841d1af63ab423d84e39a5e1e5466d44dd89c613742984431811e35e40048cc50862107421184251aea35ac01c8467089a370420185850aee16a469584b7099e0ab46be801f1a0a348c18a81b90266055e0ab823a886300246628431008a37aa218c431011e35e42b78d2b0b1a1d646bd85b100123314373807887d30fa46ab4431811e35e42b78d2b0b1a35ec2d884310c261b9e7258e5a886310c46ba8009198a011c0248d231a5e072437346138eb20024662807708623c2a2b7c759086235d40048cc5006e27546828d8b19b601142b7807900ee06e40888d231a8a0ab41428f188adf362c66d8d7b011e35e42d886f51c96184c3da87ab1a8a18b42f0856f1df127564ea8deb99b6362e218847b1ae9275601b87591b1627546a24d8b801233140228d7b011e35e42d8862d053e044403b86f91c961d1c3d582d91d0e178413a8d6b0b1238c41918d7c93ab002466280450eb2184c3d4c10f00ed184e01b8e4b0f56184a3cac2a51d151d662188d750012331400f80211a5635ac2d6844c8c170a0c1cf444d885211aa218cd7b011e35e42d88009198a113408384311bfd11360048cc5009635ec0478d790b62182c00c8039006e00d46b58d2b1a0a162c2728009198a012c2268e4b1d2d11360478d791af618ac6bf862d1a8a188c2c5872d089a37646ab82751de5182e0048cc51af6023c6bc85b10c16336c218810f1bfd184e6bd808f1af216c414282490b0a178a305cd7b00123314025808f1af216c4305840e8c23133c372460b812a0024662804b0ef21bfc2188079037a070c6918d05087b01846c544318012331400f80211a5635ac1b1c5ad087611aa047c009198a0d8c6a2811b011d0c362cf843d08d5023e04783631a8a35ec0048cc5186230b41868d75009610c43d4842119a235ac00d8e671a0a184437b86f50e4e363c0758d2f00c6182c6958277088608dc2cb830f1e4d18467338d0500123314668801b0997070c03944319af60c346ba83631a8a10c42658d2e886310c46b58d7b061a35d42dd8009198a023c6188c2d00c6182c7088d2a8c1700fc3ac4573807a3af2235c0391d9d10c66bd830d1aea16ec0048cc5078f00846ff430d88f6023a075c5bd1ca9023e1b18d451af600246628cdb053e04440478d57061a363c38580eb1a5e39ac76e430d811e355c1868009198a0d8c6a28111008a35ec37a870100ee01cc1e38cd1012210c46828e25037235d469185bb1cd638e46974431878e334420e8009198a10c46b584211bd635d2218c30d0b3e00f418584051a56115c13b80b0878f1ea46fc8d74861b00246628019003e00746958d050617) (q (ReplayFast.packedGroup 6 0xadc6ab424d800e34bc2db80e5007a0ccc69185e3026a16142c685891a5635f419184d3049a0c643eb817e856f001c6978009198a336c1558d790b6e362c72587ab056d0aae73380e4851b18f42f440e5800e34bc0048cc519b60114682801d0616355c0e382ab020e01cc0728d23051a170c1b2c5b71aea12b46bc428d99b600246628045000e34bc682801d0616355c0e382ab020e01cc37a8d8f0dee1c447328d4506ca35e414683671ad50dce01b824886cf002466281c7003a04ac66881ed090212ec1898158851b001c6978009198a0c2c6ab8d05003a336c02281c70556041c03986f51b1e39946a283651af2167c047863f0b8a0024662801d008a071c08380730dea24ac14685e886cb001c697830b1aae00246628cdb008a341400e81c70556041c03986f51b1e095c7328d450dee1c9c6f68d2b06ca35ac2d6803f0012331400e8045038e041c03986fb0ea61bdc3888703025633440f68091015a02bc13a845706e610241ac83d086cb0c2c6ab8009198a341400e8cdb008a071c155810700e6392c3d584dc81cb1bd438b8d8f0dee0ccc099825101ca063a155c009198a336c0878d0506ca0aac1ee8009198a0c2c6ab81c7003a336c02280730df61d4c2168d2b06ce0c241898d7d0b56091a26ec4251dcd0dce01f83731c6110b637d8753001233140e3830f06cd0f4625b815886e70c241b34365855634140048cc50616355c0e3801d19b6011413a83ad06e6351413080730dee1c9c11b8d2b050a2602155c3650ada34140048cc50616355c0e380071a5e007415583731a8a0f447778d96846f0c3c11b43d19a0a0aac1b28585011e10741e88d790b8a17a21e8c41d0b0a162c2c685891ad634ac3958d7c86cb0d946bc8d05001233141858d57038e00741e887d91ae90d961b98d451a0a0aac0048cc50616355c00e8cdb085a1bd46c782f705320d92216c009198a011408787c886cb001c6978009198a336c022808f06ca09521b9cd05001233141858d57038e001c697801d19b60114047811100e61bd46c78e6506cb170c27142ab811e190c31e8d45055635e21a3c59f0f8d0c2e1858d04863f098466d430b8012331466d810f0d4e35e40038d2f0b6e0024662801d19b601143b880771c961eac7738d6b056f178c2c2858d0b1234ac6be803f0eb10ace2d686128557001c6978009198a007466d8045011e044474787371c9601cc03b81b90846348c6ba85cf05590986004810f198908d601d830a800f001c6bc8813063e001c6bc8009198a336c1558d45022201141308d2b003e1f2437b86f90e4e1c8c0498d7d056e348c0e082b306120c3c68284d1046a05ea15bc009198a07241308d2b19b6023c2e882ab1a8a001c6bc82b3061e341409a80670012331400f804502221f2437b8727012635f437d8753063e1a546bf83650662099c6db81af056e0c862ad8d8884c3001c6bc8261088e376a18fc0071af2098418f8d6b0b3e023c2e88f1c863f06d40038d7904c200246628cdb055635140888045011e008418f8d7d0b2a0c846ab83471a5601cc37b872704760c540ed8d04868f17442d0837306f20994005824a8643002466280210f921bdc39380931a5614346ed431f800e35e4130831e846b07ac0ff83df04690c7e04785d10b3a14342f442b38012331400f8111008a01cc37b8727012635f437d87530d2a35fc1f08366851b00246628045085a107426e40078012331466d82ab1a8a044404785d10ee20a340da80010dea1bec3a982b304c6099414c8331000e348c38a8e6f1aad001e0ff800685671dc40048cc50556351466d8111051a06d400086f5125601140358ea51ae90a360048cc50556023c2e88c31185a0c7c68283211a5615e4033871504c609946ab82b705660d1c0e3839f0012331466d8d4502221fa409783df006e0a3445683ab048915e63b88009198a336c1558d4502220c7c6828d2303721fa424888ae86431dc40048cc519b601141558d4502220c7c682801d00ee1bdc3938261011e17442c68ded0476355c18a8d7d0e2a348c0dc88b10c6e1a646bf431f8ee2002466282ab1a8a336c088808f0ba201146188c2d063e019c09a826304ca0adc1598343068e0e7c6ab83211a56007c2c686e700ee1bdc6d487271146024c11d8d6b1afa0c246e5432180760c8412283b51c690c7e3b88009198a336c1558d4502220114691831f0f5215e400c801f004234ac3e08d6a8af300246628cdb008a0aac6a2811104c21dc4691831f0f5201dc37b86f90e4e1c8c2f78d2b0dce37642bc81bd03fe004c458817705a607ac11a45ef8ee200246628cdb008a0aac6a2811100ee1bdc6d48d23063e1ea46be85890076092c2d68d6b07fa12dc2f7817c8f5335f42c48009198a0c243d486f70e4e1f2c11d8d2b1b4a22bc3ec842f1ae91f2e0048cc5003e00846958d6b1b4a10ec45747a98012331403b8001003e369469547718012331421183d11ae90c7e6918009198a0aac6a28cdb022201143058d2b003e16343b88309063e08ec6ab872d0382392c039477199b60aac6a2860b1a561b9c2f784d102f91b9e0048cc5006a00f46688d6b068210943968e4b1b15182e01d85ab0646092a2f7c0130af3348c0048cc5011e174466d87cb037a1dc2218c039080510ae2158ee087d304446ff43d188f2023a1a0c58d0885) (ReplayFast.packedGroup 6 0x240c2fb896b15b6045c1c38399052a348c58586291a0a26dc24b881e8bef25ac1c38399052a348c2518b0b0bd6341431485931c461ca43d985f692d70e1c1cc82951a46128c58586291a0a0e1c1cc829503d207944d689b7053e2c0424b810492070e1c1cc82951a46128c5858d05166a2c1c2c986290032078c0f282390e521d1c5af8b01053e240c4b5820f05b12d7e0f481e51a5d2cd628f852f1a4600cc237838707320a542518b0b0c5234140f481e516be388c39487b30e8e1e745d38d2f16692e9e14f810d05b12d7e01989b5171d2c2e6828b0a962700cc5894b0b964614bc0f1851f11e22c2c5af803d162711bc4da8bf8961707b459144a39a460e1c1cc82950a5e079c0f1851f03d2371401d846f09462fe45918b5f08b209ec0f689088947147c29781e903ce37142378d2300620e1c1cc82950bd618a42518b15159a16446a28b0b04c616bc2e58b131635128e13d84a3136b11644da44a384f618a457381171ad62e9c13185d70b962fb45f88423136626dc251881e9ad70a744d64d5789ce0d3a6a2c29d0b7a01243dec7bd04a934166a28d05163d351613b827b173134be09181049a5716d46ff4d2383ce07a400b4d0584f22c1a668c1e903ce16c400b8b1383d2079c6e28b15003200c401d8acd160610946de85e109761eac5938e4b0b5634140e38cd11625341603c826100962c0466dc47b162d138e11984e299a30c741234cc58a82027404a8531071207e2618c22b04621f92617c1a1034a005a615c3d30ab6069c1034aab8a8e152454f4a4987a6066410149d58ab6066c10249958ab6066c10345578aae3aec24147cb9002084c40844e38452087447344dd89ba1f2a26fc4df0a61137626e89950a16138a4c4c6971a8d138e2718a86918319f41ea855d0d7d228e33d85590d7d1c561d988c08df714fc6cc44dd932a1f2c26e850b06f61c5437d808c8e2b1c5455982ed10e51bb6258813e89bb265426e88a30dd91e4e1bd879293030eac1ba83ee8dcf13c4756834c8a9f34740ff8cd889bb1f2c4ca84dd1146153c373837b075e2924466c3cb05c60faa2a7c8cd0da6153a466c37b119a0f3c1f783af0dcd23361bd808d05c6153c4e048c182ce07ca2a7c6e70f1e2adc1e1854f144e2ac455586c70bea223a458c5a70491228e28587ca8eaf0f2c3ab489d8272226632c84b4911f0b242f748138cb6023a3e5c995119a085410c8873092a27d23e4c37707dd1f1e2ae8dde8f73019c12f47a98db2134a288c6d307b1116e22d85110ac91e4e1d783ee8f1f031c6c1475785c6361213fc26b059209fa078c45501e117f637587568bf717f42fd85828f0b0f2477e45798db215e226ec4dd1329136e1e884da8e470ed406281f302b605941b7851b00fe005c70a87230eb3048404f40c181821d623b8c60d0d711d6605b801681e303c404f44e3843e2ac226ec4dd043e138c55844dd89ba2a1a3a9c53f1b011cee1da853f06dd1cae1bd83ea8e4703140f9872305291c461e786d3075a1ade1bd83ee89bb137427187110d6e0b9c376cab1043a21ca35bc7151562084c49c83ad07d60e3443986b7018a07cc37687238522059438cc5a704951c5e0b383288e2b0874558471186f6137237dc6d915651b9e558821312711ade5588873042624e40b38695818a07ca31fc2e90c731b64309c37b011917be306856c86cf15ec1b344e38a16137646681b5041a086426e84e3156217bc1b789388bdf14fc49c457986ee02322b7c6d307e115b631c86b889c7085443944dd875a0ed444784dd0446084444e44dd918208344c444d387920dc41f7440987ae1022240c3930525110e0b98d8088730b8c1e583f0886b14fc76c442d8cde1ada0f7c3a50a7602ac0a881ee881303dc72243d18f0a1f821b7c0c503f10d9e2c085fe86cb00ec12243238b42091a18fc53f03f10c661e4836f07dd0c2e2cc8442857300c412442b788723a72150c09306223c6a130c045022201ca09bc5c304a9023e09b8306800304540004007811e11f4003425789763b8a126c7930666379a072c063057100262db85e2800f09840048cc519b601141268d6b00420c7c03b8e4b0f56001c0728ee71af1039635380e4800f03940038d2f0b6e1e3a072cd570012331466d80071a5e0a840e4825701ca348c19981ff1d262262072c261001233141268d6b00420c7c0038d2f01ca38146ba40e58542095c072813500d213a40d74257801233141308cdb008a09346b58021063e01dc37a8d8f000e34bc198835104ae39b41b242a19aae09840048cc519b601141268d6b00420c7c03b86f51b1e001c69782a11a460d443c983331d5635d46bc81ff086a1c62155c33303fe2572150c1d101c909860478009198a09346b5842109c5093607280071a5e00246628cdb008a30ac617824d19a2399c2678d79055634ac00f82a104c201dc20e82a388ce1b92150c58d003e16dc02286f70dea1c9c6c78dd904761ee4745825705f60e9415082a30eaa1cec13f42ab81ca133c1268cd108ce0c62126c2ab1af2039401e824d1d7a35f42c48009198a336c08480910036011404784cf080e100c2d684571a560adc37b856f00ed0ade0048cc500361c0c39380af012608ec0f58d570612076c0bd424d800e34bc0048cc5055635e42db8cdb083a362c37a8d8f008a095c72587ab049a)))) (q (q (ReplayFast.packedGroup 6 0x128e1b683288823007c00d8b06867f135c0d44323899a1002123c04b067d08f602b87d2821b024408687748353012c20841438bda382a0a0c1e703ca13a40d540a78b66178a052c4d5065a12ec18a89d08147169421d807588ca1012037c38707320a54691806f17922c3c03a8bbd007e00f45a780330032050c5e28b871c461cb4725827d15c2078c21d81a9014e2f040258423014a01dc483814101461baa053c2ad014d06a65e28b871c461c9c3d2859315c216bc0d48423178211e45e682378c4a177a0d4cb8704fa26ca0a1c03f161e00f41c38399052a2e1c5e4827d169e0e1c1ca869b17a20cb418a8a14814f11ec5b78b31021217da052c6fd1c4501d60378b0f1792348c1c38399052a14bc28f83f70b22116423780a704fa2e1c01d8b4f00622b841fb801903c6147c295814303520fec3b5876f0e0a1bfc12385ab17a2135425d8a6b127602940a48074835310941918bc4828700c4570803b070e0e540a18425178a1a9c34d8328828700ec5a7803115c200641fd876b0ede1c1437f8143022a01d603a80051d85050e01d8b4f0062070c57040a78a3e14bc1fb846f00de2c3c5e48459070e0e6414a8a2a80df348c1c38399052a14bc28f81a9163e08dc2378bf500de2bc40188d0509461124603802f0062050c59e81e3024608f441f8907014e289211ecb5b17320e1c1ca841f182a0cbc5f08325061e26ba0a1cc0700622e642cc802f16b600640f18091021a01440f687fb015a0204380870911121b7c3968143047913260f284dc894711e40d48d2300de2bc40188b991a0a08dc5fa8b1f18460c2c3948747094630543168ba70995128e0d48d2300de2bc40188b99163e00bc5ad82b708f62cf42748b7b0232039a037c1a91a4608dc5fa8b1f0032045c0378b990076132460a863d09461094695463d8352348c11b8bf500322c7c0378b990076132460a8425022e2cf46c586f51c96363c3d58e8f175e3a6c611863d08f237fc603463d8b6616d46168c0709ce10bc75644c996b62fd408b84c90842301c2e4847908f60ab46118b3d16f6024414f80451c0617da264cbf516b6132437b8da904ae1a6c61344c9822e17dc03b8b7b009612b4603406f822e0c2c3968e4b00de301c025842100ed01be264830b0e5a392c392870b00de362c265c47b167901be08b806f08f211ec6118b3d01220a7c07444c986161cb4725800104c210842644237963e006401f8033007a34145cc8af116b6045c11b85f716f6132c60a8dd90e4a363c31e800100e6108c0248c071bd62eba31ec1e703ca06d40e38e3d03562f8419884e90686301c7368bae899700642fb8b7b095a301c02584ca8bef011c0dc807289932cf4251c47b180d08de58f86f70e4e08e41a082370b2e30545f0869d184d02c6048810d016106a6264838707320a5469181a9094609ec297851f0bee0fdc22c846f03ca25b40f18909070e0e3c1098211145228642b583f08bef0e1c1cc82951a4606a426485f7094609ec0f18ae7007a2b4c08c81ed0ff611f409745f7894609ec0f18033005e17dc5a981ed11e117de28f852f006611bc48144a380322b340198031005e2c546828b070bee2c6c34d8b03160e2c541c3851f072a14ac593832d09aa128a2fbc5910c66376439387a508f22c5c20f85b50bc113260d485f7099211e458b44c98bee06a46918019070e0e6414a847d160204442648b1b0f5e108458a803f0c7a3414350874916511ebe00c811109922c6c02580770dee36a439387bb160e164c3d747bb8032079c0f48dc500762c5458182570d362c9a3d7cd0504722c1a264c04b0c66161c21185b509911bf637e872c8e9318d451745f784f60e1c1cc82951371128e25d8315142106a62518d23003206a42fb874904f2164c11c87250f6a1ebc57a803317f11ebe14c8399071e17ac314860f0b761ebc0198dbb17d91ebe1cc838f1b762baa2fbc38707320a5414c85f7071e0afc297851f07ee11bc3dd896b0bd618a44da8acd0f3a1ebc6dd87b51c262baa4dac03102322c1a4b5caf500622e723ddc591003209e411c87250e521ed43d987bb136a2c8a3ddc5eb0c52183c3ce85bb19b517de00c85f70c521eec566803300622c546828b070b220b6411c87458e4e1d123ddc62904f60b643a287b10e4e1e7471187498e9200fc0198ada8e932b9c0188b8e8bef14bc28f8b2315ea09ec58941a987320e3c25182bd057e0a6469180190bee34140d4859304721c9439487b50e8e1d2416c86330c5218d460c86a118711d261cc838f0532045c5918dbb0bd618a430785bb162d17de1cc838f09460af415f82991a460e1c14a852f03ce147c0f48dc508de17dc08b8b23161636ec2f58629162e16ec025860f081e1ddc3dd45f7807607a40f38dc5053200640f285f712d618a44db8b0b04f60b643a287490f62392c3ce807316a606d40dc81c716e62f641a18e3c96172c542108cda936f18a40f481e71b8a01dc37b86f91b521d1c16c827b162a2c0c2c88257164e334434d8b1a92d72c8c5fc890384f626d22fbc1e903ce37140258cdb0bee11ec60545f78c5209ec16c87450f621e7423d8bec8353006429785250a3e14ac6828b07173a045c31482d90e8a1d243d88e4b0f3a2e3c01e8b49035201cc025847b172506a60f381e5036a071c0dc8b8b16d20d0c0d444a38946) (q (ReplayFast.packedGroup 6 0xe5623285fe865f01840d9432384222a32130c05704c108e6015859904710c3632285fe85430fc435183ea851f08ac10f88848513084c44642618b8639fa0a8c1510fd6052c3fe415182a205343f2425588ae09462c583fa83d310a42328dc083cf0db41bc81ac814b00dc0524041807e01020dcc03d0511055e2e08e8c828f191c2e5859a815f0abc24140a58b4e0a3c124406f9c3237bc3f24041850e22c2011c02303720294603804b00822fd40378b990056008c20e81e303ca02bc03c80770f16142401140af8046111c60a80a5180e16d40258041015e2fd2052c42f004501be0118157014a00c4578804117ea008c0258447182a16d403780af828e1bd2037c023088e305403780a500622bc40258019083a01da037c0a500622bc4005803700de2c7c0208bf5020e04240578b3c814b008c05284471829029601180a50373112457840a5804602940abc42f180d02962da80a50b6a012c0208bf50042008c20e81570dea3aa20abc04b00822fd40a3c92b068d029601181e303d22c7c0528b3d023e121406a40a5963e01045fa8023083a078c0f483c7020e044406982851791010621d80238046002c0208bf50992029459e806500b201846038af116f6108c60a830d0b3e399c72c8b1f080e2d6c61381e7003612dc09981b91732165c18a8156814b02945d784c900822fd401180430016051c5bd805b00d22bc46038423182a0c347338e59163e006c08481e70d4e20da0f3ce670b3e1d120bbc6a70651051e0f281ff12cd041614d81ff12b10296264804117ea008c0058387072a018c035805d167a301c5788423182a0c342cf85cb1cce396458f840516b6309c08486a70bd22f84194849f0626208a020c1e509ba008c005804115e210942108021182a301c3ba8069175e2dec0528b990d4e1a6c5f08c2703820ccc15040a5804601a45bd800b0eea2ebc0328b3d0b92010c0528bc90e120a6c0e0833304c2382412840a58b423c22020c023001614bc1cc83870a4a016402e805f00b62cf46038b7b083e305402085a11e2a029414a80e78f42120a052c1e502521d245a38bc880832dec0ff8baf071e0e540f28041163e04a41978be106960ccc4ae40419732079c1c381e3072a01045ad81d902f205dc26886a7064d010608581ff03c6079407381ed179204b43fb4023870e078c1ca8041182a029458f806f04aa008c5fa8d23015e2cf4264842515e200bc0188e5f16b62e645f0832503da042c18787fc815f07a40f2847b020a301c15785b5083e2ebc02b840e804707a40f38017014a2c7c0f481e71b8a2e640118033007a2bc45ad832308ae0ffc0a38c0708f62cf40488109008a070c0f68073015e1c1437c4147808230540528b1f0046095403781e30b6a108c025840f167a02440848d8b100621c437b81470dc5103e0f481e5081d0c8e0f481e71b8a010460a803315e20e640528387052e09540378b1f03c607941918c070b6a108c02585ed02122cf4207c10505320abc2078e57175d0c8e01e8b5b00662bc41cc80a5070e07a40f38dc5052e2e6412a8b1f03c60e5423d8b3d02120c8c2d48c27065a0c543fe88390156214a191c1e903ce37145cc803315e200f45ad80a5163e09541c381e3072a0c8c613832d062a04540f687fc84ab02940378b1f008230540f381e903ca041c096812515e22cf420884dd012201142128bf51b8a2e642c68d23007a2d6c0e181ed00e61bdc3818727015e08ec22b8315184e036e2d48322814b010460a839903ce0e1c0f181e903ca0294094812b15e213742128bf51b8a00e423380da814b010460a81e5014a2fd4691802d15e2109426e40a58072119c70b4041808202943d78af0814b01041868bf503ca00840528baf0092111460384210b86383c4b08dff0ef2041c39c82550532038c6d08b3c888b2ebc1cc81e7070e0e3c1ca81e908f611e459e8c2305820a9400b8037006a1a6c5cc8b5b184e0cb418a89ba814b01041868bf507320e1c1c7851f072a14ac2e58263088a36ec3ba864f006e00d42f48b9916b616740528c26888b01041868bf503ca1f4c60343478842103a020c445180e11ec3dd85c91ba601bc32781e7070e078c1ca81e9068e17a42ce85a1002e010435384ff09ee0c9c0bd47bb80de193c3dd444583ca1374037840b10862ebc02b8b1f109a04942228af1082210845fa8e670d4e20fa222c06f0c9e14bc28f8445011611bc434484d80de193c59e884d15e21eee09687bb011621a628584a6909b015c58f81e703d21044210810917ea399c3538dc5106d210e29785251baa3984241483f83d2079c6e28115106f2e645ad8be1038e01cc37b86f50e4e363c049807b184e1a2461647d3884213723ddc64f0a5e0e640f38387071e147c0f4846f1b8a167c78f82970b8a172c16082f28f5f04a4769477583ce07a4035801681b70a4c06d4749806e078c0f48285024e034a3a2c387072a1a9c194824a8e17012403b47098d4e2f82380c21313151bf640c820d100d1b7e0358dd68513079c0f182888d3b0d043a282d88d030d2c31ec3331379166e2cd85e8887f26140718a3a80eb1694019843f00e917b64378803015620fa208c1e703d210446e285ec8bef1a041a7432388760c8a2f6c01b00422c52265c4cb0b2620f416488688b270b141668842899720dc42682d31091) (ReplayFast.packedGroup 6 0xa3e147821f136708ac46f48eb8a7214d44a5428f851e257a473c0351365226e10f828e8e03226c380892c9137087c11588ea851f084c47c4289851e0a24147889b044a239a147c231051d0a2610c82889817169420049ad80be00c4043483f80622a323f6c859045224823e5c16b02ba28a23d0c5630f42060440082250fd90e4e1d88039007a20fa1c2c393070a0cb2271c4e30f9608ac10f87f6903f207c4d64bf98a6e2a3a4dfc3b303c626c64c2839e935b26fc5fc89b0903f26b440f4959901a257c16589588a3f031c28f4c0790de2236413821d12bd21be10f8233101916061d981e30b0221bc4464bf9858e209a5fac5370a6a2ae25f8c5631c362fc410c823110212fc63f3821f0fd9207e40f8820935b0b4416589ac910b0044442481f858a207a5f6c0f913a905fe009800b02fd2f8607c8a4893db0f4c33c49a781f2054a38cc29500761c6209dc13b1799191e2af83cd0c8d0dfe17d837e8437086c4f643659c6e0d940f9465b8a8207e210dc21b134d0d164f089d306b227b2183c0cb050305940f9422787b62bc445181ae827717b41d78b2707b615841038345162a054c06e81e30d5a04ec1cf809b050207cc45181ce827704ec32d830683eb150c0b281f4841f083c113821b11d9083e499820f131d1d8e3b1842c91b3236410a89a6936f156c4db46b7879a1ada4eec3cd13b91aee1e086ba83eb03340fa4bd980722692594ca291652005a5e8c5d31bed12f61fc84bc86ff09ac1d2837e979b0ebc77b4bc9889239f2006c00d002a05f24b6c55f0a861d5422888d712d92f162d385fe867b0d6c19e430386060d325e0c433010912ce259865c8d77153435d461d8c3a17e23a5c3cd1b551cae1e6872a829f06240a746ef8b92160a15ac6d30d7d026e15a809a829f0f04337874b085905160a2814f0ddd068e0d186e68f8300fc3e042e585ca0f2c1f64bbd806e3c825d7c03b1bc92e7620a85d895eb2e3c57a80d69733163411d4b93801605e25c7c0110016035a5c5c02d1d952e1e1d98b6e96f7269434b8ad296e72d7c018832496df059c1b9871496632cc416045598ab21b0a426c3b3109a05cc1b94b5f864a2d7c12446018b4e180235dc66f0d75067e0d1819f002d2da6132806705752236357888c95a700d401b832a84cb099415f42f18a361154481409b81360bc24b6c55f15a5181e22183b303c6150c77f87550c0e25b441c437396be0dcc1924b5f864a16ac1944adb8abe2b6a5adc3b302de0cac01b81f296a701a40d7473f8d8a166a19cc3c50e7e0ce25a7c163065105661e7815896931b4c4c04b47879a362259ec55f1b291b5636c82f282b31b540ac4b3583be13fc0d94b318c3e120a594c1971d2518763d987a684cb187413282ba964f0f341f74b238ba21882290c5210176027a33ac0671d2517ee25786750cc617c2229c5fb08a6160a58fc66f031231da58dc2fd06952c5e2af8b15840e01846c44b13876205bc06581f2961f020c583802f03e52c2e6c3842c960f00b40414b038a2e146c24146c1805a0212068c54101a117063ed842c8a4b157429284c90d8106660cc8b030b8126d62af8207136a3622581c34f0baa098c031820296030bf433e834c95eb003c0d74af18cfa17b2575c54d0ee1185e13683d70c2d21362a0884c8aaf019c2ab4ae78d9e0562570c1af05fe04d419246178c2e36d256dc38b05fe2b4e5148d88936b064451446158b8a160a0acc615136905560ea82068007056400181548207066c08145338a66366219cc339054d2b360cb8ecc951b01640434a2b848219941954a29820238b24dac55d0d8103fe07f89b4944b08fc0b5832a9433019c1314a118ac236524dcc15f02de005a4dbcc2f040d26d607d80169367057400b49af840e235c0d745f1860219720abc15704ad114e22985f0930b0bfc00b496d82be005a483c2bd120e0afa481cd81120607e24b5c0371e29242601b8e2e920f018c1324903806a035a478c1f91b0200d44d2488f8d9e166a446c301073d20fe41f832c9113019c6dc4885802a06ba438c05d04bd21be04d827290d315841ed86c2909b05cc0fd46e38a821b8a421c0371be1110e1d9844281a30ec40b980d103f520fe1c982968cff19dc33f858290730ecc6c04837878a223a391c6a30e450ffe22583fe9007078c66247d38b323c4a3ddc41f1d7d181e00686068947199c2514771878a1dc22cbc5471b3d0f1e10a83c6814f162405343998b2e0e622c9c2cb0b250d1e02583468f4308cc618471787661c5a3cac0490f2910b61e0842c8a4b1574292440f80be103a09bc057026d0506034814084af00a412b436f876a0dba221c541088510ae01e842a8f171684125477980aa393a3bac3cd1c8916ee31485bb053e1d962f5860e8eab078c3b24749875e05a2081c55f02051d1601f8f048e1301ac75646f9879a2652371cd8103f202540b044a385fa05cc251442d8a9a10b235ac55307aa1afa081c3d70206082a351c0c50e29144e33e834e834f069c76b43399b0e1ae435a851306721d5233cc55f0c8f03e46c445ed8ac20f6c35f45c183320f4c1a5459b8c2a0372297cd8909b912061d88481064d149630d86790d79147e2a181f8899318642c14445803e16343ec441180923a2a207c4330f5d0ffe2e58ecb093e17a21e3c20d0432201a1ccc3150475))) (q (ReplayFast.packedGroup 6 0x307c75085d7065611ec60d8bad05822cec19a82a513792c065ef8391072e2de46258bad06960ccc4f245d38d5e1ab42e98b009897187c6ab8708986311ec59f4c2d983a2fcc60f8b590caa055a0b6c6b10d5e05b2603c02504a10e5635883951795300e01d8df28147107c12b403f807e0e6c1c480a2977b161c2c48c2903d2303a5dac9a30bb207a461240a386c6028c14a4b9d95de2fcc5d68bc7180a2084010811b1c0911362d68b9d089a2c725cec39b071202840f482949727107427888208ddf1ac435786ee971700dc142811d13491b86211804b0dc12d263258b4896f704d40e881ae960b071c23b401d8d6214b41ce85230a3a2ffc5e88bee8037006c00e8b0496c31eb403e44299346188c5a484291756302402485870c4a30342e68c110fa2107415984cf099a2d5c3cf8c0e8853268c2d686b10a5a0e74291851d17a2173c2148c370c4a001a214c9a30b9e10a46128bb30b0e01243e8841d0566138c2668b610f3e30d2214c3f70c4a2d4c21482b309c613345ae879f18512dc621180490dc12d7e22c83fa96a72ea45d581e917612d263588b48969f1ac4311862515e62d261438600963711e457b4477884a11da580c4e70d052a36211842517dd08de2c382368e9f0cec26c874e94b730042108afe938f2bf4608842117fd263e19a833b16e124ce56f8bab08422ea2476c3331701224e608841f17fd1d3e14e8a3a8e872dd45d48bdb177e3bb419981bf0e9d138e2d6842a841f138c107881910ce084440342898512224c3a18217041a24ca3a1c98f044623b216cc2d90e861d1c6c787a7026e177c2c48bb4936f2f1c5d6839b07220af460d829d178e2f7c1c4839107d60f7c51b49a38d621abc2d6858292d716d42db8baa847b25ac59c8b2f047a2d024b5c92b1b1e3a3c5d987cd175520866028bf308422bba3dbc58b0b122ff211ccd9104710b9636c837705c91e7643f85f510e91e462c5841f1c651e1e1d781f282af0c4c0ab477b875a0ba41f8472f840e1372373c3db16910ad61e782b48d9f15541e682068ceb00842c883fc8437301c10d882e8cb711243d7431d863a2ef2326c05b005e39da30bc4bb14b517ee00d8e988be30a144b545bb88b200943c3879c8a8b1b2c56545278426243228ac3af0cb513de593808d075a0bca262ca8d090512e60098b9289670f344db448187920dc41f5414f85f6053a229c2d307cd113e1ac83e6884f0db45804399824e2e2a013c02707310c1618284b2882b015c397432f80c21312195c0690dcd0c061d989b9130a0cb217fc3c1146d08fe11f8271912e089446f423f842608644434163892e058a0d9c16b047e0c920cac50d1cf505760ae8194834f15242a585471345058e32081630db22fc427f86a50d2e1b640b1832f034e0bf438b84e2834f138c6cc81670e2e2c0c0ef82ff00d206ca0d1c0110016034a0b6c5d70b05058e32086510c920cbc2af816d091e185c1d886970d4a1a343508489090209040d3850709ee068c24185270c9a17c40b182710cea17620d1c32b173a068c194838b05fe2d4a0d3c32f0abe12240b6848f0d2e1a942408dc104821a8430b868d0db21b3c36286230ac62fd41808483089e149c2f882710b5e27e420a845316f6069c2a485650f221dec25c8ca3194a109c62585870b76370c2ef44b98b16107c2ef8cad195e31343d185eb0f6a3be220ac415084610946ae8cd30a2a34da20ac415034e1aac2a485650f1a12e466a8d650a2b044414f8820897310846018d6f19ae145408884b91059114e6448cbd197632e46278cb7195619542c785eb0b761e6c3db44159a72108469f43018762157c24481e508e210542878b4f0a8a0c0474981d1065110562fd841504e10e4e1c9840284e3160c1388452909b387c251c827059708c43f441a7834e20d20d1c2fd07a6068c58d41a7938e0b2c4f8416d8c8205b40d3855f065e122436c86670d4a128c241864d02e6308a251c6a5034e13dc28386d9065e308c1d9884d09462d7c1c58b5396a6080a326c5270a3619325cec16300d23a4a5bdcc85083e321a326cc2d09a914162bb841a82db14140d3416382da058c7158e928aaf36c417742f183a237920d3c1a70db2308a0d3c48f0d4a122432686410abe0cbc2b1868d0d2e2d3c2878db1034e0bc46d7855704bd2d3e38b838b1b110bc61d9855f173a3a4c17882ad09050cae6d781a70e11005600a800f01ad05e609c817882eb138c77f8bf082030ec40808327065605d456d41018762040407e823f145226145a74b5f801e0bfc0b18b5e878f158c1e3432f8db230c41bc8b7b09fe1a5c27181670e2e077c17e82ff065d2dee6188b7b01fa04041bc83b10d2e28944c287cb065100e601c80d49a5714dc29a8a8896f730c436c848918460de45bd87148c0b169c3024c318db21a945f880fd02021a5c61887a09a47012c3dd4ad395a62692618cb5b1861065625881949a0b16742d08326987330e420147e78b3e101a3f2c5390a6e14d449d4393807e0e4a1e3c3f5078e158c1fa87e7044a1fda1e3c3c704261f9266dccc519a31fa4406c21910193316117821d112d30e61d9816f007207ca180c2ff072e0c046cd4c31876626144dc8328985b370419540c38186005a15cc5a70571065617f8194984f14dc43a4c23982a3066413822911f13056119822b0ff1) (q (ReplayFast.packedGroup 6 0x82c28e838903f223840938b1d019207b418d8b58824f148c358852d0d5e0482084c39107360aec291820b16722eac5bb8105178501b601b80590a460074358852d0d5e01b40848c05024316840908582821300dc02d801d16ee01745d58059167201fc0da83090a460e441cb896b01ce07745ee40e784160d5c199834b104a25740718de880db00dc0da830900b60174036841f02120d5c093824d07120e5c0738b74824f0e241cb8ba901cf0764073410987120e5c0ee81d917b6039e729832880db00dc03f805900b60174021801d00da039c59d8bad16f2042414c812706f22f7a093c5c30666096439a871b03fe063c0ec8b5882132de45d68b3b0722148c10586b10d5a0e5c29481090c86188417b85cd06ea0d5460f84f317be136419a843f10bd0426291852d0905039e01b8059003a107429685230b42039a036c03700fe0164291805b00ba0074296806d021204862e2848282130e441cd82bb0a46082c59d8bc7175a2de414d80c906ea07fc4ac40c996f22eb41c883970d022f7a036c391073600dc02c805d057601fc35886af0b0616841208bc71b0a207a01bc031083a14b41cd8087006e1ebc091809e806f00c420e83970a52032200ec41d073614b41cb8529003a01b401889ad00be00dc0938121013e0326064801681b30e6c1c482450496169c14a40c99c923a1409f4037883a00dc00e806d019200c402f808907220e5c06c8e4903ba312c3a140d9883a0074036803100be02241c4839701b21f02076c29d1385036672980d8819326b4084839b07122fcc3a28dc1019204b4020c0750529007601b8109083a00745f982b302da010460b80ed0b1e133460e416d821211343a240ed803a042401b8bf30b5a10744d185cf183607a460b85eb0a461474358852d073a2f4460f82b3096e16bc3e08309099a307432a86610f321f0a00ec037083a090c084840b0d6214b41ce83890a4614741cb801d0e8a16b43e089a31b820acc13a816d17a20c242d785cf08ae12dc07682ad186e2ed427184cd065230d432a86610f8a1e942ef86310d4a30ea156c9a30b5e16b40b6840b055a177c11b86230c5a18ac1ca8041085230cc3528be2855b370422b874504ea1e943d187b11b1e1e54156840f8bd618942fc42ad83d230c2076cb53176617ac312861d046d007600e8bfd081e2ea430f8709066211e426b84e717f62ffc2d882ad0caa03b2207c5b708f22fec15687a31b1e1e5423d8b36855b177c11b862d053f2fdc5a48bbe803b102c35886af0b561a7c0b68583003a2f6c5d484790b5e2d845fd862b0d2e3002121c03708161074358852d073a0e2429183910a3a0e5c2c2858702da2f445a982430f6e00745fb869f0d2e2d241a68bdb18020fb45df833507c2276a121c7c10566199c5de406d806e042420e8aef15d21f04159806d0b12199c57c406d806e2ba42d689a30b9e2bdc291851d0d6214b41ce8bd115fa16bc20e82b303d201b457987b30bd61ba432a84cd15f101b64d185cf15ee370422b874504ea16b40848aef07360e240f4846b052a2bcc5a78e3e806f1ac435780370b06106435786b1006e160c2e785af02da01b4212858b083a090c56f8af708f62b44152804f053e2b8c31687ad1d1d0a7e5a78b4915e617ac3de424387360e5c2948031135a09247248e85027e005c0a2c0c101e1036674281dd065100de0368425083a16ac2d3858b07220e5c23d8037008601a4035805f15b22b7c5798af915a216dc23c8af70bd60a9406c8afd0d260d2c2e940d98caa0cec2ba873904b100de2bb847b0b56169c2c583f70a5a0e2428e8529083611e406c8031007600dc1218af315f22b4457b8ad509aa07ec567846f1d6a139c2d885eb097611640488ad915fa24ec535804d0caa05142ba40d98aee106c23c847b0b56169c2c583f70a5a148c1c8851d03aa2bcc57c8ad115ee3ad427386250b622b641058afd0caa0a7c06c8acf08de065622c810b1e0d03662bb847b0b4e106c0ea8ad11d6a2b641c88523041611e41c482ad0912124c0ff819501b2083c142877b06571a941f541958aee106c2738eb50b4e0e2428e8d81032a2bf456c810907220e5c1958ae5069e3b7a195c31b048a0a143528652855b2b6427c81ff103613fc452429f95a201342f5839b0722125c156812b1b762b8c14f81ff12e50ab6568839b0a5a2b3c04f80250122005c09885fc83ab0e6c2968389135a103c044812d013e0a5400b815d048901b6084841d07360e241c8806d15de26b40ea85a7182e11e40918129025a125c60d8b3b163a2f1c6dd829504f618a414f8a0a83ab04240368aef083a017c0188089135a1ac41cd852d0d5e0e7429183910a3a0e5c294816d17a2160c1248c1f0b9e392474281dd16f20d3c09f8bdf066e005c0608759136d04262d086ee80db0fdc20e806d0d3e30742ca810903aa2de43498c1f0c3e2eb419d839b0a460e4423c847b18360b0459d820b1d2907563498391072e0d5423d84791676043c60d816d0b4e305c2f58693183e16e459d86df05322de434f8c1d0caa1db437441098d26307c34f8c1d0caa165403482ad09d23a7c75085af08f62eb460d8b3b00920a940ea833104b21cc4399879b0e1a17ac60b80a5163a04246e441d583aa148c1c88d89035901b6036841d07360e441cb8bdf16022e4c03482ad09d2) (ReplayFast.packedGroup 6 0x2d9a093c03b05b500a620580d9021215dc08681050cd618242ec85bf00061ac4305812718022d9c2c580290bba1e943d18da912560fec3bc8457170617fc0338c3308b22cac32d8d2315fd049e35681218d662b2a082c10d0d5a15ac34b86dd0d4a04140908a00824b0e241c883ea82431edc3128156821b19ac30480d9081604242ec857700061ac45f981210d2e1a9460e8bdf0b2a30b401d8249024e02945a485ff163a2f1c22b8025021a0fec59d876f00c61bfc0928aef00963a62093c6a50d5a15ac36e838907220fac60b803b0d4a2f7c356856b0dba2fcc001852d0a460e4428e82e702e60a140bb8aef163a11bc0e481150a1a11643f7410587120e44082412180061ac43568c210d66048460b80a5169217fc58e8bc70c5e2ad4224849915de045c44041218d66189c09041098d621abc0848582824b11240ec8088821316fc33580d9000616142d385ab0212055c31285eb0c4e18a460e8c21178e19543528bdf185a00ec0b98aef024e16fc19f812482ef1cbc26e852f026a28a20abc0d90006305c5fb8c290c5a18ac32a8bcb18661a945f1815716ba05545a78173889207640b6c12d0115055601081c90fb1042606c85ab0b4e16142df8003071214740848c1717ee30a42ee87a50f4636a449580a30ef21f345ae8b7d167e00ec0e8813500c2005c04a8b21004a0ff425b81f91bc90426001810909fa2aca084c5eb0b5616142df866b01b2000c0848c1d0caa04843598c210d4a2f7c616803b024a049e3cd8772824b19ac1c883970ef21f345bc8b3b00c2074409a8e29035e03fc131834c82431ab456541098bd616fc35685dd0f4624ac3cc8655021219b45014109955a06a42248af881db1efc1fd40d9888e02ce00189f880db1acc003403f857a27ec4fb860d138100de091852e803b0e6c1c480d88037179c2c14003883a007401b80030b42006c6e08691138e00fc06886a100da296c0768af7020202cc57941018d620c32059c6b3016503b601b841d0036370401f8003003a1a8452d806d0b42034434889c70d6210845fd86b301da17fc5fb80b38c4e02ca076c62301671ab42f28aca80db000c2d086af0d62160a01fc0030b421ac4357803f0b96160a01fc037083a006c6e0801d0006168434889c701a230343508c130d661ab4499803f1692193c6048627140500fe606839b07221ab415e8e711785006e001803f0f8210741598e67003500fe00185a1006e007420e838907221a444e380b301a200fc5768c0d1786046c15086ad00da1a84609406d8c5e1acc1f28aa7093e21b201fc41d0006168406880b3006e007434889c707360e241c8806d093615ac6ed86a707e200fc52d406d883a000c2d080d1016600dc00e8691138e0e6c1c483910d420fc452d806d093e376c353803f92660af4076803e80db00dc001801d0d42296c1c8838901660fc420e85a101a21a444e3851d00da04043eb8d9906c9040629183910d5a083c0aa80ed15ee2b8c57286b307c22a8c4368229126d03b6356842117f62efc5ed86b307c227c2068c5c5051902ce296851d169217c4237403f95ee2b8c31780ec80370e241cb866702ed000e01f8037003a10744108aef0e8a1f046e082b304ea0c2422b84b706c6133c58e8b59003604540f681c30166000c3898706807f00dc00e841d01920acc283801d006e032420e8dc10566140401f40c9951a2bb420f8ae8807f00fc29683890722147403680c90fae039c06883ef07e20a1c142846f06ee1f02068c5230722362420e80d102121f0415983770cce0402084c52d07120e4428e846f0d4a04165a483ea81a30e241c882850655032601f806d0a5a148c1c8851d0e8a0324068846f12123624073c3f5078e1bf43f940d18d620e241c88b490c0219241f840c9807e01b420e83890a3a36040fc8755017a0d940b9850f0966336c46c882e80db0e2429183910a3a01b46c087d703f21d5405e836502be005c58a8bf11c361fcc4338217103101b60c087a10fe6219c1118806807f00dc20e8523072201b4211841f007e2ba2036c01d006e1074291839115da10945f7803f8e8a1f046e082b3007e1274068812505ce01066c48288806f007420e839b071200c401b80410f1609141258f210b4e03246028c0f00da022c06cc129025a0a52036c05d12d6016c5bb8bab00b22ce42918391072e06d403f81dd03b22f740368b56819301043e080310f160e4401b80590a46016c105805d083a039c06c8129011603240828b7481930e441cd82bb083e2f1c59d8bad0536077406440e7803a01043e080310f16092c2d38f21048a0e4401b80590a46016c105805d0a5a1474096828508de039c20f8c1716762de40ca8b1c81cf107404581b50a460e441cb8bf317522cdc5ba8bfd12d6397c0ec8bdb16aa01b618980e680830e4401b80590a46016c105805d003a10741cd838900da022c094812d0212048420f8127020a01043a2410587220e6c15d8ba9166e04145df412796ea00fe01f87448243007401b805900ba016c036841d011604a409686b10a5a1abc291812702422de2093c5230d6214b4357812702422eb2093c10907220e6c15d86b10d5e148c1cb8529024e2cec59985a10b06171c2e2835509e62d0c3a78b40824f1ac435781ff024e0a6c1528bc7179e168430a412787220e6c15d83910a46))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c0108609000a1eac7258019004a04443d187b50b6217ac161839b0722183c23d8dbb053a0022012c831091e20a200cc2c307360e44083811f0e1601dc15f804500131b7c5974005800218242c3802900062fbc2dd8b191d361e943d187ab1b52392c0028aed004219d400c8009020e047c03b80451671006625b8003063a303c12b8b5703b6300c45981bd16ed0026161838907222f741f583df0236209a002c0010b0e000c32d805900ba08f2000c02902422fbc60480a51632009401f8c0516922f0c0028c0d0c5a000457682b904ea169c018824b00060e241c886ad1d361e943d38da90e8e09445d384571672028c02c81230c9220fc0418c13094204241ba83ec800b000457682b904ea029458c8025007e30142c58b491786000c31d80a308ae09443b58da90e0a1e940588b3901ca00245d54001814a2c64012803f180a2d245e185a700061abc08b80011d36303431d80a30286115c5d582510ed21c2a000c58b014a2c6401280030f4a1eac6d487031c9600641fe800100ee09d425b81b5000a011c0568b7703d6052c5d78b56807f2d245e180a51632169c00186b10202191422b860104ea00fc57680d9175612146ed40d9822e012438586f70dea1c0c6c780b101d62ce423e8c0c807f000c1cd83910d5a00c422583ff01a200fc6064037886600dc4d64019800622c406c801904a90486001842f13f104366dd86de81b31ac430240a38d622f1200dc5a10d621abc00d4055804a2d7a025c3e1021214244f3402980aa03642c485b50006178c3d1892b0052012c752402981661424014844901460e241c886ad15fe0fbc084c1b113dd00a6059844901b200a43468bff1a462bf206cc0a301b2000c4fc805715de2f7c28681c911650416321812080ab00a406c8055183a1a2460f4055805201542c587b70d122ffa02ac0030a460e4408287a30f5624ac725810917fa043402a8af8821b16d41a34109814600a400185ab02122ffc49586b10d5e160c2ea8e0f1751042630580030a460e443448be916ca042402a8afc820b16d4082410980962c12082c0030bc5028e014869f01461a4c61e40a38d3e00a406c80030d26307c5ff85b50f6e015c57e86a5188204242ee87a51b52028c6e38b65096e076c6018104821318c431b800716922f52082cbff00ae2bf4010869f01b2307c3db8b81037a015c3ec8afc81db08743fa40298052000c24789f880af000c291839100ab112408440298b7e000c01480ed020a01545fd86970d4a1edc0bb810c80ab03b4352810500aa03b4014800307120e44356818102ae15ac36e83eb0242015c5d28ae516e21e4202bc58b00ae055456f41578b16055a0c0c0030a460e44084c1090e5d041602a80ed005219ac06c840b0006148c1c883970a522fcc60d86a517be04140848b7909e60d3c53e410597be16fc3358391072e2bbc0108105175a049e1a688e880ab03b401485bf0cd603640018391072e1124352805517e6306c5778bdf004204145d6834d066a2792082c10515dd015607686a508921a5c01485bf00061edc093805517f605de07285e30f4624ac0c7405582ae039402a415795ee05545f2412781da1a5c3db86a50052000c086812717ca015c5d9412788fa015602a87ba821b2ea45ed805780ae1f42082c0e502422cec1f48bc681db00a406c86ad020a03b460d810d178e0484093815702ee2b2c28484fd158e2b14365866f154a0dc45424177975a19ac1c8839717be0d3419a89e282af1ab450286c70a1227fa093c00307121ab40938ab70d921b1c5438ab109f2134c557866f14fd049e0018ab2821b03645f9810d182e000c31a8127175a039459d8ab308921244577811110fd049e31a82c301b2102c001824f13ee11245ce410d80061ac405285a7169217fc3008b1d178e115c13a8025024e0fec3b5810d0e0a2eb405880e51675049e5e3800307120e442ca8c1d0c161a7c5ac8bdf07da0f842b88b7902122bbc0e388b30a1a279a086c05716922f1c0528b1d00061d9c3b7892b0dfe1de42fd8b7902122bba076c105005216fc00186b1021a2fec2c58127184a02942d38b490bfe2c945e78457004a18dc07641278b1616fc00186310bba1e8c495877916fe04241a38af6821b16fc001847d031e1dcc3bb8da90f56055c08686370bba161c0bb410d88fa063c3bb87ab0b7e000c0868009024d055e00186b1014a169c5a485ff02ae115c31b8b11180e2efa02ac04b00aa06020c7c0030ef23a94025818180a22b440848b2c82ef2cfc5fb80510b1613920abc0030d62169c2ff84851565049e00186b1021a049c5df8b3300a23a943b987771b521eac2ee8631179602942d385ff1622115c603412780062d240908b2f1762014431884e482431ac435682b1164504362c58587053d042601884491c91041601485bf01b2000c6108c3b1802162c0828c3302122f5c31985dd0f4624ac23e8ea500a22d12084c1051866000c35886ad021215dc3108299056209845dc41098b16000c08488431656116473a8250821300640128249050a2caa082c58b00061ac405285a7169217fc3008b2b17ae115c13a802507f61dac38280b108fa2d12014c10d020a00a431686250c562f5c5a48c32805303640848577021a04142df866b00061ab401487b70d5217743d28da9024e048461f8c010146) (q (ReplayFast.packedGroup 6 0x38cc3d2872700d500660008ba300c630842c6804300322fac0968aff188216cc03980651826108c2228e33036a07040e387a317062d9c49581351d8a06a2039c06318821aa46108beb00022e8c0968aff177201f40938731084a1c9c6008ded0ae62d9a032c0430c3d018e120804300322fac0008ba3025a2bfc00f869b187e024c3928d8f00fa39a45dc40438086018c60987090bae0e441cb8eb50bed018e02186b10d5e018c61085cb00ca160a035c2430475018e0008ba3025a2bfc5f581c90889010e1988beb00022e8c0968aff003e0e441cb8bb9069a0d2c278806a80332fac0008ba3025a2bfc00f8391072e0064198804300c62ee41a5806900d7304c73687310e4e024c61f868704862e646104063803200045d1812d15fe007c35886af0a460e44031806b00ce097412d8b450416304c2c180651842108c2da89c112c2038c6ff406597d600045d1812d07120e5c2ce859f1a0a30fc52d83111399010e1c88397069a019c1a7401997d604b457f85230a520064035806718262e0c0e08043188213cc19b84d913bd010e0358c1315fe00045d18691088a308200cc0191882010c029c5d31825010e5dc85c3003231045f58001174604b457f801f0d5e1ab43448c3f01261c946c7813700a62e0c03084eb168a1a0c15285cd187500665dc804317d600045d1812d15fe007c19a807b0e621c9c0498c3f003201a460980e11cc500665f58001174604b457f801f1772010c03d87310e4e024c61f87371c960cd45c18019038201cc0708c13082e0192070ce5914b501965c18bb9008600045d1801f0736148c1c88065168a082c23c8c3b05820a944b88a3b03160384375412d97d60e6c1c88397025a2f5c0fd805900ba016c5a282bb17722e0c1a5829b0c7907ee5f581fb049200045d183110d3630fa124c1fb00020e2428e83970a521a6c61f83271d0a11045b38c0109aa3a02121c00117460c443448c3e83f730841218353182616d45f5812d03f62f5a121cc2100022e8c5f5812d07120e441f6839718821aa47298c01048609241a7824b0fa6304c2eb8eb48497074c0008ba306120c3c5b3802f09a23882124ce53180200045d18bd707361abc1c4824b16ce00bc0ec84d104920c24334817d0b4604d46198293170609e419b8a1706be22d2124c00117460e6c1c88248849700045d1839b07220c3c124c7d3182636ec6d74243988200045d18beb07120e441cb8bb9069a0cd47428b67064a0c3c4e441fb80022e8c2c681fb0e4e1e942ef87910c66300403a8c3283f700045d183411bda2cac5b381291cf904b61218bb917d6148c1c88397025a016402d8b4517060d2c10582aa825b04b45f5800117460e2428e83970f5e07ec0434243825a2fac0008ba3071214741cb83991d9607ee595802f16ce0c940fd830f03da23d20e6c02f00b6073404242418d223102093c391072e19ac093423d8d4e308211ac43d1b01084609c88d7041f0e046c040c384ee1a7205cc0b9018507a605f8e468043337462c81b718d5006e010801a83b7225c4568211110d07560078e3a83631c044cc8323127d06562cc802b0bf9063e07b8a48830301e43b84177892e1b720abc5530d79055616783c50bdd050e1b48dce824315243b8411f879a1dea08dc0c50521045e1d78784822b17d441b410d87360432023c375008d044607b8264821b0004149410b81922082082c3af07d503ae1e780ea82030374346886881d71b4c3c940e587b6228a06cc2ed0af1035e3538c948167150c06381fa81631a6c34f8c92815b0bf41ea8512814b0f343e440a3865a076c193408387aa109a03ccda70ac901de03b81150236333a03bcc8b0232311202bc10b021e311202acc51022a3332025c3cd064101261768638808f0bb404640458a2e360201fc5b1046d00de049875106c100c62ae82b4805311a414580d6804b0eac1724021829a052447e401b93a223d40a588a88033011c00f81c100f1002638f85648003000421d80b2800b2b3409f4003836a08fa000c005000200a400186b10d5e04845f78c050b22168400482350d3e2d5c60782570ece160c2d785c50b8e303460885eb0caa1e62004c0290036168400186b10d5e160c5ee8391072e171c2e58c11024e2eaa002c0050032002200ec05b1e210026014800900ae2bb2004c009163500660028029000604846068019003a28043568641182627e450285090d2613f40848c1113fa0dc433789e4803b00a45ee8c0d00060e241c886ad1402190c3208bc307da012c60940198002161c01480030c6218cc6098bc3020a2eac02486a517ba1f443468c10800b001409080190b62000431285870052000c5f78bc315da00743df800300aa2c64142831d1c6e303c18d825716ad007601085b10c4a161c0018bdd1d0e1e943d58da91c9601541288b1908ae2e2c59c8045039211da00cc02900122f0c0968449006218242968523098900260018523072200da002c0010be60014004803100be10cc4d68123003a075428282488013001416185b1000218942c3800307360e440048ae90bc21e8c6c78019021a2ea200cc29d0821002600080030b0e16ec0028e9b0f461ed4004801905320a7436f8b0c803316c400086250ec900260018e9b0f461ed400285b1000218942f580090c1e0a6414e86df15bd002600180010c4a) (ReplayFast.packedGroup 6 0x9c00c856b006e03241c8802b00c6017433c8397072219ac1a6807300ea13a40e881ac80e725744f0821311ed01761cb83910cd60d342b5852308f63624073805d03a201d2031c043003e009c00c80410ad6014c0158037019211e41cb83910cd60d340008389064e0e6c296852300c601cc1f58651094e11ec59887d705e501ce10d8345040e07444264063871214740fc83910ad61ab409583eb02ed00de1c485230722147401b802b03b219340b9808b040e0fac0948072805719ac1cb8391069a00041c483270a3a3604031802b13a608ac47a403780020e5c1c483270a3a14a45f38bdb083e2f7402f8e8509aa018c7408b50805700041cb8389064e147429484d500c601ec5a58b4d16c62d540158335006d01ee00081c51e1e2e145c88b9f066a185a029c0a700020e5c1c48043064e0064013856b07223b041a580a30d1a2e045f48bb700a601ea053c001072e0e2402183270032007c01380410ad60e4428e868d069a024c05180a71b02018c47a89d3042608a44ad86791045029e26781d11df5028e000839707120c9c2918391040e01d44e4895d13c201740318213099e1b9428f88f680eb263c03a8ba481270e5c1c8834d00020e241938be9176e014c04989c900fa23b2049cafd0846304203ec001072e0e24193839b072211e42788c37176e014c23d8b4305820a944dd406b80020e5c1c4832707220d2c4e48e8500c501764f0895d043a2092029c00117d22e841888c3c809b24e411088728083010c00c80410a460e4426e8b150e5e0e2428e804d13ea014c09a81d1115e089411788fb00d620a2029c38900020e5c19289cd0d2e018a026c50b0a460e4429783890a3a22bc02686db13cd0136111822d11f620a408e81f88083010c291839109ba2c5439783890a3a0fac4f3804113ea142c4578223045a23ec4148d8103f204d40f44041846208ac45788fb03a23602013c9f901460064021801f00a6176c00083890a460e4428e86ad072e14a4013804102161a5c2b58651064e1b7434683dd009a00f404984cf03a2101c201834f0aee119c13381f902fd0136000804d08462f745ca8b5703923c3a026c00115ba2b9456a81c51e1d01061c8839700ba01f40e9816c804f00642b5838900860e441f583890086006434b804d00ba148c1c8851d004e018c0ec8e7d00ca048c0fc8040804f009c026407383f20a22013c0190d2e00041cb838900860c9c000839b0712006435686dd0c920a4c02e851d1d0a196c6c08027141e24141158a12809b028c00c8043003e014c2ed800107121ab41cb810b0ad61a5c19381250dba275c026806300e6133c372849f103d028e02180530a5a148c05182b1015d028e00c804300a60e241c886ad07d6028c06186dd0c82029a061c56b0031029e00f80a7019227e2053c01900860e441c48001072e1a5c193868d073614744eb8063099e00f437284070aee241c233834f03f20bc2051c39100860e241f580190d2e028c1c4805d1d0a010c0318001072e0c9c00c8649071200041cd82930f5e009c50a40a38d5a15ac36e4093899e3734287813509e50226019840280fb19c41a7825e80f70ccc4e44075866e2db200fc01f0d420062039c00117762e241888bd280c700040318b8d173e0c4c5a540639bf60c4418a8b50804f00040138b89162209f45e5401f8086006400f806280d707a40fc406380022e5c5ef8bc707120e441cb83eb07be1a5c1938c1d0622272a029c391072e1c242748c4a803f010c00c805317be00045cb8aef003e1ab4328856b0d2e1b7460e81c907ba0c44786809280a705b400c804300a600045cb8bdf0712148c1c883970d2e074c1a980a3183a2de41038c1f069e11ec1888337167607fc4bb405380022e5c5ef838907220e5c602869703a6028c60e868d09fe2de41888c1f069e136419b8a5c804f000402980271735014e13c827716410136000839b07120a44236810c80871a9400c402784f62c2200cc01900a6308200cc0190d26010c609802715fe108c0008ba30b1a1b847194027988200641cd839103ba013402d8063004e0d0c0458e4910e2044471e4063803207740b640278086304c5dc805b003207740008ba317ae018c0138c0100ca2cac775830a804f016c0ee8001174616347298c3f014e10543d281350e4e009c5b340639772016c00c81dd0086304c2da80011746107c60080331ca601d4032841318662cac083812304fa18cc5a2829b05b1013662080431826148c1c883970a522e0c27984d9009a2ee41aa833b13bd01360218c1300ba27cc044841f00663002021c019047a0064026806316ce009c39387a50e521ecc0218c4108f230ec039846700d62caa039c5b300022e8c2c686b10bbe08dc3118ef1186501ae0008ba30b1a115c2328c3304fa103a031c00117461634026842b099e16943728c3308ae018c595827d1c461ca43d9840f08f230ea031c04d099e0a8a013c0011746009c34f8c3e809b27e4600801900022e8c0298c21084a2bfc02f81dd08f230ec0328b2b009a175c5dc816d17ae18b414e81190185013602f801903ba01945958001174600ac75a847b17062d14026806316ce04cc04886eb0e5a0c2c0b68bd680cb04a4360406383ae0062029c6a70031010e349801997d604b457f804300c6308400c805300022e8c2c6801f0846))) (q (ReplayFast.packedGroup 6 0x222c11487ea813322cc04c822f10650c1e10c82ff845e207204cc0990c8e22cc17bc21912cd0bc644a82290fe90b9652b86c714a9046611d838d0af20462127c647114d04a6127812885c303b44534119875e031408c87190f0d0b761e286ab06fd0b6e2e88a1885a317d44b742c78d9a2af204fce15013d096600782588417059410542ab858e041c16840c38782030a133c2a307e506761d5826681870624061401b836a006a072c26b01c902660ce8231043e229c0ce823111720b6c0ce823104661fd44d380f90132125c08888dd0a92234c15588da85b70674118822b112901f61d1807c833b067416cc8c5034b08644c8419d918a08bc251819d01f219e40518381076e06840d282d705b207a45fc81f9155215242b2878d1b0e1ae430484e916050b6616a88c485af125c15142d5844a24d20cec9a7109902662a0855b013202fc020416f8ab606740b780bf016a03bc617820482df156c0ce816f006e30bc07781c081cb0ea40f082fb01c905be1d9816f03e50b3e10c898a858f0b1c52182d5140d0b1e16782c7143d07066c4838d03820102168c2d70b260b4450542c180e220ca15fca010d8e281215ec5770af90aee2bd857f0bd10ae629b88d080e301c44fc409f802e02ec04f42a990d61b3443f42a385461b342a242a395521b1c55240cf8762033a091c4010b52048a0a8c15110ed0a5e1da8d8085230cb4345832484d31a143478328849b0ef41e282fe8383146c04f419b895e197205dc0bb054503ee02f8bc0810b021420980590409037e11488ee811f26ac36389a8807700ec04784ff19a1032e3f782191029023e10e822f007613fc4534075843e2072025c233132100ee0f2855b18560aa41da87d700960f5c1368d89040e03ec61780cb162607cc0e0803b0a3a0a4414b839f05c20d9c047404b8552066c1e680df00ea1b143bd804b0276092e44186c710fd01d603a823d110501d62ad87d700ea2fd42a4884f0496060443f40df83360f3437c82a9045e037c362877b009604ec088c8dd0d8e236a06fc22f0336037c37c811b11b9037e117819b01be0aa2025c24d0095037e2ad83cd040e068402586f90496152406f83b511b622e4088860d059e17cc0bf82691452032c3c3803b052d066e15c819b09450ae60cd8e1e849b0674126416d82da21aa0cdc2a9053626541c589d5033603f4594820b0dd90ac62a482ab8242369c6f142a985520aac11482ad846624d2155c809055208ac43542a98df22b240bec7f9044a1fa2009cda70241002e009800b02f90a8e0658016848736c452040ff8cb23ac2022c3d704da0ed414d8045048603fc56685211b1101160c8815b00890a861e6829f8db21e4a13dc05d04f50a762bd8ed085370ed4183429586f60b720fac72b06f61b545934005817614640028b28817b157c0fa854303b23a4c05e804085270dec36984f6851b0f344da828b82ca032c3c342879b3a06aa142c4310dca390a140c3b3033d09ee342886884f32c5c30342778db22f32133c3cf0da61f2211ec6d3047908de21a853f03c61ab42a98de100d611cc11b889d0a61067e29f831f1b0200d404ac3d3033e02547224265875e15ba131c6d30c2506a65898d990e2a059c28c80bb159a06a41c5813f165109862ae86bf0ce6149212fc379145502f605e8acc84bb1b6c269425983d20a02128c3cd0ab609440254257817a033400b40998ab612ac2a081e3040a36240208c2f072202620ecc0fd03b109561da869484a3010c103424d962628a2125c6d905d22f320cec4b10342057c76a4193832606740f44037806e03be07980ee84930f344da424387ae03fc101416182c239ca03ac3af079a01d2120c6d9014908f6052813a84770bb46d642378ace14fc76c81e30d5a378423981ba846b0f6c4da42118806100400585048417056c59441fb8efe12fa0cfc555033e081a0eec4651815076e1d1845283b3157c22885431452075c1c88389046a081a0ebc1e3042214c20e3c86907aa15640ea41c1876a07e20abc6d102ad014e0298a008353145c103418b8cf621a20bfc3c5055105de1d9851e818f031c2a1855f01f201020b9ce070a6105b63658882808b01141034037840a080c28b803682ab1014203846308ba1304298414f801e002c0d741438d962312099c1db12ce083410b88f8803f158400f40a587560292096c35b029d04863638120803b00bc00e41298792050a056c36d0159009e3688026800300045b54127962a26ba092c88515e9048e6058392823b110c61c411b879e1b4c4514119876a046a088c54902a904362608e0682171aac135860d0671039e34985ec81cb1c840f740e399ba00840df80e1838a314a02bc3891b01015602b805481931b4407240c38cde0bec19e40af8f3a2112053c3d71c89028e07c8e9281270f5c07b820280fb0b146fa4073875e14fc18f80731b0101ee2af80759b122c5437140738d9e010c3ba406b8aa61b5c1e786be80c71554722843d040d017630d84c880a7281436489ee8087025401a843c8083362401bc38103f100ae4f786cd1401009e33e86b4803f1ab41ed88d680330064021801f004e0104346869700a600ac01b8be9112601f41a9805f17022edc199806a806f1a34049402b8032010c00f80270082014c2b5803700562b942128bda8057014c020801f0086) (q (ReplayFast.packedGroup 6 0x3b6412881f883d3065c07782250c8e23120d9c647144504a63358128832f07ac11282f081df08140d980ef0456247c07cc0f90abe19e405183810322065c0f4825903822ca201bc25506de0a6c0ad851b006d08d65368003117506ce0d989a7040906ce0778235036508de2a4860d0bea15b211ac22b01de0814063891e836702b445d419987a60bf41b5819881df08144d380ee82df1b3446d4145876219e40a2838b036503be1028231045603bc3658957016a2372077c22b01de02d44ab822b01de02d427f850712a2252c5f080a304f6249a077c23111ba08ac11880bf912a05bc22188d311aa27b405188bf046e060c11a40b59b321c5405f80b501dd09ee0c1825f8cde08d621683d10b2d08161198277040a215c0d48c1482d7054c1ed837902d626d43e58a2504be198c13d42058466215c119827707ba0de411a8c151dfe366428b82f71b120b1c10282a905ea0aac30180af13110bde1ed8882846b09dc11985490d9608d427f89fd182a366428b8d95067a309c2b242618e2e2d6c56d4235846608ac77f880882d70f6c130825f02d608d216dc879085a217216ac697058f3bfc569871484ef08c411987f4840b223c44141a5992a070c676413f826a3832079c1a507a21aea077cacd0a32145c1038205071603cc07788e7027d06962a681a483bf2dcc0ef426d84da07240df8c7484db325c0de8d0a81830b743ed409f828a0204060409385be09b40494037818a03bc01b8197013d03d607a8016828b19e4051838d0322065c0a28acc831f0ef43b140c1814603e40c88197018204ba049c18f07ae024a137c2fd170d09a61ea8dcf1e2e0b6c361426584de03c2064c027019108de45f866f11a903766df88aa80d701ac2a98de10d5a078c29f823708e6137a064c6d101ba032429f826484cf237446d86c9118909962b083db0d5a054c23f812684070b1c5474031800600c41258202813715841ed8e5d162a2b82018c03104ee02b4001809904960b5413383b30d5a0f6c2b082651cba2c540a98885029e26144df89b901360374134886885ab092c00182d4849700c40ce80ac8063092c0018031040708c411788628063080c056823d013227f413b80ad000606b41678a6d0da62a0c1ad80311a190b5611882251259092e12589a701590b3e0c48187130509de117800310ea27b4125426784620b3a056c003157e1524056800301320c9c1188225043208bc1338a8b131624b443189ed14e610b409681890cde1f7452f86f10886367c5444267849608bc001864710e9092e10c8003133508ee2168189067502b60568003157d02b6056820300061b2c10c822f0d8a2a3c4cd887505da2f32056c231000602b455f40cb8fba1bc46cf40ad8406032c0018219015a266a065c003013208bc4fe80cb0476297c13b8852847704b411d8a7304ee216a065c099000608644fe898b12f6032c1d782ed025a12044c1423b866a2a3a101c003044a250a056c241151d000e118820305ee000c056856304ce08bc4d382a884070bdc00180ad062608bc11e8647049505b61d7843882330eac2694003815a1b14001859b092e2fc40ac8002818706240c3897e800702b408c800305ee030c24b816c834b06243378d9e82db08bc0b640c3815a1b1404c83cd075e08ec05284d313fa06941178861110606242a3866f10ae21dc061874d1b3d06961d783cd0a82145447881250405000e00182d5044a08bc1874119815a1b1408c811f0213158c0844119815a000c08c821906510466362830705d20462056c2310349020e33e80ad01060b6c43443118312261a155c2ab099509961da80c50639069611781a480631a4c01841a584ca0c440d2823d044a0c3a132c21904ca264404c81a50672000c10c81590c0625bc1d78219135217d436984d3035a261c0c48d24867308644d0432f8312061c407426584ca0c4610c886b034a269c4c84265834a08641888265047a207218ece5d02a6053c19781f284cb0f3c1738264834b08c40d2831d066708bc435431d834a0c741178882863b069418e822f060e0ccc1838241013227f41178339025a215a19ec78d1b0e10b4430433b8cde136a199c5490a6e15946d8878d1b0e0ccc427433990c20cd61d787a88667048443f431d834a0894121c22f101106960d28aa90c8e0c720d2c333092e14dc04c8549066a069419c833f048615943c68d87024210b419d4243867a090a19fca85153610b4337812d03121f7453286f10886367c54a43398a9214dc19c82190aca25fc585878c834b0cd44f681a4867308644c6433584320cd432385490a6e0cfc2b2878d1b0e0ce219fc09912c50cf62a4853703010cd610c8333092e191c1d785490a6e26a42b2878d1b0e048419a8974867310b44c3433380060ccc3238aa886670ce42a380030a6e191c1128332867736c451b433981320cdc1128930866f191c001433585c61202199c9ed124203de03c842c812703dc5b48092865b0d7c4e743278d8e2af204cc0991b620c9c459432b8286231a193c30704620864193432993221b2c4d54327932202641e582e3000636b43528104864b17d413fc3210e7a09fa065c0cb043a08bc44f4323843225d2190c5370efa1d7422d431d843226aa18dc64705e10c4e1178311844a000c187c64710110c3645c822f109d09de17682768617) (ReplayFast.packedGroup 6 0x12e184810502520ecc043804b06f22dbc1c58ae680970094025812908861c5477f802d0c06143426e811d12de266c4d48991133e17d4169811a810f04a402580ed004a13fc0d380870ac904a6012802d023f26cc4c8404b805a009408f804b1039047e184810481ef151c07b87ed045608cc3ff409b8136202c115886c813708a41198936805b0c2401680a11b620c2401680a10756026c080c3771199026e016802502d502664858229108100b61848105023e3bfc012830912de266c016875701da026c080898713520efc0ce8098805b00b408fc309020a0674012830900fe1d5c0248507011e026a082cdb100b9011e486822910890096012821f13dd00960ce821f0432009446280470886009410f8a97008e0094082811f09fe03b410f8a7b01e22a7208fc21f043a21aa082c21f1551011e44d80258432087418483ab06ee009405088cd0fe9009601284430a9607f41848167023e3bfc3c381050eae03b4286809b008e137408e812903022a140788ac082532b0c3018a3115962afc16485f502370fe40958d3a820b00940fe802c804b0eac0fe830906ee009405088cd078d00961d58213043a0c2408280250a0e012436c8047100a202c18c80f10ffd0416109850712960c2404087570136011c1098105062e0b0c4ab852704d6254c184809b0786011c2a587710c1a1f743ef817f0de21d040ff82a70252165a082c213124e084c4ab80f1831a097a077c53311d5021e3c68d87130e26ac21689a0805b0de40b387871dfe2e3c00a826f166a00b4286808681db0dac08240e783a6397206cc6a501cd028602380a100ba03c408d80d901de084c076889501e203b408d819d022205143c78547057215920a2c19d02221e346c3814515d6236a0a2c19d11b9046e077821d01da1fd203cc54700f22baa078c0ed01de087c46240ef914e03b610c827101da067405682190f1e05aa076c2310432158c5f880830006262a06fc57b0aee1a0a05cc6ad0aba3a4205ac16f1189011e02380b500ba268410c8213043a21ec05c88d50d46254205cc9a10432084c10e887b11aa25441ba83ab01720e2c5b740b98e2a0dd40774047808e115c0a2409983d226aa023c4ff008d020610e82131011011e02380b500ba020404c878f047d020610c80ec808f02d4050805d02ea02044cd837502ba0eac023811b0a0e023e04789a913560ac44cf408193363bfc03fc0df1039011e02382ed07d60e340b1808100fe005c05c80f082eb02d402e809902d61e3c138416b85fe229a05ac0b500ba268410f8a9c816b017405a8145043e05d4115817711dd02d605a814589fe026205ac05d1322084c128817481570ea42fa80ab04fd028651a809b8136017405a819d06f2295c4ba8213043a245c4278eff02ce1e1c06c86a309fe041452580a114aa0b945068a53147a17d421683210fc1047e1d5837902ce0a7c3c3838b06e5041617e83b302ce1c540c981de82030bb46c2838b06ea0eac5b740ef8256041205ac975043e291204dc8b900ba0c8a041c17705110176077805d0106026c080864709fe066405a8911146e290429c89a7148e047c24b8a42823f151c36380f6813703bc02e8083146a291404d8229109d026e0d48916810703bc02e809b010504063238a328137191c5224083861a017602e864702d5017602e88230136020c02e80ef0202047c11a8144823f1b1408f81b306f61d2a08fc6c5023e299a080c09b01060174077810114ce08d61d686d30d6d040602e8a71013600ec041805d046e27f40808a6f0a0e04843f0877d0a8e23ac2b241018106026c077805d00760a345348a63155608d408042378136020c02e80ef0c7e299a11ac7d71b6634ac2b28b3d0f1a2c2c52c409b80ba026c42b41b394ca1b1c53441018452246a04dc08302d601740d9810106f60bcc04d41b3810605ac1e6805d053e04020b5c05d028b03bc53341018452247a041c05d01de299c11a8083017f157c1d7875503b22d1a04dc3cd0209020e1858225045e1ff202ec0bf07b619e402e80bf02d6020a02ec0bf01061b9c04180bf01de30641bc83db02a609842c0866500ba0402041c0bf134e02fc0ce80bf0ac20f6c35681e50f42054c72e8b15076625b407e8099137207cc0a2808316262b6c4d8828301360c0414886990bd905162b08145024905a601888c4828b0db433e8268817f03bc05f81690c8e02d41bc8497046e24dc5538145091606cc54883a9015617d4151827e846f125c27f8aab06f20664283814509160b5c695823700f204842168a78846f0f1454d8a8b143a07a6164823682d302fc0f480ef017e05a40778241845221aa0b4c16903d30f344c0837503d2092434b8a2483d309041e682f31b0906a61e6898106ea36640d4851705aa2d1a0b4c93509fe06a44fe8aa902ce20e428b8d95076605a454b84a91dfe2a3c5fc837914f619bc130865f03d20e2c10381830b2e14343c18a870efe12f20f4c379170d050e3c68d87085a29ea05fc0ef03d2090c3238255118e050c12a80bf118d0956056825182ee24d2121c1e901de090c36280a501de07a4121832b01de07a412180ad09120a8a121c243118a0ccc121c3ab06ee090c44a820504a20f3408283ab0abe2d1c1038b1501fa26e43c38b8b0f122b82121c3cd006209e41214251879a09e2102c0990a86)))) (q (q (ReplayFast.packedGroup 6 0xafa002c00502b6082c01680110175001614d89b507160ed40f980051b01000e0158003021100b62af816502b6082c51481c08007000c11788b3005a0a840418002805b000c11489008007000c419402b805a012c015402d805a08f4001807d00fe08bc178407f800605f203ec02d0096000c076402d80fa00b40758cc4805b000c016407d800600b40758cd08097056439f85630436000e02580031202084c4b3404b8c8e012a024c901042608941274003891601f424b800301320442001c49700fa01fc024809b0d8a04ec001899b04322342001c003116501fe1018003016901f624b82bf01d6012e24b802a80931b141ec86c502da0b5a023c8c5043e229a018c013006222ca009c0130426002401b82e7075a098c02480bd0e56141c04740378026084c01b8009008e0b7c1758013134e27b40518bed030608ac283804b00fa2aac29c85650f1a361c09089f080fb2a9c54d8a7904be2a52025ca41146e291c12f8a3e808f002404f8037932208ac009c497002600241d682e712021c8c06281f3051604bc0ad808701e9004e4f78013043e259a009c009006e23e4004809f05862fb44f689a7006e004c025807d12aa253c0238a8480fb00240098037012601fc29b88ff0a8e15943c687971b0e1bcc03e877111e501fe0048037002624f403f8945085a248a025c00908ae1f5c02540ab8a9a08ea054c3af040902860da824a81370c240504099836a02b2018c1b50061000e22b8002810f02dc132405d88760552025c04b0456122c4f4404b8012158c02e804b091606c449689410126244c03f8121134e251203fc0090126244c16683a10fc61bcc05589ed124501f649b83a1123224a416680aa8097004c025405d80120c24009807d1269004e049805c8013141c0048a2d0012021c009809b015202641d786d901d6134c10e884700fe20ea04dc013009202a2009c0130012021c10e8844802700245178009010e152c04d80a906f60ebc46680c10a6a15940098a0c8183002404d80a901d628c204dc0090a4e021a04cc21d04261fea043c009010d020e10e89668103207444180f110c101fe07880828013002404d821d106500b6040807e801313fc0548049015200240758a01005a152c04c85f50152002406089c5106e2812016c009013202a401680eb034e0394060c3af017b0dec4664009804a026401680bd018200242a389a0801323bc29b8009133d03964d589a9022a25d205ec0bd12f902660548049015203943c78099157602a43c78bf5157202a407580a90f1e039c08b82e3157e152c55e81811495039e054878f150603c455f4099815203943c7809881cb026c060c213120102f6109891e815302a44f740ab8772113a054c21f013700b44b3408f811e25d204cc02d1335021e016896e80fb087c08f404b809625e4109891a8097087c11588e2805b141c01640478742040a016cdb100ba00b402580bd047a011c447807d046628845478aa5074a02a4192407d84662912023c02d0096011c11e8e5d142215841ed8db1111202f40c88153111e28a415582f50c0602bc0b28d2d1a8e339407380d90d1a1a5c6458d35000e1e7c6a1404b9b62011c016804b075e07d2025c07d009608cc54b407d8096011c43b404b808e00b40258db100fa020e27f89fc80fb2cf441982330a9214d42b2878d0286361c1e6842d053e28f403c8a848097012c03e8047005a36c4441805d1552295c5188abf079a0a7c1d280a9064a2b2a025c047009501f605e802c809708cc441404781f200b603e802d009636c40418229045621ac4278875008e02ac0ac887e810736c403e802d01060564149407d805a009403e809912960784114822b10aa219437c887b1b62030203ec02d009601f46d88b3d00ba08a404386f910f60e9c0f08861109e220c02383c105f610b413586ab0eb5021e1158229004a026c41e885110c61aac2af8db11b2a212442c824d01c901f603e8087020224d2043c02d00961f940438b3d079a157c103818301dd021e04d855f1b2a03da03ec087005b269c03e8105045600b43238bed152500b6082822b00fa046c32381e1004a29846d889ed147e29d401685c08237191c54c410580fa25345f68947020a191c4974105804a247448583a51b6227b448a8925058a040e1ac818e80fb012c3f2807d0456191c012810502361aac0818db10cf22fb44f683b71516287452080e514ed040e02e810314c5046e0828bed153d04162a38aa9020a27b4051818304be29cc50b8009801207ba03ec64700f9040637c895081df03bc4ab407d93da36c403e8bed11fd01f608280a3030601f4077c25f11ed01f62a3890f125224dc48c835900fa1d843be8de28097122c4808229009608ac077815910d503be076886a8183212c59e887910ba030416d404b920208a40f0848b01de1be443d8db100ba011c441884f167a012c43040ef84560902076cdb10525021e119880881070ab4404404b85ba1702016ca1b05ba29d2012c0250a7214d429b802d0106012c043844302ee03b41178219102d03b6450821d0fe1021e016804b0ac60a2418480a1075604041e340838062224422188ce80970c24043802d8a0e03bc012c309005a012c05080251b622fc2012c04b010600c401288a700960c24043cdb10141020e184804b014200b42b18db10105) (q (ReplayFast.packedGroup 6 0xb040e540c1991e35240768d4a80c722cc0c1835709f203044fe814f0a9a0d3433580450952367c0318783005614ec0fd4063865a27a2022c9eb045a20b201dc0050a7e1554721813500c60c7c1c0803b008203e40224109990a321c0738c88813b34c464180ed1a65018e18f83890702155429f80411c860794031809d0fa9011600e80470926142423d807f021201140a7405b8ad6001201dcdcd098e00ea00ec14900b600745838e4282931554764820700b20e045874145828a07240e28c56828b320c0e18ce2827f04fc002414381ce31ba09fc047002222cc09f822d13dd04fe39d88328277316467480eb19cd04be2768ea2825735440758d4c825334a463d80eb1a4d049e63980eb1a3104860de8d1c823f1b244d5411d9a22345c0758c70823732cc0018d5e822f12e45bd40b5816a070c0db8c72816b02d467041158386328a088c6570d51042e0738c90821334f46a080eb191904163538c6a820703744ed835b139503fe1a980fe820306f445940ff8e120d4207ec4ff042103e624a800481ef07540d18286818f142403880c681eb088410a88de81e300ac4cf40ef89260012001c425000503b6211800281d7108400140e7883e000a05fc40d000500ee0b8803a81531ab40544029825600a2055c1b5017d013e02780aa8127074404940e589de03fa070c35f06ba272206ec0dd115900be29f8e43005e1f52069c0111165032e28085690ace10da064c04709f201ec0d640c5906a19bc412404b809626a205fc1e303ca01e670c80bf10220834400405799de070c64c404d9b12081c093804d0086015a026c885029e034a015c3f90007000c26e864700f222cc0268003008e1372001ca8709ba03140158003156500ae015850b116608b443940c580560314063c50b11650316015822d094a21ca060c9d906be27c205fc21704461fda05ece5d00c2054a04ec09d037502e60de81c319bd02de28084028107020c1678a80816b06f463040b383360c140d540ad8db60012054c0a9003102ae2de8eae815321fc052c86b0d92220a051c86504462012050c09702a101f6537814900f9027e04f8cc10c56331a04fc6250c62332204cc0970131026e24a808a813321ac1118808812f08b411089348127133c09f408f83923152043c22311c9020e1678185132d0206284800480ff13e4002407d94de05344a4407b875e0972001c9a7156e00ac001860d13da028c0c1807900f622f427c85011196232435d866f0a9a032a03dc07d00f62adc364802b000627b41dd82cd1b4601fc1f3875f14fe042c513407f80f627b41ae8a7e80fb00ac39d8939044601ee3238a8680f3142c01540038c8e142c204800300f2269c2808a51116e28fc526807b13da28e203dc6c9077a0d7421687e30de6088c0ed89150e76282203cc003081213d45274003800613e42048a528007269c001850b081222e4254840914ae1b24055840913da28f203ac475024d01ce36d80a480a73634459402180423374070404b85a2266a024c1a503920714630404780e60012022c6c515e2014a001c003092a2a8201dc5551c8a200c03140378a160322018c53f107100b623384308057000c55840259d92081c1c088f08027000c43e40118a160012004c003154100164ff8003800a000c2458030800b002411982cb001208cc00180130456202400280090466000c0098074801300240088197004a191c004822500222312012c1eb047d004600480030452004c4194009800600b40088107045e009400482f100fa24d2004c1070012012c083822f05c2011c4fe83cd075e000c2af807b040e234c0c1825f066a22fa004c003001218fc083800511190096008802d1202009411788b2804b041c00180091b661f5c01d8bf513fa009403f8005043a000c4d4807912e900960838003001200ec4fe87d71b662fd4552888d008a01e45224011800600ac0248083002202040128087006e1fd2043c08100060a34004408180220094001881d04321fd4004874900760ba443b89fd022e0202022c003008a0022015c02d000600ac024c809126a004c024402b804a020c008802b0fea026410c80bf02d500ae008887f0a92000c015807f184e06044274083800621ac0098031018e0b62016c02d043a08bc012895711ba00144d5402d804a00b4554801112ad01fe0018295001101f631f8008808f1be40544037817e0262016c883004b00b4012804707b600dc33c87a0806f000c0128037005a308a023c02d004a0a3a016c07d134e00b4118807d004a000c009804680fb00b403e800504ed01f6437802d805a269c001802d0026009416c402d804a000c016803b00122fc40a9847d0315012e3e7886a805b00942ae804b07b600140a98b1501fa01f40b0802d019a076203ec0250096054c72e800507b615740f186ad005a150c22880b903b2075c093889908fa071a025c025111900160018005001100b600181688057000c3eb8008804b14440018025014200ac3c7833680570094117802b004a08f4112880880570094117880d004b22cc3888025047a000c004831b004b1b4c012401180060042012c003001200940ac83cf0d5a15743e388c1056a186401681e3075e00ac1f8839f10260bcc0598030805b000c004823e80570ebc04b82730a2a00340f940118f1e00c2001c02b0006) (ReplayFast.packedGroup 6 0x5c13a8067009e320201cc00d002222cc0188cb700e2328c07780f910fe2af41168055005600d406a8041003a2a52018c00d002222cc077805b15e603e400c80230bb6032c3088dc101b602d46308c7b19860c5403b845508e611d404f887f14de0154018803880ef009404b853101e204342bd84008087322c03b811300863142038ce6700db1a9c024406b807a04e43ea8178803301ac00c806d00462bcc0348c73196e016c04b800d01de11c423c847b013e3a4c6288abd03fe00ac4ce81bb014a02d44594069804a01a2036c0250046000c60b806d00d301a404980e1036a031a036c00300da043c23d8cd880db000c09080f907ee003423d887511663a4c05280c48033006401280230b922bcc0978c7308f6314403f8e9300221a9c348870913fa07fc45983510621006602d801900e2034a00cc0250b92006423c807b00d603e400688750056007425680110d4e1a4443c88b300da09b200cc023003204bc00881011a4901ee34880a880d7008c03580cf001a084403d84c101c3025c23880c8819f033c274800d0c2202d2067c00d1166029407e406b80d6034a049c025012e390423880c911660294703406b804a2fdc01181b5012604540358cf68197032c6b18ca301da356a065c0e10006039c65640939a2606f465140078206001a03ec0f91cbd001e04980070236039c0768ca6800f007402d80f903ba001c03e8cb31aee01c40e1863110fe33f4014861080fb077400382b3005a016c0768afd15f6332c6238c7d0c6209f4083803d18ce029c0db81ed18ee243403e8123003501f601e8097004a1174014853109c201f40658385019d041e0068402812706d46b88103197a03ac6b38025037a070c68f8d030126133c01e8135005a1f52081c1b501f703e404540f3871e0e1c1f780aa81e301ec04b84c1019103866b680eb196d037670380c880cb01946b98d61000632d2065c52b0a52032a032c06501ce03b465440cd803a01fc29585290182381c07140cb89863aca064c53100030e240004065997e03ac6b4402f928e19bc492400f81f60194007802e818f04f423d84ed1c5501ae034847b00d501e607c801280df01e403740c58a9e03c46b1404f8472013a002c0c9000900be01780048183032c00240b7816e0012039c073000900c601880048153055c0024027804e0012053ce43000902962818004813713ec00240978aa2001203dc53d000900a624d8004804b15a4002401d8a020012006c4870009000600280810a16026c002800d0002142c280817b01020074459807100362b5200ec0050926001400680010a1614040bd84f9010215ac1c886ad01f202a44fe815109a60fbc4598ad50d2603140e181bd16ca045c5c0400d800a00042b583910f921254002850b0a12006435680ef0152025c1334001800a15ac1c880010df622cc3e48493000a1bec28e8d8102be13e400e850901f2003200ec0050a460e440cf8207162a06ba006c0190d5a0302000c0050a02001428480050a460e4428e81f91b0200d407c80111c42081c00586b1072e006427c89fd00021c246e8841b0926121c2bb82bd116600940068041065e21fc00e8b78801b1ab403d80a88003001428e81f9005a006429183911b0200d42b580f900223884103800b179200344fe80011166134c1f783f10d4e00a402080ef065e21fc08e801d8c622df2000c01d1166031c00c86ad037a01c40008b77023a0294123401d87220e5c34886a7069e007405340c795da2bbc0738ae8818302a410a8062814f2f7457280eb17b502563a98004803b007406e407b845a08544bf8063132604b44bc406b89da3932031c991023e26a2029c1f70009011e33b830280830044459821501020014008807f01de22cc08389fd00d60104023808b0db601ec064806300a61a444c38b1f12d1018e031831118f1018e280899f130e259431580f312d1014e1888c70809b31e40df8c9c8083031c002403f9aa622cc0e481c5037e32d467f81cd1a3500ee6488c9301ce030201bcd551a9e039c6a9400980121234243802b151d004e01b80130df622cc01d8217104d00ee00a881c806f004c37d88b3045a005410a895e802700440098053002b005400240258cfe0d5200ac4870022001424a801505020ecc18f813f004a13e4092401d81c2040a00ac0f9000a00dc09f8047002a36c440f4015810204fc0028025002a00ec29f88f103e20074459803f0d4e04fc0238eb70289005609f8005004a14fc2aa82090082067c6c08903171e00540d784f5001900fe04a813f000a00940c1801d0a7e22cc023806111e200ec0f88bd900c6013404e837d066230ac4fe803f038614040a4403f990a328463f82ef05f2192c32185b70532328c65282531c0200fa04ecc8f0386339a031c13f000a009401d89a50a7e23c41c18201012a22cc02381c50a02018a04ac13f000a009400e88b3008e00ec04e81c909f214040928709050a0f4c08480951c89009629f85550049013601d800501f204fc0268152813b0334615837d0c3e1ee404e82af014d0336092870907a60d0c722809d012b0abc177404d8a7e1554066825708c2025409a81a1041e01320a9c0f9116600140238501029900ee07c813f008e016c2ab803a829b0114015814c829301142548149029b20ac11689e8829314ec25f87810e3a))) (q (ReplayFast.packedGroup 6 0x25c002869f0d261a9c040807f0022007400089fd052e029c04a88b30706001c00a801903aa37740648e07016600345c74001802222cc00780f9000a1a7c34986a7010201fc008801d000e000403780d900360db4050801f0006011200dc9fd0036000c00f814b004208b449b866f12410086405866f0ffd007e00f80eb01da33d2001c02119f231740018cf28043070c65884bb193d006e0518221005d000600286930d4e0204003800f0002009404b807f00220dc44fe80210033006405c801b036e3172010c1ad1dea0f3403a401f98be039c62d4013800a01fc00881e503c601bc4598371035a2b5a007c0f9000a004400e88b3001e078c055837702f5003e00286930d4e0204008807f001e22cc00389fd003e0064009801a803f001403f8011003a007c1b681e7039e005425c401f82f6002c00a8e288027004403f80050d4e1a94040800f00ca22cc4fe801d037a061c6558c9f003e0dc4013836d02f60054031899f0052004a00fc0050d4e1a940408011001e019407c807f13fa00740c4802106ee053400f8098804301fc00289fd0312061c0c18081002200741be817b13ba267c00f802b0105007e000808100fe00a43eb8a850c62005c22f829d0181006e68b8c6f0006343a00cc4d9023a03b40738c6c801f06e401c4009804a025c0a781ad080e100c0f2857b08ba0372002c0010042006c004801111660014040807f003a03e400780ab003e0062007c8b301f227f40c4818700be03fc007847b1d26021c061401981f200840048011003222ca010c08100120044021401b80120044459808100fe007400d82b71ba2000401181e309720082011c01b003f0024040807f056e004445980e308e203bc018401b80120044459801b01f2006602d80e301e60004012809700b601fc00e847101c2030409c88990221004e015899a8013004c00888b30032020400f80090036047401181c9028631b2011cd0901da31aa004c01f002222cc00980190102006c0048d091a0e03ac082400980b6006400281c918da0024026401f81de001403f80f913fa016c0098011116602040db81bf037a007c3488023006a136401f803319d100d602d80051ab200cc67840239922136464d401f802222cc0de81bf036e03bc02d80f9002600640028081003e008c01d803380fe03e44fe8187179200cc02c8e93004e018a011c02319d100ce03f80f913fa06240c38bc900b23a4c4c3402399d6039c673401f916600dc01f81bf1a2a039c69040138046000407c801111660014040807f015603bc00f801300630aec060401381f201fc008801d0025007e00280f9002222cc055807f003a007c07c801388ea393425c80130015008e00d800500b600444598019004607140e48c6918b600261f1801d00122a5a011c01b002222cc040801900461a6c02b80f9000a04ec00e809d09760112011c0470386071401d401f8002009404b805b00fe007401a401b8022020407d40198032020403f8011003a00e400d801f001a22cc04480e2803f0004012809703aa101c201857b08ba05ca00dc001004a025c02d8019010201fc00e801b07a6081c70e801f0046117401a4023800211d403b401f81020074018401b810200740188011010203e404b801b003200e403f801f029e038c459401f804a016c040807f002200742038d9308061aa422e80df003e397405e8226803700cc04240198022078c0f28133000b02b407c80ef011a01441d682f31b6201fc0208011035a0754028838707020e0c002801d009e05ec04080fb004a025c4598019069a1a4407280c90036011c22e80b6803301441d68041009e01fc00881d5048a03bc07c80ad011a0bcc00280f7035a27f400e817b010203ec02188b3069237e412d88c3035604c4011869b0fce051c00b801b0276023c1608c490032318c62e8c4318ce316c32a85b90bd602fc04881948047010403f8011035a0d24002801d009e05ec04080ad01f6010c45986a9007a008a028c041015a01fc00883ef09a60f340d640238102004402381c50386008c058404f815a01fc0088073023206b2020c0f9009e0104419404f802222cc07c89dd009303d4419404781c6010c09d81c918be316c0738c5c808700040a08068807b07540d683491b261aa201ac5311d660394354402f805e2532011c10b191d006602b81c518c9005e00c8017006a032c01180d28073000401280970c2200f4267846708ba0174064857b00d604e404d84b48047009404b8023036a070c01c8611099e119c22e806b019100e668080ed19f500d600880350032005c45981c90d4e04aa01ace6700221a9c02488b28063167c0068400802f2bcc0118097004a00444598031196e005c23986a70a6203342bd80d0802f00c465b80111166009404b80191982005c24180350d4e008c5798531192a01240df8139037631cc27080611c0e010c5bd81ab1baa0f4c02340359982005c0068011116600c465b80711946025c57980f9004621d401586a7009206ec43b4017803200444598031196e01c46518017024e06fc06b4017802222cc0188cb708ea314400c8cad00da04d400b8c4500aa024401a8c8100ce01fc715403580a20a94074870f0e6e04da00bc031196e016c663845508ea00444598c51003201b401c862f191604d40388ca301f217c401a8ddd0252) (q (ReplayFast.packedGroup 2 0x38409c80bb00160ddc03c4003800a00040088081008611ec749800d116603bc03e80f90c06005c05782150095000607c80810022022c008800f000222cc0018007003a020401680a701f20262003c005010201fc008801d06e200244ee400381020074016801101f2029c02488b2800303e40078013004a) (ReplayFast.packedGroup 0 0x14001801101020004021847b1d2622cc00e802501f201240f1829700a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24032 : (runProg 6 (evenMask 217) (s24032,get4 s24032 0) p24032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s24032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4757,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z767,(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),Z767,Z767⟩,⟨(R Z1759 u97 97),Z6568,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R Z2782 u126 126)⟩,⟨⟨Z178,Z4900,Z178,Z178⟩,⟨Z1124,Z5674,Z1124,Z1124⟩,⟨(R u103 Z2022 103),Z6813,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u103 Z344 103),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z6030,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7278,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3372⟩,⟨⟨Z511,Z5248,Z511,Z511⟩,⟨(R u93 Z1484 93),Z6288,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2515 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4785 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z788 16),(R (R Z5462 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1822,Z6672,Z1822,Z1822⟩,Z2835⟩,⟨⟨Z247,Z4930,Z247,Z247⟩,⟨Z1160,(R (R Z5745 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u104 Z2073 104),Z6842,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z385,Z5127,Z385,Z385⟩,⟨Z1350,Z6084,Z1350,Z1350⟩,⟨(R u109 Z2319 109),Z7387,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3456⟩,⟨⟨Z551,(R (R Z5301 u62 62) u126 126),Z551,Z551⟩,⟨(R u29 Z1501 29),Z6396,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2552 113),Z3774⟩⟩,⟨⟨⟨Z87,Z4806,Z87,Z87⟩,⟨Z927,Z5536,Z927,Z927⟩,⟨(R u108 Z1858 108),Z6712,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u104 Z2874 104)⟩,⟨⟨Z285,Z5002,Z285,Z285⟩,⟨Z1200,(R (R Z5848 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u108 Z2164 108),Z6874,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3261⟩,⟨⟨Z460,Z5161,Z460,Z460⟩,⟨Z1391,Z6156,Z1391,Z1391⟩,⟨(R u109 Z2362 109),Z7659,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3540⟩,⟨⟨Z573,(R (R Z5330 u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1566 29),Z6458,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2590 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4847 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5601,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u104 Z1954 104),Z6759,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z2970 u60 60)⟩,⟨⟨Z302,Z5059,Z302,Z302⟩,⟨Z1231,Z5982,Z1231,Z1231⟩,⟨(R u108 Z2219 108),Z7183,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3318⟩,⟨⟨Z492,(R (R Z5198 u20 20) u84 84),Z492,Z492⟩,⟨(R (R Z1435 u20 20) u60 60),Z6220,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2424 109),Z7740,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3618⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5358 u20 20) u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1624,Z6514,Z1624,Z1624⟩,(R Z2651 u20 20),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4766 u62 62) u126 126),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z774 u80 80),Z5424,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1763 u97 97),Z6584,(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2787⟩,⟨⟨(R Z191 u84 84),Z4906,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1135,Z5718,Z1135,Z1135⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6823,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z354,Z5093,Z354,Z354⟩,⟨Z1307,Z6048,Z1307,Z1307⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7344,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3378⟩,⟨⟨Z522,Z5258,Z522,Z522⟩,⟨(R u93 Z1488 93),Z6356,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2524 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4789 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u16 Z792 16),Z5476,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u104 Z1845 104),Z6680,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2844⟩,⟨⟨Z263,(R (R Z4939 u20 20) u84 84),Z263,Z263⟩,⟨Z1172,(R (R Z5752 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u45 Z2084 45),Z6847,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u104 Z392 104),Z5137,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1356,Z6098,Z1356,Z1356⟩,⟨(R u109 Z2323 109),Z7534,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491⟩,⟨⟨Z559,(R (R Z5308 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1508 29),Z6412,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2556 113),Z3797⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4815,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R Z5549 u62 62) u126 126),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6731,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u104 Z2880 104)⟩,⟨⟨Z289,Z5014,Z289,Z289⟩,⟨Z1205,(R (R Z5868 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u108 Z2173 108),Z6880,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3273⟩,⟨⟨Z471,Z5174,Z471,Z471⟩,⟨Z1406,Z6178,Z1406,Z1406⟩,⟨(R u45 Z2385 45),Z7688,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3550⟩,⟨⟨(R u16 Z582 16),(R (R Z5340 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1580 93),Z6474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2604 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4855,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,Z5607,Z1042,Z1042⟩,⟨(R u104 Z1966 104),Z6763,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z323 u39 39),Z5063,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1242,Z5992,Z1242,Z1242⟩,⟨(R u108 Z2224 108),Z7239,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3323⟩,⟨⟨Z498,(R (R Z5207 u20 20) u84 84),Z498,Z498⟩,⟨Z1440,Z6238,Z1440,Z1440⟩,⟨(R u108 (R u104 Z2472 104) 108),Z7758,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3633⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5364 u20 20) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1650,Z6528,Z1650,Z1650⟩,(R Z2677 u84 84),(R (R Z4735 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z780 16),Z5436,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1789 u33 33),Z6596,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R Z2811 u39 39)⟩,⟨⟨(R u1 Z195 1),Z4912,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1142,Z5724,Z1142,Z1142⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6830,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z359,Z5104,Z359,Z359⟩,⟨Z1322,Z6056,Z1322,Z1322⟩,⟨(R u45 Z2303 45),Z7356,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3413⟩,⟨⟨Z539,(R (R Z5266 u62 62) u126 126),Z539,Z539⟩,⟨(R u93 Z1492 93),Z6364,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2528 49),Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4795 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u16 Z796 16),(R (R Z5508 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u104 Z1850 104),Z6684,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2851⟩,⟨⟨Z270,(R (R Z4948 u20 20) u84 84),Z270,Z270⟩,⟨Z1181,(R (R Z5781 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u109 Z2122 109),Z6853,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z406,Z5142,Z406,Z406⟩,⟨Z1360,Z6122,Z1360,Z1360⟩,⟨(R u109 Z2328 109),Z7634,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3500⟩,⟨⟨Z563,(R (R Z5316 u20 20) u84 84),Z563,Z563⟩,⟨(R u93 Z1531 93),Z6432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2576 49),Z3811⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5571,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6743,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u104 Z2886 104)⟩,⟨⟨Z293,(R (R Z5027 u62 62) u126 126),Z293,Z293⟩,⟨Z1215,Z5960,Z1215,Z1215⟩,⟨(R u108 Z2178 108),Z7029,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 Z3296 124)⟩,⟨⟨Z478,(R (R Z5181 u62 62) u126 126),Z478,Z478⟩,⟨Z1410,Z6192,Z1410,Z1410⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7700,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3582⟩,⟨⟨(R u108 Z595 108),(R (R Z5345 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1590 93),Z6482,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2614 113),Z3866⟩⟩,⟨⟨⟨Z159,Z4861,Z159,Z159⟩,⟨(R u93 Z1077 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6773,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u103 Z330 103),(R (R Z5073 u20 20) u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1249 u84 84),Z6010,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2235,Z7246,Z2235,Z2235⟩,Z3333⟩,⟨⟨Z503,Z5223,Z503,Z503⟩,⟨(R u124 Z1446 124),Z6252,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2492 49),Z7785,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3642⟩,⟨⟨Z714,(R (R Z5372 u20 20) u84 84),Z714,Z714⟩,⟨(R Z1656 u80 80),Z6546,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2731,Z4744⟩⟩⟩,⟨⟨⟨⟨Z35,Z4779,Z35,Z35⟩,⟨(R u16 Z784 16),Z5455,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u103 Z1810 103),Z6658,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u65 Z227 65),Z4925,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z5737,Z1148,Z1148⟩,⟨(R u104 Z2069 104),Z6836,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 Z367 16),Z5114,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1344,Z6068,Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z7365,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3424⟩,⟨⟨Z544,Z5280,Z544,Z544⟩,⟨(R u93 Z1496 93),Z6382,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2532 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5525,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1854,Z6698,Z1854,Z1854⟩,(R Z2864 u40 40)⟩,⟨⟨Z277,(R (R Z4977 u62 62) u126 126),Z277,Z277⟩,⟨Z1193,(R (R Z5800 u62 62) u126 126),Z1193,Z1193⟩,⟨Z2144,Z6870,Z2144,Z2144⟩,Z3235⟩,⟨⟨(R u65 Z441 65),(R (R Z5155 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,Z6136,Z1375,Z1375⟩,⟨(R u45 Z2333 45),Z7646,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3506⟩,⟨⟨Z567,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z567,Z567⟩,⟨(R u29 Z1554 29),Z6448,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2586 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4838,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z962 u17 17),Z5587,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1943,Z6753,Z1943,Z1943⟩,(R u113 Z2933 113)⟩,⟨⟨Z297,(R (R Z5049 u62 62) u126 126),Z297,Z297⟩,⟨(R Z1224 u20 20),Z5968,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2209,Z7158,Z2209,Z2209⟩,(R u124 Z3308 124)⟩,⟨⟨Z485,(R (R Z5194 u20 20) u84 84),Z485,Z485⟩,⟨Z1414,Z6212,Z1414,Z1414⟩,⟨(R u109 Z2420 109),Z7732,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3595⟩,⟨⟨(R u108 Z606 108),(R (R Z5351 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1594 93),Z6494,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2626,Z3881⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4888,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1108,Z5659,Z1108,Z1108⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6778,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u103 Z335 103),(R (R Z5077 u20 20) u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1253 u84 84),Z6020,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7259,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3353⟩,⟨⟨Z507,Z5236,Z507,Z507⟩,⟨(R u124 Z1455 124),Z6272,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2507 113),Z7835,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z5380 u20 20) u62 62) u84 84) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1723,Z6554,Z1723,Z1723⟩,Z2757,(R (R Z4752 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),(R (R Z5414 u20 20) u84 84),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1760 u97 97),Z6577,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R Z2784 u126 126)⟩,⟨⟨(R Z188 u84 84),(R (R Z4903 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R (R Z5678 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u103 Z2029 103),Z6818,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3051⟩,⟨⟨(R u103 Z346 103),Z5088,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1293 93),Z6034,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2281 108),Z7281,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3373⟩,⟨⟨Z512,Z5249,Z512,Z512⟩,⟨(R u93 Z1485 93),Z6292,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4786 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u16 Z789 16),Z5463,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1828,Z6674,Z1828,Z1828⟩,Z2840⟩,⟨⟨Z249,Z4932,Z249,Z249⟩,⟨Z1165,Z5746,Z1165,Z1165⟩,⟨(R u104 Z2075 104),Z6843,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u104 Z386 104),Z5129,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1353,Z6086,Z1353,Z1353⟩,⟨(R u109 Z2320 109),Z7390,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3471⟩,⟨⟨Z555,Z5302,Z555,Z555⟩,⟨(R u29 Z1502 29),Z6400,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2553 113),Z3793⟩⟩,⟨⟨⟨Z88,Z4809,Z88,Z88⟩,⟨Z929,Z5538,Z929,Z929⟩,⟨(R u108 Z1859 108),Z6714,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u104 Z2876 104)⟩,⟨⟨Z286,Z5007,Z286,Z286⟩,⟨Z1201,(R (R Z5852 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u108 Z2165 108),Z6875,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3263⟩,⟨⟨Z462,(R (R Z5163 u62 62) u126 126),Z462,Z462⟩,⟨Z1394,Z6164,Z1394,Z1394⟩,⟨(R u109 Z2364 109),Z7679,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3545⟩,⟨⟨(R u16 Z576 16),(R (R Z5336 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1567 29),Z6460,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2591 49),Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4850,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5602,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u104 Z1961 104),Z6760,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u124 Z2976 124)⟩,⟨⟨Z308,Z5060,Z308,Z308⟩,⟨Z1235,Z5984,Z1235,Z1235⟩,⟨(R u108 Z2220 108),Z7227,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3319⟩,⟨⟨Z495,(R (R Z5202 u20 20) u84 84),Z495,Z495⟩,⟨(R (R Z1437 u20 20) u60 60),Z6224,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2435,Z7754,Z2435,Z2435⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5359 u20 20) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u16 Z1625 16),Z6516,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R (R Z2652 u20 20) u60 60),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4767,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z776,Z5427,Z776,Z776⟩,⟨Z1765,Z6586,Z1765,Z1765⟩,Z2792⟩,⟨⟨(R Z192 u84 84),Z4908,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1137,Z5719,Z1137,Z1137⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6824,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,(R u124 Z3082 124)⟩,⟨⟨(R u16 Z355 16),Z5095,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1309,Z6050,Z1309,Z1309⟩,⟨(R u124 (R u108 Z2287 108) 124),Z7349,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3382⟩,⟨⟨Z525,Z5259,Z525,Z525⟩,⟨(R u93 Z1489 93),Z6358,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2525 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4790 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u16 Z793 16),(R (R Z5479 u62 62) u126 126),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u108 Z1846 108),Z6681,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2845⟩,⟨⟨Z267,(R (R Z4940 u20 20) u84 84),Z267,Z267⟩,⟨Z1175,(R (R Z5759 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u109 Z2110 109),Z6850,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u104 Z395 104),Z5138,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1357,Z6100,Z1357,Z1357⟩,⟨(R u109 Z2324 109),Z7559,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3493⟩,⟨⟨Z560,(R (R Z5312 u62 62) u126 126),Z560,Z560⟩,⟨(R u93 Z1527 93),Z6416,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2557 113),Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4819,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5557 u62 62) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u104 Z1863 104),Z6738,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u104 Z2882 104)⟩,⟨⟨Z290,Z5015,Z290,Z290⟩,⟨Z1209,(R (R Z5871 u62 62) u126 126),Z1209,Z1209⟩,⟨(R u108 Z2175 108),Z6883,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3274⟩,⟨⟨Z472,(R (R Z5176 u62 62) u126 126),Z472,Z472⟩,⟨Z1407,Z6180,Z1407,Z1407⟩,⟨(R u45 Z2386 45),Z7691,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3575⟩,⟨⟨(R Z589 u44 44),(R (R Z5341 u20 20) u84 84),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1581 93),Z6476,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2605 113),Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4857 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),Z5618,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z6768,Z1968,Z1968⟩,Z2999⟩,⟨⟨(R Z324 u39 39),Z5064,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1243,Z5994,Z1243,Z1243⟩,⟨(R u108 Z2225 108),Z7242,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3325⟩,⟨⟨Z499,Z5208,Z499,Z499⟩,⟨Z1442,Z6240,Z1442,Z1442⟩,⟨(R u108 (R u104 Z2478 104) 108),Z7761,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3635⟩,⟨⟨Z671,(R (R Z5366 u20 20) u84 84),Z671,Z671⟩,⟨(R Z1653 u80 80),Z6532,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2682 49),Z4738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u16 Z781 16),Z5438,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6600,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2812 u39 39)⟩,⟨⟨(R u1 Z206 1),Z4916,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1143,Z5732,Z1143,Z1143⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6833,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u16 Z361 16),Z5106,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1323,Z6058,Z1323,Z1323⟩,⟨(R u45 Z2305 45),Z7357,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3417⟩,⟨⟨Z541,Z5267,Z541,Z541⟩,⟨(R u93 Z1493 93),Z6366,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2529 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u16 Z797 16),Z5510,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u104 Z1851 104),Z6688,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z2853⟩,⟨⟨Z273,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z273,Z273⟩,⟨Z1187,(R (R Z5784 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z6854,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3216⟩,⟨⟨(R u1 Z408 1),Z5143,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z6124,Z1368,Z1368⟩,⟨Z2329,Z7637,Z2329,Z2329⟩,Z3501⟩,⟨⟨Z564,(R (R Z5317 u20 20) u84 84),Z564,Z564⟩,⟨(R u93 Z1532 93),Z6436,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2577 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5575 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6748,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2888⟩,⟨⟨Z294,(R (R Z5040 u62 62) u126 126),Z294,Z294⟩,⟨Z1216,Z5962,Z1216,Z1216⟩,⟨Z2182,Z7128,Z2182,Z2182⟩,(R u124 Z3297 124)⟩,⟨⟨Z480,(R (R Z5188 u62 62) u126 126),Z480,Z480⟩,⟨Z1411,Z6194,Z1411,Z1411⟩,⟨(R u109 Z2411 109),Z7704,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3585⟩,⟨⟨(R u108 Z600 108),(R (R Z5347 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1591 93),Z6484,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2615 113),Z3868⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4866 u62 62) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1091 u81 81),Z5654,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6774,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u124 Z3026 124)⟩,⟨⟨Z331,(R (R Z5074 u20 20) u84 84),Z331,Z331⟩,⟨(R Z1250 u84 84),Z6012,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2241,Z7248,Z2241,Z2241⟩,Z3339⟩,⟨⟨Z504,Z5231,Z504,Z504⟩,⟨(R u124 Z1449 124),Z6254,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u49 Z2495 49),Z7786,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3644⟩,⟨⟨(R Z718 u80 80),(R (R Z5376 u20 20) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1657 u80 80),Z6548,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2734,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u16 Z785 16),Z5457,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R Z1815 u97 97),Z6660,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u65 Z232 65),Z4926,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5739,Z1154,Z1154⟩,⟨(R u104 Z2070 104),Z6837,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R u16 Z370 16),Z5116,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1347,Z6078,Z1347,Z1347⟩,⟨(R u109 Z2315 109),Z7369,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3427⟩,⟨⟨Z545,(R (R Z5283 u62 62) u126 126),Z545,Z545⟩,⟨(R u93 Z1497 93),Z6384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2549 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z907 u17 17) u20 20),Z5526,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6700,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u104 Z2869 104)⟩,⟨⟨Z281,(R (R Z4989 u62 62) u126 126),Z281,Z281⟩,⟨Z1195,(R (R Z5805 u62 62) u126 126),Z1195,Z1195⟩,⟨Z2156,Z6871,Z2156,Z2156⟩,Z3237⟩,⟨⟨(R u65 Z446 65),Z5158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z6148,Z1380,Z1380⟩,⟨(R u45 Z2334 45),Z7647,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3527⟩,⟨⟨Z568,(R (R Z5327 u20 20) u84 84),Z568,Z568⟩,⟨(R u29 Z1555 29),Z6452,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2587 49),Z3824⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4840,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z979,Z5591,Z979,Z979⟩,⟨(R Z1948 u40 40),Z6754,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨Z298,(R (R Z5052 u62 62) u126 126),Z298,Z298⟩,⟨(R Z1226 u20 20),Z5974,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2212 u44 44),Z7165,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3309 124)⟩,⟨⟨Z486,(R (R Z5195 u20 20) u84 84),Z486,Z486⟩,⟨Z1416,Z6214,Z1416,Z1416⟩,⟨(R u109 Z2421 109),Z7736,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3596⟩,⟨⟨(R u108 Z607 108),(R (R Z5352 u20 20) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1595 93),Z6496,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2628,Z3882⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4892 u62 62) u126 126),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1111,(R (R Z5661 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6801,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u124 Z3031 124)⟩,⟨⟨Z340,(R (R Z5078 u20 20) u84 84),Z340,Z340⟩,⟨(R u29 Z1255 29),Z6022,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2275 108),Z7260,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3355⟩,⟨⟨Z508,Z5238,Z508,Z508⟩,⟨(R u124 Z1458 124),Z6274,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2508 113),Z7844,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨Z722,(R (R Z5381 u20 20) u84 84),Z722,Z722⟩,⟨(R Z1735 u33 33),Z6556,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2764,Z4753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4761,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1761 u97 97),Z6580,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R Z2785 u126 126)⟩,⟨⟨Z189,Z4904,Z189,Z189⟩,⟨Z1133,(R (R Z5703 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6819,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R u124 Z3079 124)⟩,⟨⟨Z347,Z5089,Z347,Z347⟩,⟨(R u93 Z1299 93),Z6036,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7285,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3375⟩,⟨⟨Z518,Z5252,Z518,Z518⟩,⟨(R u93 Z1486 93),Z6352,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2522,Z3719⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4787 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u16 Z790 16),Z5464,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1834,Z6676,Z1834,Z1834⟩,Z2841⟩,⟨⟨Z261,Z4933,Z261,Z261⟩,⟨Z1167,(R (R Z5748 u62 62) u126 126),Z1167,Z1167⟩,⟨(R u104 Z2076 104),Z6844,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u104 Z389 104),Z5131,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1354,Z6088,Z1354,Z1354⟩,⟨(R u109 Z2321 109),Z7391,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3488⟩,⟨⟨Z556,Z5303,Z556,Z556⟩,⟨(R u29 Z1505 29),Z6408,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2554 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4811 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5540 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1860,Z6726,Z1860,Z1860⟩,(R u104 Z2878 104)⟩,⟨⟨Z287,(R (R Z5010 u62 62) u126 126),Z287,Z287⟩,⟨Z1203,(R (R Z5858 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u108 Z2166 108),Z6876,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3264⟩,⟨⟨Z465,Z5164,Z465,Z465⟩,⟨Z1396,Z6168,Z1396,Z1396⟩,⟨(R Z2381 u126 126),Z7680,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3546⟩,⟨⟨(R u16 Z577 16),(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1568 29),Z6470,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2602 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4852,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5604,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u104 Z1962 104),Z6761,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u124 Z2987 124)⟩,⟨⟨Z314,Z5061,Z314,Z314⟩,⟨Z1236,Z5988,Z1236,Z1236⟩,⟨(R u108 Z2222 108),Z7233,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3320⟩,⟨⟨Z496,(R (R Z5204 u20 20) u84 84),Z496,Z496⟩,⟨(R (R Z1438 u20 20) u60 60),Z6228,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R Z2456 u40 40) u44 44),Z7755,(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1626 16),Z6520,(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u124 Z2659 124),Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4768 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z778 16),(R (R Z5429 u62 62) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,Z6588,Z1774,Z1774⟩,Z2796⟩,⟨⟨(R Z193 u84 84),Z4910,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1138,Z5720,Z1138,Z1138⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6828,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z356,(R (R Z5100 u62 62) u126 126),Z356,Z356⟩,⟨Z1318,Z6052,Z1318,Z1318⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7352,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3385⟩,⟨⟨Z531,Z5262,Z531,Z531⟩,⟨(R u93 Z1490 93),Z6360,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2526 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4792 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u16 Z794 16),(R (R Z5492 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1847,Z6682,Z1847,Z1847⟩,Z2847⟩,⟨⟨Z268,(R (R Z4941 u20 20) u84 84),Z268,Z268⟩,⟨Z1179,Z5775,Z1179,Z1179⟩,⟨(R u109 Z2116 109),Z6851,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u104 Z398 104),Z5139,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1358,Z6108,Z1358,Z1358⟩,⟨(R u109 Z2325 109),Z7573,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨Z561,(R (R Z5313 u20 20) u84 84),Z561,Z561⟩,⟨(R u93 Z1528 93),Z6428,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2558 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4822,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z934 u81 81),Z5566,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u108 Z1864 108),Z6739,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R u104 Z2883 104)⟩,⟨⟨Z291,(R (R Z5019 u62 62) u126 126),Z291,Z291⟩,⟨Z1210,Z5954,Z1210,Z1210⟩,⟨(R u108 Z2176 108),Z6896,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3284⟩,⟨⟨Z475,Z5177,Z475,Z475⟩,⟨Z1408,Z6184,Z1408,Z1408⟩,⟨(R u45 Z2394 45),Z7692,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3578⟩,⟨⟨Z593,(R (R Z5342 u20 20) u84 84),Z593,Z593⟩,⟨(R u93 Z1582 93),Z6478,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2612 113),Z3856⟩⟩,⟨⟨⟨Z141,Z4858,Z141,Z141⟩,⟨(R u93 Z1070 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z6769,Z1969,Z1969⟩,Z3011⟩,⟨⟨(R Z325 u39 39),Z5068,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1247,Z5996,Z1247,Z1247⟩,⟨Z2230,Z7243,Z2230,Z2230⟩,Z3326⟩,⟨⟨Z501,Z5213,Z501,Z501⟩,⟨(R u124 Z1443 124),Z6244,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2490 49),Z7782,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩,⟨⟨(R u16 Z682 16),(R (R Z5368 u20 20) u84 84),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1654,Z6534,Z1654,Z1654⟩,(R u113 Z2708 113),Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4775,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u16 Z782 16),(R (R Z5441 u62 62) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u103 Z1808 103),Z6654,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u65 Z221 65),(R (R Z4919 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1145,Z5734,Z1145,Z1145⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6834,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 Z364 16),Z5108,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,Z6062,Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z7361,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3418⟩,⟨⟨Z542,(R (R Z5275 u62 62) u126 126),Z542,Z542⟩,⟨(R u93 Z1494 93),Z6368,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2530 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4798 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u16 Z798 16),(R (R Z5519 u62 62) u126 126),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R u108 Z1852 108),Z6692,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2855⟩,⟨⟨Z275,Z4954,Z275,Z275⟩,⟨Z1190,Z5785,Z1190,Z1190⟩,⟨(R Z2133 u97 97),Z6855,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3233⟩,⟨⟨(R u65 Z434 65),(R (R Z5146 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6130,Z1369,Z1369⟩,⟨(R u45 Z2330 45),Z7638,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3503⟩,⟨⟨Z565,(R (R Z5318 u20 20) u84 84),Z565,Z565⟩,⟨(R u93 Z1534 93),Z6440,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2578 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4831,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5582 u62 62) u126 126),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6750,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z295,(R (R Z5045 u62 62) u126 126),Z295,Z295⟩,⟨Z1217,Z5964,Z1217,Z1217⟩,⟨Z2187,Z7131,Z2187,Z2187⟩,Z3299⟩,⟨⟨Z482,Z5189,Z482,Z482⟩,⟨Z1412,Z6196,Z1412,Z1412⟩,⟨(R u109 Z2412 109),Z7722,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589⟩,⟨⟨(R u108 Z601 108),(R (R Z5348 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1592 93),Z6488,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2616 113),Z3875⟩⟩,⟨⟨⟨Z163,(R (R Z4874 u62 62) u126 126),Z163,Z163⟩,⟨Z1095,Z5656,Z1095,Z1095⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6775,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u103 Z333 103),(R (R Z5075 u20 20) u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1251,Z6014,Z1251,Z1251⟩,⟨(R u108 Z2269 108),Z7251,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3351⟩,⟨⟨Z505,(R (R Z5233 u62 62) u126 126),Z505,Z505⟩,⟨Z1451,Z6256,Z1451,Z1451⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7789,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3645⟩,⟨⟨(R Z719 u80 80),(R (R Z5377 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1658 u80 80),Z6550,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2750,(R (R Z4749 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4782 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u16 Z786 16),Z5458,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1818,Z6664,Z1818,Z1818⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z233 65),Z4927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1155,(R (R Z5741 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u104 Z2071 104),Z6838,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u124 Z3093 124)⟩,⟨⟨Z382,Z5120,Z382,Z382⟩,⟨Z1348,Z6080,Z1348,Z1348⟩,⟨(R u109 Z2316 109),Z7383,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3439⟩,⟨⟨Z546,Z5294,Z546,Z546⟩,⟨(R u93 Z1498 93),Z6386,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2550 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4802,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z908 u17 17),(R (R Z5530 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u104 Z1856 104),Z6704,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u104 Z2872 104)⟩,⟨⟨Z282,Z4992,Z282,Z282⟩,⟨Z1196,(R (R Z5812 u62 62) u126 126),Z1196,Z1196⟩,⟨(R Z2157 u44 44),Z6872,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3258⟩,⟨⟨(R u65 Z447 65),Z5159,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z6150,Z1383,Z1383⟩,⟨(R u109 Z2356 109),Z7651,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3533⟩,⟨⟨(R u16 Z570 16),(R (R Z5328 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1557 29),Z6454,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2588 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4842,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z982,Z5592,Z982,Z982⟩,⟨(R u104 Z1951 104),Z6755,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2942⟩,⟨⟨Z299,(R (R Z5056 u62 62) u126 126),Z299,Z299⟩,⟨Z1229,Z5976,Z1229,Z1229⟩,⟨(R u108 Z2217 108),Z7177,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3314 u126 126)⟩,⟨⟨Z488,(R (R Z5196 u20 20) u84 84),Z488,Z488⟩,⟨Z1419,Z6216,Z1419,Z1419⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7737,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3613⟩,⟨⟨(R u108 Z611 108),(R (R Z5353 u20 20) u84 84),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1606,Z6500,Z1606,Z1606⟩,(R Z2649 u60 60),Z3883⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4896 u62 62) u126 126),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1114,Z5666,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6804,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u103 Z341 103),(R (R Z5081 u20 20) u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1281 93),Z6024,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z7263,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3357⟩,⟨⟨Z509,(R (R Z5245 u62 62) u126 126),Z509,Z509⟩,⟨(R Z1460 u84 84),Z6276,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u113 Z2511 113),Z7846,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3677⟩,⟨⟨Z724,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z724,Z724⟩,⟨(R Z1736 u33 33),Z6560,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2773,Z4755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z773 u80 80),Z5420,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1762 u97 97),Z6582,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z190 u84 84),(R (R Z4905 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1134,(R (R Z5715 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6820,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R u124 Z3080 124)⟩,⟨⟨Z353,Z5092,Z353,Z353⟩,⟨(R Z1304 u81 81),Z6046,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7343,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3376⟩,⟨⟨Z519,(R (R Z5256 u62 62) u126 126),Z519,Z519⟩,⟨(R u93 Z1487 93),Z6354,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2523 49),Z3722⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4788 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u16 Z791 16),(R (R Z5471 u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1840 u40 40) u44 44),Z6678,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,Z2842⟩,⟨⟨Z262,(R (R Z4935 u62 62) u126 126),Z262,Z262⟩,⟨Z1170,Z5749,Z1170,Z1170⟩,⟨(R u104 Z2082 104),Z6846,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z391,(R (R Z5136 u62 62) u126 126),Z391,Z391⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨(R u109 Z2322 109),Z7526,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3489⟩,⟨⟨Z557,(R (R Z5305 u62 62) u126 126),Z557,Z557⟩,⟨(R u29 Z1506 29),Z6410,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2555 113),Z3795⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4812,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z5541,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6729,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,Z2879⟩,⟨⟨Z288,Z5011,Z288,Z288⟩,⟨Z1204,(R (R Z5864 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2171,Z6877,Z2171,Z2171⟩,Z3272⟩,⟨⟨Z466,Z5172,Z466,Z466⟩,⟨Z1400,Z6170,Z1400,Z1400⟩,⟨(R u45 Z2383 45),Z7681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3547⟩,⟨⟨Z579,(R (R Z5339 u20 20) u84 84),Z579,Z579⟩,⟨(R u29 Z1569 29),Z6472,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2603 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z988 u81 81),(R (R Z5606 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u104 Z1963 104),Z6762,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u124 Z2988 124)⟩,⟨⟨Z321,Z5062,Z321,Z321⟩,⟨Z1241,Z5990,Z1241,Z1241⟩,⟨(R u108 Z2223 108),Z7238,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3321⟩,⟨⟨Z497,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z497,Z497⟩,⟨(R (R Z1439 u20 20) u60 60),Z6232,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z7757,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3632⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5363 u20 20) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1628,Z6524,Z1628,Z1628⟩,(R u124 Z2662 124),Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4772,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z779 16),Z5432,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6592,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2810 u39 39)⟩,⟨⟨Z194,Z4911,Z194,Z194⟩,⟨Z1140,(R (R Z5723 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6829,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 Z358 16),Z5101,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1321,Z6054,Z1321,Z1321⟩,⟨(R u108 Z2290 108),Z7353,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3388⟩,⟨⟨Z533,Z5263,Z533,Z533⟩,⟨(R u93 Z1491 93),Z6362,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2527 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4794 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u16 Z795 16),(R (R Z5504 u62 62) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6683,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,Z2849⟩,⟨⟨Z269,(R (R Z4942 u20 20) u84 84),Z269,Z269⟩,⟨Z1180,(R (R Z5777 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u109 Z2121 109),Z6852,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z400 u80 80),Z5141,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1359,Z6120,Z1359,Z1359⟩,⟨(R u109 Z2326 109),Z7625,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩,⟨⟨Z562,(R (R Z5314 u20 20) u84 84),Z562,Z562⟩,⟨(R u93 Z1529 93),Z6430,(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2575,Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4824 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z936,(R (R Z5570 u62 62) u126 126),Z936,Z936⟩,⟨Z1871,Z6742,Z1871,Z1871⟩,(R u104 Z2885 104)⟩,⟨⟨Z292,Z5022,Z292,Z292⟩,⟨Z1211,Z5956,Z1211,Z1211⟩,⟨(R u108 Z2177 108),Z6977,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u124 Z3295 124)⟩,⟨⟨Z476,Z5179,Z476,Z476⟩,⟨Z1409,Z6186,Z1409,Z1409⟩,⟨(R u45 Z2398 45),Z7696,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3581⟩,⟨⟨Z594,(R (R Z5343 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1583 93),Z6480,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2613 113),Z3861⟩⟩,⟨⟨⟨Z150,Z4859,Z150,Z150⟩,⟨(R u93 Z1076 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1975,Z6770,Z1975,Z1975⟩,Z3018⟩,⟨⟨Z328,(R (R Z5071 u62 62) u126 126),Z328,Z328⟩,⟨(R Z1248 u84 84),Z6008,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2231,Z7245,Z2231,Z2231⟩,Z3327⟩,⟨⟨Z502,(R (R Z5220 u62 62) u126 126),Z502,Z502⟩,⟨Z1445,Z6246,Z1445,Z1445⟩,⟨(R u49 Z2491 49),Z7784,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3641⟩,⟨⟨Z696,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z696,Z696⟩,⟨(R Z1655 u80 80),Z6536,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2720 113),Z4742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4777,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u16 Z783 16),Z5443,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u103 Z1809 103),Z6656,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u65 Z226 65),(R (R Z4921 u20 20) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z5736 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u104 (R u103 Z2066 103) 104),Z6835,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z365,(R (R Z5113 u62 62) u126 126),Z365,Z365⟩,⟨Z1335,Z6066,Z1335,Z1335⟩,⟨(R u109 Z2313 109),Z7364,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3422⟩,⟨⟨Z543,Z5279,Z543,Z543⟩,⟨(R u93 Z1495 93),Z6380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2531 49),Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z5521,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u108 Z1853 108),Z6696,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2858⟩,⟨⟨Z276,Z4972,Z276,Z276⟩,⟨Z1192,(R (R Z5788 u62 62) u126 126),Z1192,Z1192⟩,⟨Z2136,Z6869,Z2136,Z2136⟩,Z3234⟩,⟨⟨(R u65 Z440 65),Z5147,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,Z6132,Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z7643,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3505⟩,⟨⟨(R u16 Z566 16),(R (R Z5323 u20 20) u84 84),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1553,Z6444,Z1553,Z1553⟩,(R u49 Z2579 49),Z3820⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4836 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5586 u62 62) u126 126),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1924,Z6752,Z1924,Z1924⟩,(R u113 Z2927 113)⟩,⟨⟨Z296,Z5047,Z296,Z296⟩,⟨Z1221,Z5966,Z1221,Z1221⟩,⟨Z2189,Z7139,Z2189,Z2189⟩,Z3300⟩,⟨⟨Z483,(R (R Z5192 u62 62) u126 126),Z483,Z483⟩,⟨Z1413,Z6200,Z1413,Z1413⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7725,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3591⟩,⟨⟨Z605,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z605,Z605⟩,⟨(R u93 Z1593 93),Z6492,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2617 113),Z3880⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4887 u62 62) u126 126),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1107,Z5657,Z1107,Z1107⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6777,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u124 Z3029 124)⟩,⟨⟨Z334,(R (R Z5076 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1252 u84 84),Z6016,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z7252,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3352⟩,⟨⟨Z506,Z5235,Z506,Z506⟩,⟨(R u124 Z1452 124),Z6260,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2506 113),Z7796,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3649⟩,⟨⟨(R Z720 u80 80),(R (R Z5378 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z6552,Z1712,Z1712⟩,(R Z2756 u62 62),Z4751⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4784 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z787 16),Z5460,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1821,Z6668,Z1821,Z1821⟩,(R u103 Z2833 103)⟩,⟨⟨Z244,Z4928,Z244,Z244⟩,⟨Z1158,Z5742,Z1158,Z1158⟩,⟨(R u104 Z2072 104),Z6839,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u104 Z383 104),(R (R Z5125 u62 62) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1349,Z6082,Z1349,Z1349⟩,⟨(R u109 Z2317 109),Z7386,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩,⟨⟨Z550,(R (R Z5296 u62 62) u126 126),Z550,Z550⟩,⟨(R u93 Z1499 93),Z6392,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2551 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z926,Z5535,Z926,Z926⟩,⟨(R u104 Z1857 104),Z6708,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2873⟩,⟨⟨Z284,(R (R Z5000 u62 62) u126 126),Z284,Z284⟩,⟨Z1198,(R (R Z5816 u62 62) u126 126),Z1198,Z1198⟩,⟨(R Z2158 u44 44),Z6873,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3260⟩,⟨⟨Z455,Z5160,Z455,Z455⟩,⟨Z1388,Z6152,Z1388,Z1388⟩,⟨(R u109 Z2359 109),Z7654,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3536⟩,⟨⟨(R u16 Z571 16),(R (R Z5329 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1564 29),Z6456,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2589 49),Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4843,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5599,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u104 Z1953 104),Z6758,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2946⟩,⟨⟨Z300,(R (R Z5057 u20 20) u84 84),Z300,Z300⟩,⟨Z1230,Z5980,Z1230,Z1230⟩,⟨(R u108 Z2218 108),Z7179,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3317⟩,⟨⟨Z491,(R (R Z5197 u20 20) u84 84),Z491,Z491⟩,⟨Z1425,Z6218,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7739,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3614⟩,⟨⟨(R Z612 u80 80),(R (R Z5357 u20 20) u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u16 Z1623 16),Z6512,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R (R Z2650 u20 20) u60 60),Z3884⟩⟩,⟨⟨⟨Z172,(R (R Z4899 u62 62) u126 126),Z172,Z172⟩,⟨Z1119,(R (R Z5670 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u103 Z2019 103),Z6808,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u124 Z3034 124)⟩,⟨⟨Z343,(R (R Z5082 u20 20) u84 84),Z343,Z343⟩,⟨(R u93 Z1286 93),Z6028,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),Z7264,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3359⟩,⟨⟨Z510,Z5247,Z510,Z510⟩,⟨(R u29 Z1483 29),Z6280,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2512 113),Z7848,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩,⟨⟨(R u16 Z729 16),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1756,Z6564,Z1756,Z1756⟩,(R Z2781 u126 126),Z4756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24032 ok24032)
