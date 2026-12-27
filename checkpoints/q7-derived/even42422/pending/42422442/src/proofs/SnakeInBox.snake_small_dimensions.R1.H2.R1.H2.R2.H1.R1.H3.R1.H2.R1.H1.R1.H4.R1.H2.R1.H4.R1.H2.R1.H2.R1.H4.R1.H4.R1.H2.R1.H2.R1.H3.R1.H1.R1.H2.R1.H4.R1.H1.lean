import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s30462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 12282388627) (lf 123156845821996) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 972858889278226440) (lf 16309215443) (lf 16309215443)) (node (lf 139654017663150) (lf 9076689898154307928120) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9961448981879698046982) (lf 92369446043676) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 66524279136309) (lf 139652204838996) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691900407449987498056) (lf 1099005860212703240) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775440055) (lf 9076870070726705397868) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12819095703) (lf 100067638165556) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 140754333892628) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 972886377069330446) (lf 778271) (lf 778271)) (lf 141304224522429)) (node (node (lf 57728185999397) (lf 7822338307344378200092) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 1130531063107223622) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 828752496758816804) (lf 15638257831) (lf 15638257831)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 99517816152213) (lf 117659824472116) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 972867685371379720) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329415253) (lf 9076897063737167347768) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 46732801187861) (lf 95668115193886) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 138001057775624) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454554312) (lf 828752495148040204) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 66528440393785)) (node (node (lf 10773348923201055662084) (lf 109964048269376) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12819226783) (lf 1130511269615927332) (lf 12819226783) (lf 12819226783)) (node (lf 17248821465) (lf 1108015258624950286) (lf 17248821465) (lf 17248821465)) (lf 9408965512754617893054)) (node (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1130534362850115672) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757233557544) (lf 972867685371740196) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424645268) (lf 139650191573046) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 882806686598234120) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641205941) (lf 8560262136579375169606) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 47832447049751) (lf 109962437656616) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 138001057775628) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 127550328799244) (lf 1728667) (lf 1728667)) (lf 136905775456473)) (node (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 2105537) (lf 137999850012710) (lf 2105537) (lf 2105537)) (node (lf 7047258181) (lf 972858889278717972) (lf 7047258181) (lf 7047258181)) (lf 3195139)) (node (node (lf 1062952877763674276) (lf 105564391079976) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1679437) (lf 140754334613612) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1153052357497307172) (lf 16040943787) (lf 16040943787)) (lf 3178809))) (node (node (node (lf 111062084173963) (lf 3187075) (lf 111062084173963) (lf 111062084173963)) (node (lf 101717107859607) (lf 9298122893429356281928) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 1044943972181000200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827109511223) (lf 1099005860212703312) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 237595) (lf 123156845821996) (lf 237595) (lf 237595)) (node (lf 4362575901) (lf 16844980238) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 972867685371379726) (lf 16980386013) (lf 16980386013)) (lf 9187586568371679461560)) (node (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276696404100) (lf 1130537659237564472) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443547813) (lf 8781478923887937257494) (lf 16443547813) (lf 16443547813)) (lf 3326217)) (node (node (lf 1433773) (lf 116559507521576) (lf 1433773) (lf 1433773)) (node (lf 7449747527) (lf 90162369511432) (lf 7449747527) (lf 7449747527)) (node (lf 1135037413930598572) (lf 1044926379995037734) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178821)))) (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 64324987412517) (lf 7896107279136445759534) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 140747420631048) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1098979471933440056) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570207763) (lf 105563585773596) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542185) (lf 138001057775643) (lf 35737953542185) (lf 35737953542185)) (node (lf 136903762043093) (lf 1108019656671526920) (lf 136903762043093) (lf 136903762043093)) (lf 140204310323415)) (node (node (lf 12953313437) (lf 136351522422836) (lf 12953313437) (lf 12953313437)) (node (lf 8523358271) (lf 1130511268676403222) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 1107994367903711246) (lf 17114587351) (lf 17114587351)) (lf 9445872513899808129212)) (node (node (lf 12416524455) (lf 116558702215196) (lf 12416524455) (lf 12416524455)) (node (lf 44535120453641) (lf 1130538759688732742) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 1153022670682914852) (lf 16577781959) (lf 16577781959)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 134702859493557) (lf 105565330604086) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470204565) (lf 1098968476816801800) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 8560181070686570725444) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108525670547) (lf 112160789856286) (lf 117108525670547) (lf 117108525670547)) (node (lf 9150449853405433594024) (lf 138003205521416) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 104576584825608356753915930) (lf 1044925280483049484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528306077785)) (node (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 137999715794980) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 6789140490831622602772) (lf 942183) (lf 942183)) (lf 141304358969569)) (node (node (lf 1417261) (lf 7379481348182792060968) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 140754334449752) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899561) (lf 1098968476817162276) (lf 136904835899561) (lf 136904835899561)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3228021) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508519) (lf 112163071557696) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1044936275599491080) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 8781695123058330501190) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985488019) (lf 123156577386536) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 138004279394316) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 738671705165299726) (lf 1810525) (lf 1810525)) (lf 141303956283609)) (node (node (lf 10846928735012546469894) (lf 138552156323916) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 11953868503918762827780) (lf 1130533259983028262) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7315693605) (lf 1153040261795479572) (lf 7315693605) (lf 7315693605)) (lf 3293443)) (node (node (lf 34637770711055) (lf 7896107275837910876200) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 1130538762775740532) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429613) (lf 7305739406784581795878) (lf 68726792429613) (lf 68726792429613)) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 42334217805837) (lf 42334217805837)) (node (lf 135801968418983) (lf 9298276015816687157320) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 140750776483848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 140753863868496) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269907) (lf 139649520484396) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 138005219033102) (lf 8389107765) (lf 8389107765)) (node (lf 16980353229) (lf 140748494503950) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 1035927981531660455) (lf 138555109113976) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12027736550504451858438) (lf 1130512371275055172) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986815079) (lf 1153040261929697302) (lf 7986815079) (lf 7986815079)) (lf 3293453)) (node (node (lf 12953428137) (lf 138549740404776) (lf 12953428137) (lf 12953428137)) (node (lf 7449698319) (lf 108856348885000) (lf 7449698319) (lf 7449698319)) (node (lf 1135037413527748780) (lf 8560262118987189125158) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 64325255864341) (lf 9150404814656219037748) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 1044917583901540360) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 9002983986652628320312) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 16844423176) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 123709622493385) (lf 108856348885004) (lf 123709622493385) (lf 123709622493385)) (lf 9372063017957968363702)) (node (node (lf 1581213) (lf 109963377180726) (lf 1581213) (lf 1581213)) (node (lf 4228243487) (lf 1130533258909286422) (lf 4228243487) (lf 4228243487)) (node (lf 53332555800657) (lf 135247849717774) (lf 53332555800657) (lf 53332555800657)) (lf 14093884496544365527102)) (node (node (lf 15637749925) (lf 136349911810076) (lf 15637749925) (lf 15637749925)) (node (lf 48933703852101) (lf 138004547862608) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1153029267752779812) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 103915996881045) (lf 9298059833138968330294) (lf 103915996881045) (lf 103915996881045)) (node (lf 9002984002601856041108) (lf 891803990382395400) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 140750642348100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136348821) (lf 136350046027806) (lf 117110136348821) (lf 117110136348821)) (node (lf 1116998273120764072) (lf 138004682096648) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056413) (lf 1044926379994693644) (lf 2056413) (lf 2056413)) (lf 13872496543863466033208)) (node (node (lf 99517413499013) (lf 139650862661696) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028284) (lf 1130533259848810532) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 7969732111551181389844) (lf 1990885) (lf 1990885)) (lf 1157564759124410592)) (node (node (lf 11068316684945203691532) (lf 7527082322370501181480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127556839325892) (lf 1130538761970434152) (lf 127556839325892) (lf 127556839325892)) (node (lf 9150634525732254580904) (lf 8781623046772594769956) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359023))) (node (node (node (lf 108862792450183) (lf 3162487) (lf 108862792450183) (lf 108862792450183)) (node (lf 65424633258007) (lf 136352327729216) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 891820483057057800) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298276040563618382004) (lf 1153052359779008582) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118208171532423) (lf 139649252048936) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 17181925388) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 891795194289242126) (lf 6510321693) (lf 6510321693)) (lf 136905641107641)) (node (node (lf 10847144912193109417990) (lf 136353669906516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 140754334040102) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 7305649325995941199894) (lf 15906709733) (lf 15906709733)) (lf 3449251)) (node (node (lf 11142328850567594852390) (lf 9371846801737359360040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 81365202731016) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 9076626837863919976486) (lf 139104127639757) (lf 139104127639757)) (lf 3522875))) (node (node (node (lf 9887797121271134789642) (lf 3359103) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 7010591510958326464662) (lf 9150539935839179931724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 134148203872264) (lf 66526426882133) (lf 66526426882133)) (node (lf 113038991888536552793096246) (lf 9076861052532334362712) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164998020038606868) (lf 109962840309806) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1130512368053829652) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 1044926379994693646) (lf 6510338135) (lf 6510338135)) (lf 2056435)) (node (node (lf 1384489) (lf 7379454319987958022172) (lf 1384489) (lf 1384489)) (node (lf 126458200129735) (lf 1130533261996294212) (lf 126458200129735) (lf 126458200129735)) (node (lf 7449927751) (lf 7305658340891777351716) (lf 7449927751) (lf 7449927751)) (lf 3195157)) (node (node (lf 105564794618024) (lf 9150404810258172526636) (lf 105564794618024) (lf 105564794618024)) (node (lf 6510223437) (lf 130849265795080) (lf 6510223437) (lf 6510223437)) (node (lf 7449960495) (lf 1153049059096592422) (lf 7449960495) (lf 7449960495)) (lf 3260743)))) (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 93091568025198314593337364) (lf 9150485879449511854132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 828752495148040200) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1153049060304551992) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (node (lf 101717107974313) (lf 90170355646472) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638600) (lf 738671705165299724) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 9372058511608756486326)) (node (node (lf 29140078370853) (lf 1490998) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114341567) (lf 140754333909014) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 140751984590862) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9445881521099734106334)) (node (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 17181139024) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196222757368004648) (lf 8781541981979301953572) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3195245) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424759972) (lf 9150548930943806783542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 1062940778772611080) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028069) (lf 9076861041537218084932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 954862087519248530) (lf 95668786282536) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417835) (lf 17181925384) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 1044943972181000204) (lf 2056415) (lf 2056415)) (lf 136905775554745)) (node (node (lf 1026919682631073957) (lf 1638472) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1581245) (lf 140754334023716) (lf 1581245) (lf 1581245)) (node (lf 133056612319460) (lf 7231871355800711905300) (lf 133056612319460) (lf 133056612319460)) (lf 1157564758855778496)) (node (node (lf 15906218155) (lf 7896026211044618059816) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 1108015258624950299) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 8707908128071660404772) (lf 7449976939) (lf 7449976939)) (lf 3391797))) (node (node (node (lf 9740205152082650513412) (lf 3309943) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730988573316399126) (lf 7896161336625625464904) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 1098986069003108360) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 1108004263508508752) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 109962706092076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224227824150015983770) (lf 137999849668622) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 828752495148040206) (lf 6241755165) (lf 6241755165)) (lf 136904835801273)) (node (node (lf 100616656707719) (lf 136353804124246) (lf 100616656707719) (lf 100616656707719)) (node (lf 117111747289221) (lf 1130522266074546232) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 9076536757075279380502) (lf 16443613413) (lf 16443613413)) (lf 3211529)) (node (node (lf 12819226791) (lf 9150503887250951602216) (lf 12819226791) (lf 12819226791)) (node (lf 129756131049668) (lf 5368807432) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104127590573) (lf 8560181054193896308774) (lf 139104127590573) (lf 139104127590573)) (lf 3440961))) (node (node (node (lf 3154239499) (lf 3473791) (lf 3154239499) (lf 3154239499)) (node (lf 9076653869361651826838) (lf 139651667968076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1098997064119549960) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204444672231) (lf 1153055659521900632) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1302559) (lf 1425454) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1130533258775068692) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 140749836845070) (lf 778327) (lf 778327)) (lf 14020088513050138345532)) (node (node (lf 31338833174537) (lf 7822284264148849655836) (lf 31338833174537) (lf 31338833174537)) (node (lf 126458200121478) (lf 140754334285892) (lf 126458200121478) (lf 126458200121478)) (node (lf 6912794663) (lf 8707610890496253411364) (lf 6912794663) (lf 6912794663)) (lf 3277079)) (node (node (lf 7717953587) (lf 109962706092076) (lf 7717953587) (lf 7717953587)) (node (lf 12470512451469814947858) (lf 747678904554258440) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 140203773452463) (lf 7969885253729721565240) (lf 140203773452463) (lf 140203773452463)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 16308953267) (lf 7379517380278345973806) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1071938082556772360) (lf 14430134419) (lf 14430134419)) (node (lf 139654017630382) (lf 1153030368606601272) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 94568469331996) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 139652339056726) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900407449987481672) (lf 140753058463752) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905775308983) (lf 9076897092324469669996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 1130493676490096662) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 1044943972181000206) (lf 8523603999) (lf 8523603999)) (lf 9445872513900345131228)) (node (node (lf 57727112224777) (lf 112160655638556) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1130533262130511942) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 7969822192339821985828) (lf 16577847527) (lf 16577847527)) (lf 3440925))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 134702322573477) (lf 123157382692916) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771093) (lf 1044925280483049480) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867093) (lf 1153055657374416952) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645083369476) (lf 100066161770526) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614280873) (lf 138001863180296) (lf 136901614280873) (lf 136901614280873)) (node (lf 778333) (lf 882795691481792524) (lf 778333) (lf 778333)) (lf 66528440295513)) (node (node (lf 10773348927599102173188) (lf 112163071557696) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 17114325167) (lf 891802896575283236) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 1108016358136594446) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 141304359002361)) (node (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 1130537661385048152) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835915977) (lf 1044925280483409956) (lf 136904835915977) (lf 136904835915977)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (node (lf 1499191) (lf 9298276005921082507318) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 891813885987192840) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641074869) (lf 8781623065464292442182) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10256632915856606773254) (lf 112161460944936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056381) (lf 138001863180300) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 140751984590860) (lf 2056395) (lf 2056395)) (lf 136905775456441)) (node (node (lf 30239724216359) (lf 123158993305676) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 1130522264866586662) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1107966880113098772) (lf 7047258149) (lf 7047258149)) (lf 3219847)) (node (node (lf 1433647) (lf 9371810772940340330536) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 1130537662861443182) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 9076897052742051069988) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211577))) (node (node (node (lf 24740957888523) (lf 3219847) (lf 24740957888523) (lf 24740957888523)) (node (lf 135802102669479) (lf 9371909869724328706120) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 1071965570347876360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440148023) (lf 140753058463824) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 253979) (lf 1409068) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 138004279394318) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 1044925280483049486) (lf 14832804045) (lf 14832804045)) (lf 9445854497302006923448)) (node (node (lf 127005338427527) (lf 2031736) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276964839556) (lf 1130538758749208632) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 1153022669743390742) (lf 15369543845) (lf 15369543845)) (lf 3178765)) (node (node (lf 12953444521) (lf 9150548923247225389096) (lf 12953444521) (lf 12953444521)) (node (lf 5436399631) (lf 91262015356936) (lf 5436399631) (lf 5436399631)) (node (lf 1067481769849749676) (lf 1071947978161913894) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3195205)))) (node (node (node (node (lf 1161938600137375748) (lf 3178841) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 33538930286629) (lf 109962840309806) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972369477) (lf 747680004065902600) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 140749837041720) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 109961632350236) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023605) (lf 138004682096667) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709622509769) (lf 140753863868424) (lf 123709622509769) (lf 123709622509769)) (lf 140204310323383)) (node (node (lf 15100797085) (lf 138550545711156) (lf 15100797085) (lf 15100797085)) (node (lf 4228309039) (lf 1130512368188047382) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 140750776483854) (lf 14967038111) (lf 14967038111)) (lf 9335178535360133824700)) (node (node (lf 15637749927) (lf 9298113862040845713436) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745223) (lf 140754334302278) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 882795692287361060) (lf 16577781927) (lf 16577781927)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 101716973625493) (lf 7896107283534492270646) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 140748494503944) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434528969722038816768052) (lf 1153030369411907652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (node (lf 1116998273120780468) (lf 127553751547912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827037) (lf 1062939679260966924) (lf 1827037) (lf 1827037)) (lf 66528306077753)) (node (node (lf 99517145063557) (lf 1572928) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 1130522264732368932) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1594336947366314084) (lf 7231862348601457147924) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 141304358969537)) (node (node (lf 24741897609229) (lf 95668786282536) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906181) (lf 1130533264412213352) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 1107975676206120996) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 116561118134336) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 1071957873766367240) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 9003056051943247773766) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532435) (lf 1376296) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 138004547862540) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 747678904554258446) (lf 6510321749) (lf 6510321749)) (lf 141303956283577)) (node (node (lf 10847144912193109426215) (lf 139651667968076) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 11953940561512800755716) (lf 1130534359494672422) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852564549) (lf 8781695095570539806740) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 61027123585063) (lf 109962437656616) (lf 61027123585063) (lf 61027123585063)) (node (lf 51132727140365) (lf 140754334679156) (lf 51132727140365) (lf 51132727140365)) (node (lf 59930162339885) (lf 828753596270444582) (lf 59930162339885) (lf 59930162339885)) (lf 3391803))) (node (node (node (lf 9887652997285959254020) (lf 3441021) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 105015642742935) (lf 9372062992111659581512) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 118753162035208) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 9003056061838852423768) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269899) (lf 98967723868206) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 17181925390) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 882796790993436686) (lf 14832738461) (lf 14832738461)) (lf 1040507)) (node (node (lf 1035923583082487942) (lf 139654620758136) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023060679) (lf 138001863278660) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 9076861016248450646038) (lf 7047274567) (lf 7047274567)) (lf 3211535)) (node (node (lf 1417385) (lf 139649252048936) (lf 1417385) (lf 1417385)) (node (lf 6375923727) (lf 5368823816) (lf 6375923727) (lf 6375923727)) (node (lf 1957999) (lf 1153040263003439142) (lf 1957999) (lf 1957999)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 33538661720085) (lf 105565196386356) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 1098960780235292680) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 9076770962947600744504) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 123155772080156) (lf 12013723795) (lf 12013723795)) (node (lf 11511308769138242404392) (lf 16844439560) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 136904298930389) (lf 5368823820) (lf 136904298930389) (lf 136904298930389)) (lf 9372063017957968232630)) (node (node (lf 1843357) (lf 112162400469046) (lf 1843357) (lf 1843357)) (node (lf 8523341871) (lf 1130534358420930582) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 17180524558) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 115457101795695841518534718)) (node (node (lf 128105521160357) (lf 7084306415907579953182) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 138004682096720) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500738633) (lf 891802891542118436) (lf 66527500738633) (lf 66527500738633)) (lf 3490079))) (node (node (node (lf 107763146588293) (lf 3309929) (lf 107763146588293) (lf 107763146588293)) (node (lf 134702859460773) (lf 9371846809433940754486) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002017000365523092) (lf 91264834125832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 8560262135479863541828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136283269) (lf 138549069316126) (lf 117110136283269) (lf 117110136283269)) (node (lf 516157) (lf 138005084798984) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1062950674377408524) (lf 1810587) (lf 1810587)) (lf 141303956300021)) (node (node (lf 125906229502117) (lf 116561655005256) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028280) (lf 1130534359360454692) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925351) (lf 8781388850795878055956) (lf 1925351) (lf 1925351)) (lf 1157564759124410560)) (node (node (lf 11068532865973856059428) (lf 9150395800859894513704) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296258756) (lf 140754334580840) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117020816129196200) (lf 9002983975657512042532) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408175))) (node (node (node (lf 1188972292462395396) (lf 3211639) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 65425170161703) (lf 7822338331533634011208) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164807) (lf 107757508788232) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150688575524852891828) (lf 1044953867785797712) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782210711) (lf 95669054717996) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 82471626653710) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 82468740972558) (lf 8389369941) (lf 8389369941)) (lf 141303956185305)) (node (node (lf 100617059377319) (lf 138552693194836) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 1130511270958104632) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 738672807629848598) (lf 16443580645) (lf 16443580645)) (lf 3514795)) (node (node (lf 11142328850567594852366) (lf 7822338313941447966760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 90162369495048) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639725) (lf 1153022670817132582) (lf 139104127639725) (lf 139104127639725)) (lf 3350935))) (node (node (node (lf 9887797121271134789636) (lf 3383707) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9076653869361651925158) (lf 9298113888429124780108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 17180524552) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672243) (lf 1153051261475323992) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020038606860) (lf 112161863598126) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980123837) (lf 137998642053140) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 1071947978161569806) (lf 794719) (lf 794719)) (lf 2056427)) (node (node (lf 31338833174565) (lf 92369446043676) (lf 31338833174565) (lf 31338833174565)) (node (lf 117661167575174) (lf 1130534361507938372) (lf 117661167575174) (lf 117661167575174)) (node (lf 7449927719) (lf 747687703466000420) (lf 7449927719) (lf 7449927719)) (lf 3277077)) (node (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 6510223433) (lf 134148203331592) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 9076861025044543668262) (lf 69826438291503) (lf 69826438291503)) (lf 3293511)))) (node (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 101716973740197) (lf 9371846808334429126708) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 882795691481792520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 9076861034940148318264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465171) (lf 139648446742556) (lf 29139004465171) (lf 29139004465171)) (node (lf 136901614297269) (lf 137999715434504) (lf 136901614297269) (lf 136901614297269)) (node (lf 1117015867454570708) (lf 747678904554258444) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2039929)) (node (node (lf 29140078338053) (lf 136351656640566) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 747687708499165220) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 1062977062656868366) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9445881521099734106302)) (node (node (lf 7181033515) (lf 7896026205547059920926) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 17181925456) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 9002902910864219226148) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424759956) (lf 9371909859828724056118) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 1071947978161569800) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028053) (lf 972886377069412422) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954862087049461892) (lf 98967321215016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558540946620442) (lf 137998641561612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 1071965570347876364) (lf 1826971) (lf 1826971)) (lf 141303956300009)) (node (node (lf 1026915284316102788) (lf 136352864600136) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1581241) (lf 1130504672680280102) (lf 1581241) (lf 1581241)) (node (lf 1876069) (lf 7305739396888977145876) (lf 1876069) (lf 1876069)) (lf 1157563659344150720)) (node (node (lf 12684992677) (lf 100066832859176) (lf 12684992677) (lf 12684992677)) (node (lf 630859) (lf 1108015261108060268) (lf 630859) (lf 630859)) (node (lf 109412288176133265261412394) (lf 8781695104366632828964) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424565))) (node (node (node (lf 1188989886728839174) (lf 3342711) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 101717107957927) (lf 116561655005256) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 140750642249736) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440377431) (lf 140751984590928) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 963870386419851410) (lf 112161729380396) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548349) (lf 138001057775630) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 882795691481792526) (lf 8389369885) (lf 8389369885)) (lf 9445854497302812360920)) (node (node (lf 127005875314855) (lf 138552827412566) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840311429) (lf 1130531062167699512) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 7305658333195195957270) (lf 15906676933) (lf 15906676933)) (lf 3227913)) (node (node (lf 16040452263) (lf 9298077839840896450600) (lf 16040452263) (lf 16040452263)) (node (lf 129757137707210) (lf 127550328242184) (lf 129757137707210) (lf 129757137707210)) (node (lf 130307497500845) (lf 8781541983078813581350) (lf 130307497500845) (lf 130307497500845)) (lf 3506497))) (node (node (node (lf 25840603750407) (lf 3506559) (lf 25840603750407) (lf 25840603750407)) (node (lf 9076653868811560468630) (lf 9372062994310682837068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 140751984590856) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672215) (lf 1153056759033544792) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551816850382935736334) (lf 136351119769646) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 1130534358286712852) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1044942872669356046) (lf 8523604055) (lf 8523604055)) (lf 141304224719085)) (node (node (lf 57728185999399) (lf 105563585773596) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 138001997496390) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 1153012775078117412) (lf 16040927463) (lf 16040927463)) (lf 3293463)) (node (node (lf 12282405043) (lf 7822338316140471222316) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 828743699054886920) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 8560181064089500958776) (lf 139654017663206) (lf 139654017663206)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 16308920467) (lf 7896026214343152943150) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1098959680723648520) (lf 16309182611) (lf 16309182611)) (node (lf 1144045712696983726) (lf 972878680488017976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 95667980976156) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 136354475212896) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709622509781) (lf 1108015258624950280) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310421719) (lf 1153056760375722092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 999903581552459926) (lf 109963242962996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592303) (lf 1130494776001740822) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1062958370958917646) (lf 15101321431) (lf 15101321431)) (lf 9445872513900345131196)) (node (node (lf 57728185999369) (lf 9298077833243826683932) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852103) (lf 1130534361642156102) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 8560118002699601379364) (lf 16040911047) (lf 16040911047)) (lf 3473693))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510330671253) (lf 1062939679260966920) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727597867061) (lf 891820483728162884) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182981059645553156100) (lf 105563719991326) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 136902151184553) (lf 138001997414408) (lf 136902151184553) (lf 136902151184553)) (node (lf 761939) (lf 891802890870751244) (lf 761939) (lf 761939)) (lf 66528440295481)) (node (node (lf 10773348927599370608644) (lf 116561118134336) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 17114325151) (lf 1130512369127571492) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 675621313334919188) (lf 843877) (lf 843877)) (lf 141304359002337)) (node (node (lf 15772016811) (lf 94569274638376) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 1130538760896692312) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915945) (lf 1062939679261327396) (lf 136904835915945) (lf 136904835915945)) (lf 3227943))) (node (node (node (lf 2617434119) (lf 3178869) (lf 2617434119) (lf 2617434119)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 101160438923272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461525) (lf 1153040265150922822) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10256777031044682629126) (lf 116559507521576) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564851) (lf 138001997414412) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 1071984262045827084) (lf 1663131) (lf 1663131)) (lf 136905775325369)) (node (node (lf 30239724199943) (lf 1671244) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 1044926383417786406) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 140747421122580) (lf 7852630117) (lf 7852630117)) (lf 3260675)) (node (node (lf 25841409253391) (lf 7527172394363048755240) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921869) (lf 1130538762373087342) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1153055656032239652) (lf 1941613) (lf 1941613)) (lf 3277113))) (node (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 135802102669463) (lf 136352864600136) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 1098987168514752520) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 1108015258624950352) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286299) (lf 136350985551916) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 138004682096654) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 1071946878649925646) (lf 16980353237) (lf 16980353237)) (lf 9445854496202495295672)) (node (node (lf 127005875298439) (lf 2064508) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 140749837656120) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1098960780235767830) (lf 1892455) (lf 1892455)) (lf 3195149)) (node (node (lf 1433769) (lf 123156577386536) (lf 1433769) (lf 1433769)) (node (lf 6376005647) (lf 101158827966472) (lf 6376005647) (lf 6376005647)) (node (lf 1135037413930401964) (lf 1098969576328790054) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3211609) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 117659421818926) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 828744798566531080) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 8560262128882793775160) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023593) (lf 138005084799003) (lf 66524816023593) (lf 66524816023593)) (node (lf 136904298930391) (lf 90162369511436) (lf 136904298930391) (lf 136904298930391)) (lf 140204310192311)) (node (node (lf 1581215) (lf 139650057355316) (lf 1581215) (lf 1581215)) (node (lf 4228309023) (lf 1130522263792844822) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 118753162035214) (lf 17114587295) (lf 17114587295)) (lf 2089087)) (node (node (lf 128105521160359) (lf 117658213859356) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 138003205521488) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 7969876235535350530084) (lf 15503777959) (lf 15503777959)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025317) (lf 109963377180726) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 828753594659684360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 972885277557784644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339626117) (lf 117658348077086) (lf 99516339626117) (lf 99516339626117)) (node (lf 1116994424628740264) (lf 138004279394312) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1810643) (lf 1071946878649925644) (lf 1810643) (lf 1810643)) (lf 66528305946681)) (node (node (lf 125906229469349) (lf 136352327729216) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 1044925283906158628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 7305649324896429572116) (lf 1892581) (lf 1892581)) (lf 141304224751841)) (node (node (lf 59926403964941) (lf 6715425583125804515368) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044953874296258756) (lf 1130534363923857512) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1117020816129425576) (lf 140748494864420) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 30239992635415) (lf 9298113881832055013440) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1107986671322202120) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513108) (lf 1153049061244076102) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 118209782145171) (lf 136350717116456) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 138004682096652) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 1044916484389896206) (lf 6510321741) (lf 6510321741)) (lf 136905641238745)) (node (node (lf 10847144907794660253702) (lf 117661971955796) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 11953940565910847266820) (lf 1130537658029604902) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7852564517) (lf 9076861015148939018260) (lf 7852564517) (lf 7852564517)) (lf 3326211)) (node (node (lf 61026049777679) (lf 9150485872852442087464) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 140754334695542) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 7969822193439333613606) (lf 68726792233005) (lf 68726792233005)) (lf 3440955))) (node (node (node (lf 9887797112474035109892) (lf 3506557) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802505322663) (lf 9372081006510169096264) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287348821) (lf 127550328799240) (lf 53332287348821) (lf 53332287348821)) (node (lf 113039213253971786519593046) (lf 9076843038133824847960) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1286173) (lf 100067235512366) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 1130494775867523092) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 891803990382395406) (lf 16980353181) (lf 16980353181)) (lf 2072827)) (node (node (lf 1035927981128999046) (lf 139654889193596) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 118210990497927) (lf 1130522266879852612) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 6789149506826970382372) (lf 7047274535) (lf 7047274535)) (lf 3244303)) (node (node (lf 1581229) (lf 9372080988917983051816) (lf 1581229) (lf 1581229)) (node (lf 7449665551) (lf 118753161494536) (lf 7449665551) (lf 7449665551)) (node (lf 8523735147) (lf 8707908129171172032550) (lf 8523735147) (lf 8523735147)) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3440987) (lf 80273610948740) (lf 80273610948740)) (node (lf 64324987297813) (lf 7896107282434980642868) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 140747554865160) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 1153040264211398712) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 1277980) (lf 14161207443) (lf 14161207443)) (node (lf 11511308769138242388008) (lf 137998641561608) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 136903762026697) (lf 127550328258572) (lf 136903762026697) (lf 136903762026697)) (lf 9150697582724241866934)) (node (node (lf 1843393) (lf 116560447045686) (lf 1843393) (lf 1843393)) (node (lf 8523341855) (lf 1130537656955863062) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 1044953867785797646) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304358953199)) (node (node (lf 15637881001) (lf 7379454321087469649950) (lf 15637881001) (lf 15637881001)) (node (lf 44535120437257) (lf 138005084799056) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731139051561) (lf 7969885242734605287460) (lf 57731139051561) (lf 57731139051561)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 134702322458773) (lf 112162400469046) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834291348) (lf 972868784883023880) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576181) (lf 1153040265016705092) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733704834072708) (lf 139648580960286) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516147) (lf 138005219033096) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 972885277557686284) (lf 1827027) (lf 1827027)) (lf 136905775554793)) (node (node (lf 125906229436549) (lf 117661166649416) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223011896) (lf 1130537657895387172) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990887) (lf 9002749779680795328532) (lf 1990887) (lf 1990887)) (lf 9482770506747171569856)) (node (node (lf 11068532865973856059404) (lf 7084369471799921393704) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127557845983430) (lf 1130534364192292972) (lf 127557845983430) (lf 127557845983430)) (node (lf 1117020815994978472) (lf 9076770951952484466724) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3457327))) (node (node (node (lf 1188989884648439812) (lf 3252619) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633159703) (lf 112163608428616) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 972885277557686280) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 1071975465952673872) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145159) (lf 98967589650476) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 137998775795726) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1071939182068416526) (lf 6241820701) (lf 6241820701)) (lf 141303956185273)) (node (node (lf 96218610196615) (lf 139652204838996) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 1130512370469748792) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 7969732112650693017622) (lf 15638241477) (lf 15638241477)) (lf 3547567)) (node (node (lf 11745452199) (lf 7896125290236420390952) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464516) (lf 91262015340552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307900154029) (lf 9002893904764476096550) (lf 130307900154029) (lf 130307900154029)) (lf 3375425))) (node (node (node (lf 25840603750411) (lf 3408255) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653869361651925142) (lf 123158993305676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 1044953867785797640) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775538391) (lf 1153052360986968152) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12684861589) (lf 116559910174766) (lf 12684861589) (lf 12684861589)) (node (lf 12685058221) (lf 1130522263658627092) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1098969576328445966) (lf 8523620447) (lf 8523620447)) (lf 2072701)) (node (node (lf 22542605918217) (lf 94568469331996) (lf 22542605918217) (lf 22542605918217)) (node (lf 126457260597382) (lf 1130537660042870852) (lf 126457260597382) (lf 126457260597382)) (node (lf 7986798663) (lf 7969741127546529169444) (lf 7986798663) (lf 7986798663)) (lf 3326229)) (node (node (lf 3691421747) (lf 9298023798844391161900) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791060552) (lf 17179983880) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523735087) (lf 7969876246530466807864) (lf 8523735087) (lf 8523735087)) (lf 3342663)))) (node (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 101716973740181) (lf 112162266251316) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 891802890870751240) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 9076870042139403075640) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509587) (lf 92369580261406) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 91269867290632) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117012018962530504) (lf 891794094777597964) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 66528440393833)) (node (node (lf 10773132750418941878276) (lf 138550679928886) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12819292319) (lf 1130494776941264932) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 1071984262045827086) (lf 15101321433) (lf 15101321433)) (lf 9445881521099733975230)) (node (node (lf 11745468587) (lf 105563719991326) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 1130531064315183192) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751456828358694338600) (lf 9076689887159191650340) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3309933) (lf 4764803079) (lf 4764803079)) (node (lf 9002839869819446395028) (lf 123157516910646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 1098969576328445960) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028021) (lf 1044943972181082182) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087519248516) (lf 100066832859176) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564861) (lf 90170355646476) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1098987168514752524) (lf 1728715) (lf 1728715)) (lf 141303956299993)) (node (node (lf 1026919682362613892) (lf 138551887888456) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17248559289) (lf 1130511269750145062) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 828743700665794580) (lf 7315726437) (lf 7315726437)) (lf 3162371)) (node (node (lf 15906218149) (lf 9150404808059149271080) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 1108015258960576620) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1153049058962374692) (lf 16040960235) (lf 16040960235)) (lf 3424567))) (node (node (node (lf 1188989886728839172) (lf 3375481) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 101717107957911) (lf 117661166649416) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 108857020432392) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440377399) (lf 1062977062656868432) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 963870385950048390) (lf 116559775957036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 138001863180302) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 891802890870751246) (lf 15101305045) (lf 15101305045)) (lf 9445854497302812360888)) (node (node (lf 127004935774343) (lf 139652339056726) (lf 127004935774343) (lf 127004935774343)) (node (lf 954875284611965060) (lf 1130533261190987832) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906676901) (lf 1153012774138593302) (lf 15906676901) (lf 15906676901)) (lf 3260681)) (node (node (lf 1071961176664260774) (lf 9371864816135868874792) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 129749619933192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 9002902911963730853926) (lf 139104127393965) (lf 139104127393965)) (lf 3522881))) (node (node (node (lf 2080497671) (lf 3539327) (lf 2080497671) (lf 2080497671)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584173128) (lf 1062977062656868360) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 140204444672183) (lf 9076861061328427384936) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613777399830) (lf 138550143057966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091053) (lf 1130537656821645332) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1071964470836232206) (lf 6376054815) (lf 6376054815)) (lf 141304224719069)) (node (node (lf 57727112241161) (lf 9298023790048298139676) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 1130522267014070342) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 7231952429390097743908) (lf 16577798375) (lf 16577798375)) (lf 3326231)) (node (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 882786895388639240) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 8781541992974418231352) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3293521))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 1482805) (lf 100067235512366) (lf 1482805) (lf 1482805)) (node (lf 1089988771796639890) (lf 1107966880112607240) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1990771) (lf 1044936275599687736) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 100066027552796) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441764553) (lf 140753461166088) (lf 119311441764553) (lf 119311441764553)) (lf 140204310421687)) (node (node (lf 1302685) (lf 1474612) (lf 1302685) (lf 1302685)) (node (lf 4362592287) (lf 1130504671606538262) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 1071965570347876366) (lf 17114603743) (lf 17114603743)) (lf 9445872513900345000124)) (node (node (lf 11342766245) (lf 7896161312436369653788) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874311) (lf 1130537660177088582) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9002839860469435924516) (lf 16040911015) (lf 16040911015)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206549) (lf 1071946878649925640) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305913909) (lf 7969885260326791331908) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626131) (lf 109961766567966) (lf 99516339626131) (lf 99516339626131)) (node (lf 864792845495992488) (lf 16844980232) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778323) (lf 90165322481676) (lf 778323) (lf 778323)) (lf 66528440164409)) (node (node (lf 99517413531813) (lf 117660629778496) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371810785588483047582) (lf 90170356006948) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942181) (lf 6125057704176870785044) (lf 942181) (lf 942181)) (lf 141304359002305)) (node (node (lf 1053937981860438154) (lf 7084333443002902364200) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147973) (lf 140751985139800) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1071946878650286116) (lf 136904835899593) (lf 136904835899593)) (lf 3260711))) (node (node (node (lf 4764917767) (lf 3195253) (lf 4764917767) (lf 4764917767)) (node (lf 31339772698647) (lf 9371846814931498893376) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 972878680487821320) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 8707908146763358076998) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10256777044238822162438) (lf 117659019165736) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 16844980236) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 1108015258624950284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141303956283625)) (node (node (lf 56628540203047) (lf 136353133035596) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565911115726917) (lf 1130531060959739942) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7315693637) (lf 8781623037976501747732) (lf 7315693637) (lf 7315693637)) (lf 3285391)) (node (node (lf 61026049810471) (lf 7822320299542938452008) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 140754334629998) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 7231952430489609371686) (lf 68726792478765) (lf 68726792478765)) (lf 3309881))) (node (node (node (lf 42333143932933) (lf 3391869) (lf 42333143932933) (lf 42333143932933)) (node (lf 100617327796375) (lf 139651399532616) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1107994367903711240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 1108019656671526992) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 138550008840236) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 138005084798990) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 1098968476816801806) (lf 14832803997) (lf 14832803997)) (lf 2056315)) (node (node (lf 819750800968704134) (lf 2080894) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5839069255) (lf 140754334187576) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 140747555340310) (lf 7449944167) (lf 7449944167)) (lf 3244301)) (node (node (lf 1581231) (lf 136350717116456) (lf 1581231) (lf 1581231)) (node (lf 7449747471) (lf 107756703039496) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 140748629082150) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 7379517383576880857140) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133264076869) (lf 891795194289242120) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395719213236274) (lf 8781623057767711047736) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (node (lf 11511056563710617616424) (lf 17181925403) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 136903762043081) (lf 91262015356940) (lf 136903762043081) (lf 136903762043081)) (lf 9372063017957968363734)) (node (node (lf 1843359) (lf 105565330604086) (lf 1843359) (lf 1843359)) (node (lf 8523341879) (lf 1130531059885998102) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 127550328799246) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 12416524453) (lf 9298122869240100470812) (lf 12416524453) (lf 12416524453)) (node (lf 57729259986953) (lf 138004279394384) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 9002893903664964468772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 134702591025301) (lf 9150485880549023481910) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406036) (lf 882796790993436680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 1044942872669454404) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670533) (lf 1294366) (lf 117108525670533) (lf 117108525670533)) (node (lf 1116998273120780456) (lf 138004547862536) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810635) (lf 891803990382395404) (lf 1810635) (lf 1810635)) (lf 66527500640313)) (node (node (lf 125905424130181) (lf 138551351017536) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187619047702584) (lf 1130531060825522212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 738671708118220820) (lf 1925349) (lf 1925349)) (lf 141304224751809)) (node (node (lf 59926403915789) (lf 7379508369780556333096) (lf 59926403915789) (lf 59926403915789)) (node (lf 118760746303684) (lf 1130537662458789992) (lf 118760746303684) (lf 118760746303684)) (node (lf 1049465172316979368) (lf 8560262117887677497380) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3342709) (lf 13356032135) (lf 13356032135)) (node (lf 65424633258023) (lf 123158187999296) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 140749836845064) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513076) (lf 9076861042636729712710) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100615985488007) (lf 138549740404776) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 138005084798988) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 738672804676943886) (lf 8389402717) (lf 8389402717)) (lf 136905641238713)) (node (node (lf 10847144912192706764806) (lf 1736788) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11953940565911115702276) (lf 1130538757541249062) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6778560549) (lf 9076870022348193775636) (lf 6778560549) (lf 6778560549)) (lf 3416479)) (node (node (lf 11142112669538808283150) (lf 9298059825442386935848) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 939622408) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 8560118003799113007142) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506491))) (node (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 116561923440716) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 130849266335752) (lf 48934106603593) (lf 48934106603593)) (node (lf 113039213253971786519593014) (lf 1153049062452035672) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 33537050976269) (lf 105564793733166) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107741) (lf 1130504671472320532) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 91264834125838) (lf 1826911) (lf 1826911)) (lf 2089211)) (node (node (lf 1035927981531652230) (lf 9297870667660967264284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007083520135) (lf 1130531062973005892) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986864231) (lf 7231871364596804927524) (lf 7986864231) (lf 7986864231)) (lf 3424531)) (node (node (lf 1581225) (lf 9297969755648862617644) (lf 1581225) (lf 1581225)) (node (lf 12322920488879407054918) (lf 127550328258568) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 69826438324271) (lf 8781695105466144456742) (lf 69826438324271) (lf 69826438324271)) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3539291) (lf 1089541) (lf 1089541)) (node (lf 93089501971846011145191444) (lf 109963242962996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995510293) (lf 747687700647411720) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 9076843020541638803512) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 136349911810076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 137998775795720) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930377) (lf 130849265795084) (lf 136904298930377) (lf 136904298930377)) (lf 9372063017957162926262)) (node (node (lf 123158188507292) (lf 117659958689846) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953575607) (lf 1130538756467507222) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 1071975465952673806) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358953151)) (node (node (lf 1044936279962468516) (lf 92369580261406) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57730333745221) (lf 138005219033168) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757368004680) (lf 8560181053094384680996) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3359083) (lf 1006706695) (lf 1006706695)) (node (lf 6936804533563976614036) (lf 116560447045686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1044926379994693640) (lf 1761367) (lf 1761367)) (node (lf 134706483601589) (lf 1153049061109858372) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954848892909928580) (lf 94569274638376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 516139) (lf 17181138952) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 108857020432396) (lf 1827019) (lf 1827019)) (lf 136905775554777)) (node (node (lf 810742502202318980) (lf 123158724870216) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12953559225) (lf 1130538757407031332) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 6789149498030877360148) (lf 1990891) (lf 1990891)) (lf 1157564759124213952)) (node (node (lf 11611234469) (lf 7379517376979811090472) (lf 11611234469) (lf 11611234469)) (node (lf 127557845983428) (lf 1130537662727225452) (lf 127557845983428) (lf 127557845983428)) (node (lf 1925227) (lf 1153040262869221412) (lf 1925227) (lf 1925227)) (lf 3506479))) (node (node (node (lf 9740205152082650513412) (lf 3277175) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855638) (lf 9298077857433082495048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1044942872669356040) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 1098997064119550032) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 819742003734659206) (lf 100067101294636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056347) (lf 137999715434510) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 747687700647411726) (lf 8389369933) (lf 8389369933)) (lf 141303956054201)) (node (node (lf 127005338443943) (lf 1753174) (lf 127005338443943) (lf 127005338443943)) (node (lf 125908377247941) (lf 138001057972280) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 9002749780780306956310) (lf 15638241445) (lf 15638241445)) (lf 3178761)) (node (node (lf 16040452267) (lf 112161460944936) (lf 16040452267) (lf 16040452267)) (node (lf 120960038027460) (lf 108856348868616) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104127590605) (lf 891803991053746214) (lf 139104127590605) (lf 139104127590605)) (lf 3408193))) (node (node (node (lf 2080497675) (lf 3441023) (lf 2080497675) (lf 2080497675)) (node (lf 9076626847213796245654) (lf 138552156323916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1071975465952673800) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775538359) (lf 9076897081329353392216) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 990895282651873428) (lf 117659421818926) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 1130531059751780372) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1044936275599491086) (lf 6510338079) (lf 6510338079)) (lf 14020088513050675216444)) (node (node (lf 57727112241189) (lf 9297933718055750565916) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575462789254) (lf 1130538759554515012) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986798631) (lf 8560036937906308562980) (lf 7986798631) (lf 7986798631)) (lf 3162391)) (node (node (lf 3557187603) (lf 7527172396562072010796) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 738671705165299720) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485231) (lf 1153029269094957112) (lf 140203773485231) (lf 140203773485231)) (lf 3359055)))) (node (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025331) (lf 116560312827956) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 90165322481672) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867123) (lf 1153052358839484472) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29139004465157) (lf 94568603549726) (lf 29139004465157) (lf 29139004465157)) (node (lf 136901614297257) (lf 137999849668616) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117015867454570696) (lf 747687700647411724) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528440393817)) (node (node (lf 10773348927599370633253) (lf 139650191573046) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114325175) (lf 1130504672546062372) (lf 17114325175) (lf 17114325175)) (node (lf 17248821471) (lf 140753058463758) (lf 17248821471) (lf 17248821471)) (lf 9445881521099197104318)) (node (node (lf 11611234443) (lf 109961766567966) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 1130533263338471512) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757367775272) (lf 1153030367264423972) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 9002857884217955877012) (lf 136351656640566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003799) (lf 140748628738056) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905641205973) (lf 140750776565830) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 137999849668620) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 118753162035212) (lf 2056403) (lf 2056403)) (lf 141303956299961)) (node (node (lf 1026919682631049348) (lf 139651399532616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17248559289) (lf 1130512369261789222) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 1153022669609173012) (lf 7852597349) (lf 7852597349)) (lf 3187075)) (node (node (lf 15906349229) (lf 7379562412976084877352) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 1130538762238869612) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 9076861023945032040484) (lf 16040943819) (lf 16040943819)) (lf 3506487))) (node (node (node (lf 1006739467) (lf 3449251) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091751) (lf 9150548940839411433544) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 972886377069330440) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511255) (lf 1071984262045827152) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419851398) (lf 117659287601196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575917) (lf 138001997414414) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 90165322481678) (lf 15101305037) (lf 15101305037)) (lf 9445854497302812229816)) (node (node (lf 100617059360903) (lf 1835104) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649892996) (lf 1130534360702631992) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443547845) (lf 7305739397988488773654) (lf 16443547845) (lf 16443547845)) (lf 3293449)) (node (node (lf 11745468585) (lf 7896161319033439420456) (lf 11745468585) (lf 11745468585)) (node (lf 129757137707204) (lf 81365202747400) (lf 129757137707204) (lf 129757137707204)) (node (lf 1135037413930598604) (lf 972868784883367974) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3547567))) (node (node (node (lf 3154370575) (lf 86871887822876) (lf 3154370575) (lf 3154370575)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900403601495457864) (lf 1071984262045827080) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905775440087) (lf 1153052362060709992) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613777399822) (lf 139649654702126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091037) (lf 1130538756333289492) (lf 16980091037) (lf 16980091037)) (node (lf 1040479) (lf 108857020432398) (lf 1040479) (lf 1040479)) (lf 141304224719037)) (node (node (lf 31338833158153) (lf 109961632350236) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964805) (lf 1044943975603830854) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 7305739405685070168100) (lf 15638257863) (lf 15638257863)) (lf 3375389)) (node (node (lf 16308936883) (lf 116559775957036) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 891794094777597960) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 9002902921859335503928) (lf 131407344877742) (lf 131407344877742)) (lf 3342675))))))
set_option maxRecDepth 524288 in
private def p30462 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c78b50198d7636b280bc207052140563048670a027021406150118a42127a7ebcfd70f55403e12386ab04223d447db500d801a402e2af9009883e0d82803c197118140167fb849aa00705f42b6900180b21d843e988350b353ffe0068011084608bc05d4ffd86760aba7fdc8190f513fe636b8dac9fef14846d64ff58a7a16727f9c5830d3214dc3024ff18b3a3fbe7af882c9fdb152c7f5c41106993fa60c583b49fcf0fb466f4fe58422028a7f1c7151b59119e2b481850ce20a4430382070ca5119623284b508cd3b8e0278ee29fc30fec2314fdf8c22157c29c4fdd88260d327edc039018e001402c4fd984aa3eda7ebc7d3106a16627eac37b074a16747e9c5411b153f4600e8019194d3f3e21d89349f9b15d422083689f973eac01e8fc99066016413cc8190ebd09de13b82c504f13f1e2a986cd0b613f162a986cf0b613f0e01f805f00151e96124817b029e3de42cf476d81021e9442a876c9f83113c1bb4fbf801e003406b4fbd82f23eee0a68fb99efe01627dbc56d008a053a7dac6110d721a527d9c085048e053c0638fb18f4e090641f8778847b090415f823c9f5f038c37584f5062a1c3c43880fc9d9b013c76649ef889a0dc206fc2e305ba0b7c4f740db81be004406d4fad8cfa3c7a32bc30709ee3cf2328c08d016917a632b85310ca117962f4852f0bc9210626f83de8f5f21043d74fab8ad616727d4c6b31b593e9e2b1813e9f4b10742634fa38c22193a7d0c6111f3f157c3274f9d863609c206cc08d01b13e6e3e988349f33156c75e4f97804606bc0904f95811a02ea39ac6ef0dda1cd234bc6110ca51a4e34985350d2d3e4e2c5816e8fa30aec3ef87d090ef21dc3dec85f0f793e462c187150d213e3e348868f04de11821fec3fd0c353e363f7884790c6211a7c5c19f002939de7ba805a9c4309240a74e139c421aac3548e129c4338843578e769f1301241b44f878f3a212e41f884a9f0b07ec16c4e0d8d421a7c7064f83805e02da7c0c5870a713dfe30187568893025422484069efb015c3ccc7991ef7218c3ac4f798c0620b23fec8190ff93dde02b8f758fda21843ab4f7387420e1c5524f718a721bc430a84c69edf1e843f6814f0cc60da27b6c0230a8604927b5c3ab0b553da601783609ecf15ec2d64f6585761f5443987c89ec7124439d4867860a0cb23a7c8670e9e207428a4f618f2e3d7e43087ec9ebb09244db4f5b8a820e4c1a54f598ece1e6a7abc1b905b13d561068543004e048a7a9c541072e16727a8c2910f4221843e04f4f8c921c1a7a6c08d016d3d2e28683250e3d3cf679e85149e93138c1a883d69e8f1bbc284868d0e393d16071831100fe03fa783c3051e0d3d0e32286330a713d0617685cd0df13cfe28b8f3d86623cee40f88210fb53ce618c871e9e6f11143a8c7510f1d3cd60708515082a03c2384c4e90e113cce37687070e1218442ac8538817302e400780bc9e6300bc1ae474380161d0c3a04f29809a3ca2797c6ef0ce61c7425a861a9e5b145c3888f2b8f0e206a794c45d0b120de2793c3230e413c96130818d02d93c8e2a181209e430624130816c9e3f0c7c38d4f1d8d961ce278dc44d06ed3c662c0816c9e2f16040c5816a9e2b10241b04f138ce2149c2ce4f118aa616b2787c4e307b53c3632186e09e1707ec1394f09805e02ea783c2e306613c160178f03885202ea407cef10f851d1e3a3880f08fd3c0604680dc8e431bbc39047c5907e1f1277fc3fb098d3bf61d38eea9df7156c1e98362901b0024000880c9df3218c3b8474b8e96213277bcef1105d3bd62b1803106bd3bce40c87e8901b028c406847e9de3218c3cc4eef886e11fa776c20705553bae2bf837481d7062c0b6406181d60182774c1d903aa0b62773c83f101d1e2e11185610c261952057c0af0f153b96377816f0b0e162c3904ee38b1a0dd2770c58b02d9024e04980d69dbf023406b40af90e6206a054c0af0152005276ec5370c9d3b6e271842c9db316341bc4ed78b1a05ba76ac3fb08651d9e42a87668fef21cc3fb4773907e1dca41dc85510753b4e26f83d6901b20343b84ed18dda1c22767c8630fc53b362c6816c9d9720ec42a87e49d931e0440e48079d1a20723a8c75110091efe40388210f7d3b1e3f488190f3d3b163f1880d90c62032761c7bb10be1e0a38dc6ef0e353b063f18863105d3afe31282e90ded3af62de85e090d71eec42f886a8b6b14b434845b38b6614b42da4ebb8a6a14dc2fd4eb98a5a14bc2fd4333866621b275bc5830d213ad63c388649d673a34755c2e71d553ac631289049d5f09ec16681dc9d5b1bb417e85dd0e153a563748e949d571ba426d86250ded3a5e1818e969d531f5c3c0c8690f013a9e74c832c8f7321a43dc4ea588e20fdc20d413182620702751c0990c3a10ba750c04d06e93a7e0fd8e9d833a0bd416c4e9b81c2136c0784e999d1a1f5a74bc1f504ad3a5626d86f69d27157c1b04e918f2e180e43087a08c0318042998602904b21f43eec32d0eab1d543ee473f8e7e2094295487983a621e43dac8410f691ec643987b09d1f0fec2174e8d90d2219a745c7d51d1321cc3c5487190f61e4e41087928f0f21cc438475386620cd643888730fa90cce3a9878685670cd415983329d0f038426882e101e1146e07184f7060e03f228cc3bd07a9128e28d84a30a31) (ReplayFast.packedGroup 6 0x15ec2be8da70b7236ac2bc803d208e368480e87ef0fda218c43088270eae14ac02a8609003e006c6d48d8b1a5e41a6214822f0ca5411e6d58579007a40bc02a87590ec2218c3e988270fea14ac1b4865b12c53fde0b88f251ae615e47fb8da11ffa090c01e8feb1aa609946d5901d0fda21843ab8055003e362c2aa85ac9fd700f421d8feb06d13fde6d2902f1e4a35cc2bc803d00aa1d643b0875f0eae218c3e9881910c2209c3f187410fea1ea43bb83691ffa090c0a881c31fee354c1328dab0b5a14bc2a985ff1b52369c30485b90a553fde21b80c3010a34bc81e849d0756407c6c54f25807a1604792816d1aa6090c1318dab1f9a11047f5c7ed0fe2218441f87570ef2001602a8005018d3bbe6c985b782f2411c6b940eb9b463fdc2db80eb1dde3da68268d809ddf03ac34d901b1b42154402e87590ec21d7c43187d310321f8c40887a920d235cc01d8eef1b521ad437e8daa9ddf15fc77783a71b16007c7f54eef86ee3bbc2048f68a0d3406c6d080eb00ba1d6443187e30afe15440c585af074e362c00f8dad069a10443638da8a0a716f46d340eb81d640ee6c086978afe154482f40eb8d2e36ac02e875f10321ea40758d731c4300ec37ec5771c4103ae80d8da100ba1a5c6d586a70afe03ac37e50358b7a178a02ec05b0002017237ec7590ebe218c40c87e30f8e0a44103857f0aa216ac1d38d8b003e3fb41a68da9081236b437d85e88d2f406c6d0857f0dfa35cc01d805b0eb21d7c43188190fc61f1c34b8d8120b240ea34bd053206a15fc2a88291040e1a5c6c59065874e16aa37ec57f0dfa36040c6906384c605b237ed01b1b421bf4000803900ba354c3ac845d04de218c3f190488dfb406c6d0857f0aa2016c3ac876110c61f4c3f18811206a1bf4824843708fe10242d583a71b16007c7f68da920bb416c6d646fd9b42016c3af88190f8e1d6443187e304860a4410386fd0d2e362a81ac57f0aa21ab46d68da920b616ac20483a71b1617c600f834c8b6f3fdc6d18d93007a418c6b985790b6e17c473b857d00b61d7c40c87a9029a070c82286698b7a17fa2f8c03d205e1b0436c80571b5636043af824910321ea481b45b79b263f442bc803d00ae1d643b0875f10c61f4c40c88270fea1ea41b49037029a070c82e8dab0cd214ac2db85f1206941762bc814d03864172831cda320ca418a833c441118d41966c9803d207e368402d87610fa61fd480e90549fd3016c3b087d30fea41940b68fe90b55419680e8dab0b0215441378d5308760da42b88da70b7a3d9c0a985fea0c7368c7fb90618b02154481c505f832a16b282ec57d204e14dc303852b0be217fc6d340eb848603aa82dc6110df61932811c69504de354a7fbcda320463fda82cc01f069a3fb420986971b5208bc69750578aee415680c8daaa0a7090c123904920a311746a9504f829e05242b981c31b4e1c54300504d8daa36b2811d0231b493da620884151b163da4697504b834a0b62824c57f06ee1a541d386111b1640c46d450238afe408c81dcd8b074e0dd2811c01f204601747bdcf7b0fc540c600f8feca047007c80fc34b079e329a37ec3a712751a5e00f834d1fda10246d485530d2d109e21386fd0c99406e2bf83a906e93fde6d28da31b2600f480d902f00ae1d843af87d310321fd43d49023048640dc6b98ff71b02098c1308dab1f9a354a7fbcda3007a40bc02b875f10321ea48118243206e35cc2c090310d361d843e987f5203e354c7e68dab1fee15c46d38dad0e2a18040a98eb90b593fde01e8da3205e015c3b087d30fea40c434d875910c61f8c1b484371fee126c24f8409075640ea823cf17208b3f9c6d3502d805e40b280fc03d205e015c3af88190f52408c12190371ae640c434d901f1b561a846d485532087160481cc18b0b5940de2bc814ea04740c434d803d205e015c3b087d30fea40e46a98fcd1b5640dc81150398eb2218c413875710c240e2820c5811e49408e8118d72a07340e46d585751ede40dc6b950398d3615f480f84511ae61a4c34a85790c0e14ac2dc8fe31b4d40c68188d73207240fe3698daca07b1024210903b869a362a81cc18b1199030e061800b00ee337a81bc58101d5407e2c0901ea06300f48178057206240da817c017003e006c81750379b5615e43ac87610ebe218c3e98819104e1fd43d48369029e053433481c30a5616dc2dc90359b4e40ce2bd85fea06315e401e86c100b61d7c811881904861ea40a7502f9a5e362c2108555205b0eac1b0502b848e40960a790250f41408e2be9022a0531a6c01e86a70d5a016c6d68dab1b521d843af857d0aa618443e988190fea1ea48138d73205209bc6a9843b06d215c46d387150b5a054c30050298d2a3e4421b8da70ae20da2813c579029e0da412184370d29408e2bc87590ec21d7c43187d31032209c3fa87a906d2053421b81c320461a5273bcd931b4200f46d58e7720394096430875700b5406e6c9901b1ae615e46d0803d00b61d643b0875f10c61f4c40c87410fea1ea41b4814f086e10ec1218d531b2600f46538fd119be017c005808301b9408e29b86070bfe14ac2dc8da6a04310ec23288c6a037364c01e8da100b61d843e987f5203a36ac2c0901b1aa6407e13780eaa03b15d421c8368a037364c01e8da100b61d843e987f508760da42b88da71e2f)) (q (ReplayFast.packedGroup 6 0x337c0bc8fc70d8236ac7dc86fc9f8f40bc2bc81791f7a01640e181cd0ec21d7c6d387d3103215ec3fa87a906d21bf481b84371b56090c3bbc5ff0a6e1a520aad02f1b0200d46a990751ae6055434d86c10d9a36ac6d485750882092c7e6860910b1055666f8d53006a00340088155205e01543ac88630fc61d941f68da70eee02dc0768ca700be01ac03681a907823f1c1d58d8b079e36942a890349f8f044c2504777950a40f20aad02f006a0154697808519be16046c080350eb21d843ab88630fa621843f187410ee21fd43bb8fcd1b5605541d58d8b018a10dc83b8409069a028c108853b0a8e36a46d2861107da414c29c40c58eae21843bb875910c61d04062807700150556697808519be160401a906b00163f1c308815902aa1a54478843700ea031283ec5370bfd41de69790771b5241ee2a5907988320d3283bc5530c22194c326869503f60be411b507582f201647bf90729fd7092c7f54ff78aaa154c6c58ff71b5141ce123903680b7016c60f4f258dfa18243388f250f5510d63418276886310c42568434a04b01248125071810a104c836c0c708fe1df43e98810a0d734bc6c08da9047a084448250658d06119282fc52f0bfd417625e84b708bd414682d8da4a09321843bb50478a4a410e123814e90b31fcc42c8670950b10842118a851b1540ee13282aea073089c10e82d8a04b407478d86fca047092412390511b55406e2dc85ce9ffb16b42d98555075d3fee21b86929fd302140634f6f840e089c1148d2f1b52106404280a29ed706542d94f698afe0ea47e04f6384aa3f3481b8f1b9ff61fca777c03d00b139de3f188630c2b1d6402c45b78aaa4192075c57d07523c6a02dcda301d6016c30a8e770b6e369273bc61500b615146d486cd0d9e36846c090431ddd185602d81710a7641b473b8dab00b618546b981791b0200ec0b885251b263da482385350af6369c7fe817102f236047b485b30a760eac6c5854b1b5236b419e8f629ed336ac01d853b0a4a36942a38d8b0b5a15ec6d38ffd075616ca73bc05b02e214ec3f4461580b605c429d826d8b0216b202dc52500b609b46d586151ae63da401d82492049185602d86151b26160429d818b0b5e0e9c6d68d8b0d8e2a162a58da894fb0f44263461584da36ac30a8da101861a5e7ba805c8c2b40fc02d426da032016a12ec6730a71030e01e901c80b7149412e80c30c2a36ac1368d730076016c3af88190f52053c124903a8c2b149412e80c3203636841368d730076016c3ac875f10c620643f187a9029e090c34b90491b0211748158d5284db030c2bf861484d309a413682d8818714946c9803d018616042be8d731b5639dc81780570ebe1d5c40c88610f523dbc81b82491b0206544f340c39b26030c73b8dab007a14ec81780570ebe20643d486151ae640dc1248a7c8c2b14ec81c428f840e0ca414740c39b26097429d80c31ed6185453ed05f1b0118566b980c31b4200f412e853b0a4a40a402e87610ebe408c3e988190a6e184430a87f50f5236a41b490370a9610dc1218d8b0d2616b46d08b29164e07ac2d585e306a20f4c1e88a7d098e11b42838a849ed736846c9803d1fd1030e01e825d0a76149481780570eb21d843af875710c61f4c40c88610e821fd43d4877706d210dc0618d73204e18447b540c3a05e14ec0618f6b9b52152c7b58d8a818714ec3088695048609bc6a980c3010a34bc211905c84bb36942a38d8b1dfa36942a38d8b0a4a364c01e825d0b0215f46b98dab1cee40bc1d580570eae21847b7893a84bb00f46d285471b1615146d4852504ba368402e87610fa61fd480e8dab0c22408e29287610ebe1f4c40c87f50f520da481384370876408c6b9425d807a40bc1d5841f00ae1d843e987f506d210dc24e40eb9b460974075484d874e16ba12ec84d04ba16de2db8f689fef00e48354feb8aea3faa2dbc55102e205e46b985810b5e337c01b903f1b4216dc6c983a71fee362a12ec84d0aa205c412e906d8afe16b2792c7d310b509764268f251b5605c46c9803d0aea411c29985810af635cc6d381791b0209747fecda1203a1fcc40c87a91ffa090c0a89059839a337a12ec17102f236047fe85b30756362c8178dab0aea00f42a88b29164e090c82c81c3063605443d187ab10c61f4c3f187f506963f341e08d530bc609740df8f56a0b341646d6482790c6209c29548599032216282ccb29164e0cf40f882b1037e06e40fd82d9063e148439c4f638df63d8c32650478aa205c42d64f258aa205c43f4c57d0b591d2e3a587e890a32184428484d9e4a213481f8da12087337c01b8ff71dfa362a7fbc01f00aa1d6443187e31fda36a43638dac909b3c942bf8da502e23fdc6d085b11b16007c8238dab208635cc01d81791b0241642d685531b521a7c30484111fda1fa440c884d0c56081c15650599b5615dc6d082430b5a14bc2a98da90d3e18247f687e9103220a43d488590a56054433785b903861c342fe8da6a0873fdc8218da0a08f05c42d88d8b003e36848368d73007605e46c0904720b141be3ac8054a0db15fc0b8906d02d916c62bf83a70aaa16c2821ccdf006e410a836cda104de354c01c9043a08615542a98d8b1b5241ae00f8fed208f3dec02a4ff7a0363c966c98f250b6e3da2792cd931b4a05c47778d811e4a35cc7fb85350a5a) (ReplayFast.packedGroup 6 0x419c8458d73009e163440a83771b5615a47ea508b8ada410a40ac8150d2d419e3af88190f521d843e98835000a1a946d58589211a428c1218da71f6e159c6b9804f06ee0e946c590458a82166a7f1d0811a5d1a5e6c98697086e42727e9c0050ad61d843e9908a8d2f1a5c6c9909b183d1a5e34b8dab000a164434d869d1b5a36a4290849f0936107c1d846979b261a5c3628fd304ca1a4c7f190449fcb076c8484fd39b261a5c7e98d731aa6419c34b86c5183e00f402c801f00363f946c550678d2e1b1460f803d000a15ac3af88190f523edc0a6824320b31a4c7f190591b4d3f4e3628b29164e062476cc2630b161a540b486171dd20cdc15746978d2e35cc6c08c1f007a3f4c3af8ed9103236ac3d486fc9fa7426460f4ed9800a15ac3b087d3106a167c002869b0d5636a476c859b083e3f4a34bc0050ad6307c01e9067086e1a5a833cd81183e00148338d53212a36ac352909ba13600142b5908b906a167a833d08b214a419c6d550a59b02307c85287d30ec20172852c58b000a15ac41a908f19be0fb46d390a31fea19a46d250a3800a1a6c3558da91b5a1844850c7150d1d422e60f803d000a15ac8458437213f0da43f688610eae426284ec0050ad6307c01e86978d2e0da2849c8610eae0172845c0050b22065c6c08c1f2116424c84dc7d30ec2426601e90979fa2016284ad08f2121424e002856b106a423c8488dab0d4a167a848c04b04de3e4a845cc1f21160172847c1db20894236002869b0d561a543088da8a117307c6c08d53000a16440cb803d0ec21d7c3e988190fea20d43e38fcd1b56162c8458fab0a7614fc2a08da91b161adc308841f0d2a194c80bc243202d422e0028591032e307c01e8d530ec21f4c3fa8fcd1b56162c6c0869b0d5636a46d686110d1e1c548224f13906a216c7895087800a0e8c76690510486421c6a990898fa61d843be8fdaa10f216c41a80050486098c6d585690d463c4a0aac039210205547f450858a7e1aa47d54f059ea616746c5853f1b5208bc78250839d9a098c6d5843d118d420600d8058902b162440a507f88760da283bc04d06ed41d600288c10736362c210802f06c214b41b8506b809a0dca834c005009e40346b9900f1b5120560278378900b201442f8814a0c7001434e8da91b5a08bc19f82b0a0af0e941ba5053807600e46b98d5320a3098476650358846148424d50298c22157c8344fe59fca34ba802c58b20c53f9621090049f3716f438a85fa9db300142cf859b0d5614ec29e8da920a236b2750c04f1db1368e7cd8760800b3f94002837b1b4615fc7508c1f2052368c82986c31b5640d412a8577008a1b3c6d486090d361b646d0843d0ce2215c41f87a7029e05c47f2857f000a0dec1cc8d8b0aaa16ba82acf7f00a5414e6d1800506f6414c2d94f69809a3da2829cda3032a40a2750cea11aa540fe026845d06ed40d66d18fe50afe00141bd902fa05635ca7d9c0451f6540b6271842ea05340b46b98d811fca00141bd8da3183e00ec0bc9035205e00340268d53048e40a46d58577207e368421e83991e4a3ecc6c58da91a5e1554827c42906c140a6817800d206a307c6d18fe50afe00141bd8b29164e1b046d083991b1615541b0835f09c640a422984590cea131c826c3bd0a7140a67f28da3000a0dec814503d86f60dd281ad02d1ae6360460f8fe51b4640bc0268d53048e40d42a98da9207a36ac13b86a1123540f60028da30aaa362c1cc8da11fca15fc1bd89eea06b3f946d1857f000a0dec2d54f2582f200ec2bb86a11e4940be7f2800506f63bac6d1502d9b463f942bf800506f640ae02783749e5b13d4796485388ee25422b7c56f0b7219c441388529fef08443508f509073218c41c4fe59b2600147fb8fe5207e368a80fc54b083218aa7a8c17904923d4437e4ff79b420e3460f4fe5983e364c002837b1b460e0c6c5855519be16ac2bd8fb8909f107c24e47758aaa1dd23e4c7ab0c561f4c4274775884240b22dbc8730f920aea0aac779107e1d7202dc24b083e016c6d487750c121a843e9885b0ce1016e2048421083e34bc6d480851fc900166d1805b006a0554027804d1ae6354c60f85b71fee1a6c36c86c30d9e36846d58da904aa15dc21e86090ce2215c42d883f0fa61d743be80049fef16dc60f804d1aa615fc80f8da1032a3fdc2d6501f87523daa2dbc04f1ae6307c0268d53006a36042db9057203d40a62bf8370a04f16a429c501f848e05e42bf814f0f421e9c430883f0eae1de402c8fdb003e10dc6c583a706e116de6b98d8102f2354c1238feb0aee36ac2db8d8b003e01643af88190f52413c6d645b78afe16da7f5c179205505566d1805b02aa41347f54ffd882a11fa7f5cda300b6337c60f8155006a3fac0ca8ffd0fda21843ab8c1f20333f4402a4ffd9b42364c80e8dab0afa3ff27f5cd93205e0154817875910c61f8c1f68da70af606542d6853b0aaa15446c5901f1b493f1e308868e818b006c04280c500a905566c08d93183e05546d08fc71ae605e48128dab2032360460f81551b4235cc0bc90251b5615f401a902900ba23343b0875f03ca1f4c40c8cdf11f61fd43d481cd204e41f46d34fc79b02307c6c981550096354c7e38d931b42307c7f590549f8f364c60f81550b02062c7fe4fb987da369a0aacd81006a40bc0aa804b1ae6))) (q (q (ReplayFast.packedGroup 6 0x1d7c40c87a91fb236ac35c90288cdb307c34b8da104ca05bc40587011ae60554002856d086e42043b087d3102220d442d8ffd090216746d4850f0a4e1d046a9845d1b5619b43868dad067a3c723a0cc1f2102329c3ac88630e82006c0428fc319bd055621b80050d361a8c3548dab1b5236b422e8d5302aa34bc8148d8b0a82007c8014701901605bc13284370d2e368460f8189210d05563088005003642040aa80850eb21d8412188630fa63e443f18771106a369c2b384531b161c046d2853d0b351c062af905b0df610247d082070145114e2a08fdc83c7007c02c416f983e3f946c0880b0d2e368460f80050d5e09940f1816f08aa117422d8dab0ad23f54134cd8b04d20ce641988190ebe425a134c02f000a2ca4593859d1fea14ec29f8da51b5210a41b18efb14f905be6c0880b000a1a5c6d086af04ca307c2c88d531f5236ac0b7836d009e35cc0cb9023139a1a0c4db416f84ca001434b8da11b021abc4058c1f1aa63ea46d5858908a611640f18b29164e19bc40a85670ada369c6b981db02de1a0c34685fd0b8216fc13484c71b5a0ce43808732902b00147ea88151b1519be7f18c1e83c7360440586971b42307c00286af04ca10dc69790810ec21d7c3e98819102220d442d87a91ffa12046d4850f1e0a117422d804d1b5615a437e8a850b3a3fd46b982430a4e3694766858d02de19bc0f18f271b5a1bec39b4f0584ca10dc34b8da1183e36040028d2f21021d7c40c87a91016354c7d4908b02aa36ac6b982431d9a013c0f28f929017307c0028265086e364c2b5803d213d099634b8da1183e00144058f151f4a09946d585691f6a02347f3804d1fa63c046b982430076053c3d587d3106a3c127f3cfb5000a09946d585691f4a3c5440586971b42307c2c88d93076a00f480e84390fe6297c4e48819053e20cc7808f530b3a42140068d8b0a76413c6d44fb584ca36ac7d2880b0d2e368460f8d2f1f6a364c7e98d7300763e9460f86971b4209946d58d2f1f6a364c02680050ad23c5440590811faa1d846c587d3106a16747fa853b0a7e36946d4837906e614d42998dad0df61b2c2ef83510c993f4e0c490509f6b00f480e8f75210109967d28f151016307c1328fb51a5e3c0401a804d1b263f4c84b4fb590163e941328f15183e00147f38d930b1201347da8f211b5235cc29f856d007616746d190809fcf00f47e990809f4b354c4058fe71ae63c5460f86971b4200e47d29096a02f3aa4195500b876a3f3a7d2c0050ada1d843af87d3103220d43d4859d1fb214fc6d58fa51b513f9e34b8da1101600142c881892106364c1da843b13913c5640586971b42307c002869b0d461aa46d58da91b5a184478a8d5304ca3ed47c885891b4e3f9c6c94f15800a1a8c6d586a91b523c546b9803b0d363e9484080591a5e007c8148d8a9f4b001478a8d730ada1d843af87d310321fd43d48fb704863ed42c4907f1b253c562c582631f69202e34b8da1183e00146c086af10163e946b9856d00763c5480b8dab0b12402a80bcc1f00761bf43d0d0930f41402e0028da11faa362c40a8fe390663f7e40c875f00b93f5600f8fc91ea53c5660f8fa51ae600ec002856d10161a5c6d08d810d5e34bc840875f10321ea437e8dab0b123c52337c1db0b7a05bc2fe82430e1a19ba7d4c43d1fa93e96750880a9e2b1d7c40c87c70ec21f4c41a80050b3a3fd429d853f1b4a36a43088dad0d661bec34a90170c9d3c4e2128fa4902b00bc002859d1fea14ec29f8da51b5218442148fdf06c617447d4864c90171a5c6d08c1f1b0200142c88d93076a20546a9880b1b563c4c803480b807a00142b586af203a10e43f987ed103221844198757101616747a9805908fe14ec6c580171e293c4e84a8d92902b364c34b8da10876427234bcc1f000a1a5c40a8437089a113c6d58d531faa36047f18f132013090c12a8d7303123b327f1c005183e205421b8697089a36ac2278d531faa36045948b270d361a746d68da91fc635cc7ec82550f421e9c430883f0eae1de47ed4fe3867a013c2c681891d9a05ac12d8ee904520ac27eac6a504963c4e8448a858ad23c4a40ac697183e2054542803b20a606246b94a85902a1a5c60f800520b2354c8049035201636ac2b48fe3009a0014780824304c235cc0a787ab0fa620d42ce8fd50a7e2a146d486d1093940d68048c1f000a1a6c8058dab0d3a36b46d490351fc5402e804869720b2354c0268815183e09947808fe2a0131a5c82c8d53009a205460f80050eb21d843af909110c61f4c40c8d730fc620d43d4856d029e090c78080dd1a5e003c00d90791b56402c2ce8fd50a7614fc2a08da92012362a805c0050d3a36a48468d8b074a402a846d045000941e60268f011a5e00142c4903f1f6a0e946d48d8b0a7e41e2427c6d1109d41668468815000a1d7c40c87a9212235cc2b68fd9029a3edc6d582430d8a4162848c7610fa620d440a8697000a013c2c6818906ee3b341d282631b1636ac2a085690b3520566c08815211b017460f4815983e20547f2c03719bd205634b80050ec21d7c3e98819106a1ea440a804d1fca36ac2b486a50dfa3f546b990678b1a0dda7f2c0050b1240fc8338fd50ace15b46d38fe51ae5419e002908d2146090c1378da71ae6159c0a748158ebe20643d487610fa620d434b80051aa6) (ReplayFast.packedGroup 6 0x2f2421c03b1ea120fe1c68fce906f0e2c842482b80763fda414c045208d20860248f62903f012483948198d3a383240bc6e91e81204e3768f4e81e3038407840fb81c603ea07fc0e301fd03ce07080f28fff09fc74b40fd81c603f2389c6eb0e251c3e375870e8fbf1ba475f46f78dd21bda37cc6e90df11c4637587108f2b1f7c3ca47898fbe1e223e9c821103d1d363e9874c8ec31f4c3b0474990321d223f9c8190fe51da640c87688117217c04547bb90be1eea3a2c8690e89183e439860e8b7721cc2dd47cb90e61f2a3fdc83f10ad1f3e42a87fa8ecb218c3b2473d90c21cf2307c8430c1d16ee41b85ba8a5720ac29547cd905214aa254c81709511f2e40984a887f31ffc1fc42bb8f9e0aea3b7c7cd05751d163e582ba81171dbc045400b8e8a002a39ec73d00151d263a4800a8e9b1d3400548358a6e178240ac58506e12046024903681870e3406143fd8de20ff2405c5491f2d1c263768708900b14047a2480183023d523f6c6ef1e711f8e0258f20812f03a404b461b8de2186a38cc6ef0e311c76377871c8e3f1bbc38f40f781ca03da2e1c6f30b851c1e37687068e0b1bb438247038dda1c0a082c0e702091c2e376870a8f8f0bbc74a405b8096016a3d5c589207d1df602590408ef70c7c7a347798dde3d2a3b8c04f1dad1d7e2748eac8e830b34163827282ab0e5c0aa47018e7218ec39b46ff8ada02d40a746979fda3b14241466f808a3fa47d88fb688a70e5c229466d8d3a405227cc58506e9115618d8e9e882f1f4c3d5437782f6422a19cc5832141089e7bc859a843b1424793415580523d4c760845281eb05ec80740c580521e8c3d588630fa61f8c3fa834b069a0da420b840d09f20eec2548805088902f60bd86a50dfa02d67bc859c80b709bc7704005800a307c02d8171030a360405a803d20a6364a05ac005183e016c0be8d73030a36040b8859116522c9c0629051009e16347668d53200a0ddc1218dab02aa36841d1843d0d46087469780b5005e0edc1ba40b5844e03d405e80b50812020c836421d80b605c460f8005030a36040be8d73018a013c8028dab02aa368435190511aa610f41d1858d0ad23b341218b2716520ddc7f490710efa362c3e9881110b63ff423f86711b521024303855f0452195437f8dac82ab001460f805b02fa35cc0b880c5009e16340c28d81164e2ca41bb833702aa089c7fc82b082ab001460f805b02fa35cc062804f0b1a34bc81e8c1f000a016c0be8d73018a013c2c6821d10c6055482b8d8a843b006c8374155800a150460f801b00b606146c08b27165205c40be8d73009e16341bb833720a2354c3f18771069a3dbc20c82b10da236a2062c0051b2615ac60f838f018a10dc1b487ed10c21d5c80c40c5800a307c6c9805b02fa35cc0c28d8102e20314130804b211e059a062c005183e364c1c785911aa611540028d53018a34bc60f805b030a360419c8fff1b5200446c9817d1ae605c45948b2702aa1084784821d044e3ba42338dab08821a747fc895888cf098c22dc58b02d1055660f80051aa6364c1c78591076224d40aa84411b550ce66a98005183e364c1c78591067211568058da086ef05b40b5825b1dd102f611380f501790ce660f800500b606146c080c51a5e364c1c7817102fa35cc8028dab1f9a1fc441f87790882164449a83b1084200bc19c81670486031c04180bb0536418c4ac43399b26001460f805b02fa423c6b940c5800a307c6c9805b02fa35cc0c28d8102e2337c0628dab04c6162c0b481db1f7103160028c1f19be0e3c22080c482ab001460f805b02fa35cc0c28d8102e22ca459386c51db1016e60f800502aa0dec1c783a31b26368402d8035007600e46b98d530b1a3f0202dcc1f000a05541cd8d8b074636841c78d9306f6016c19c8421005e0d8429d852d0abe36a41b88437089a113c6d58d530ad2402434e86090ce2215c41f88310b310ce602d8c1f000a05541d18da1071e364c1bd8339089e36b436b90108673307c697801b00b600140aa83a31b420e3c6c9837b1aa6021419c8437089a36ac80480c70ef220fc3d38fb71dc635ca19cc005183e05541d18da1071e364c1bd816f1b560ce40278d7320aa3f6219cc005183e05541c78d9306f60dca0b7c58913dd016e60f800502aa0e6c6c583a31b420e3c6c9837b00b6108401783610a5a05bc6a98269889e41da0b7cc1f000a05541cd8d8b0746368402d842106f600bc1b0855f1b5214b41c78d931b0205bc21b844d1b56092c792902e82df307c00281550736362c1d18da100b610841bd802f06c214b41c78d930b220ddc027819720e9016e0aa837b183e00141c78d930746368402d844f20d5016e6c08c1f1a5e006c0aa837b000a0e6c6c5838f1b260e8c6d0816f1aa602141348437089a36ac2b4824b00b6031c3be877b0fa6206442d87c70ce218246d4855f1b5a1b24233426982aa0dec0028c1f071e364c6c08d2f0736362c1d18da11aa641a42c883770b1216346d58277032e092c45e4265903a21a4400416f800a1aac3528da91b564034226858906ed055660f87011ae600ec00287011ae615b4405816f04ca1a5c6d08c1f02aa19b4697866f1aa6115422d8269000a0ce47a9466f8cda34bc60f86971b4209940b7880b0e0235cc0aa80050ada3f546c5866f0b3a14fc6d48fd100b2)) (q (ReplayFast.packedGroup 6 0x14c3ac8ecf164e331a126c7572092180c3ac8247010a0524430901281131aac3578e831ce2107c1d2836080d732146a6801b066e37cc03c8e1b02f2348401b80530eb21d945dc8bbd0352331c02f806f00d61d0c1e283cb01de02243e883e50951064e3ea833080f335340c98e7d066e37cc03c8e71190a0e8c1ef801b0eb23b3c2298e3905523a1419e81931cfa0cdc6f98d21190a00dc03c8e7107460f7c00d87591d9e114c71c8279106615b40be859d0d361aa4741855f049a3ffc6df424d8ada1d5c301814f04861d6477882139dda048a03cc46b032639f419b8df30ada32140be827d0036348401b8e810bd62ef47f480570eb21d5c13c8ecf1df23bc430188331d76053c0e281c9048601e47278e650752021412683c31c720e9410982a98a76150c29f8dbf1ffe3a0a109c27d0b3a1a6c742833d0426103410382150552063c6df440d990a006c09180a31b7e10241f5c5631ff1084e2358c8500362ee45de8e830d62157c20f885d06c216dc0188dbf0426048a1e1c541069a0d2c2ce8419081a0f0c358885d0b76183c39f43a99a42064c73e8c85003600dc19b8df302fa3fa402b87570c063aec13e856d08d6053c0e480791c9e3a042c28d6b009a113c1bc4079803600dc02b87571ebe1d641b483eb00f21d0c0428089010e095c3df844483270cdc6f98c85032636fc0ba801b1a4200dc02981950b621d647678d21088e3e3c73886d9075216ca7c7cc8500363e3c29d855520213e3e740857b1ece16bc36783a71d063fb471c41939d02155c0c98f8ea0233f7471c500f805a3f3a7c7cf8f1ecd3e5e642801f0812108c7cb834ca01740142d58e84a00b0e9c1f18e4e9f6b00b42b0823502793d8e1f8895e9b4f0e946d343638ac600c41b14f178ad60e3c00e8bbb8a8640020d3c1a705b10cde5dd8336977f17040d34bbb9d02076c2c3905f1d02076c2c3817102d600340b48c85177e2eec78b8e7d030a060c70d8dbf04be096c7b14f1782e232147408bbf17763d9c7c78e1b02fe36fc09d813d037606dc0fd82d9063e180219bce8103b6161c69083371cfa3c5c0c5800d009e012c0b48e4f1ad63ed4802875d0f8a40247b3869b0bfe18042e0831f2016386c36c90211ce1402e121827d04ea0a4c15f81fb065204f40e081f0a013417c7404fb5990a0dec1c18fb50b5d0cde74085871a42321419b900506f60e3c8158e4ea00b32148018cc688ff007402c43379d02076c2c38d21066e36fc0c3816b009e111e727842787c6399219bc7591de23a040ed8587190a00742a18123040e0cdc70d8fbd10023a0c6a690051c9e013c81e8e8103b632142c38543003a1d647788123040e0cdc70d8fbd1d0620046a690051c9e1dc4027875d1dce3a041bc83750bfe180421b85370a5e16fc3bd8427088e39c423f84090ca61c8c32a44478846123c3294427977e2eec34d86af084e111c738500584f220cc7408c85071e3eac34d86af1ce217fc21185370a5e194a19bc7591de2321400e8f2303523a040ed8587177e2eec0c4816904be096c2ff81f10b820cdc16c5003803200dc02b4fff80623ff60c7822d02793fe601883609fef00642b390009fd33214225c3a11cc9111e2258447098d3f9e0e68eba9fcb00bc6c04efd9dfa38e27eac55506bd3f3e0c985571f9708ac09e4fc7809e3bf27dec20f1f7916ae2a986c70b553f0e0268eea9f83153c1a54fa98ae600647d44fbd8a9a048a697c54f1a5d170e1de85c29f7715fc2d74fb983f609d2407c80f05213ede12389b69f6b155471c4fb18ae600ec7d4c1cd1f753e867bf814c9f2f0e647384e819f2e3a022d8cc851f5239c436c85b11f42393a7d4cc85073e39922d8cc850b623e9671c83951cc93e861c48e649f2f34841f38e649f230f24732435f874e0d7a7c7c6d51d093dbe2c6816a9ec704f409d8225036e0b627aac24711793d461e488c29e9f01148214f4b80560e040918ef71f553d1e0fd831b04e93d1625584629e8314b41ba4f398aae04ea79ac54f02423b1c1a64f258ac604f23f8c56302751d1e3a387f09e43048c6df4ebb8ada05f40a643df807605f484043d987b212bc1ef4d5980523aea6aacd5508763562653cca7164d3c7618e82749e37081c05c4f15808e41fa782c62d0a713bee10183fc9aa3069429c45a18b423542770c9631db311d44ab4e9f87823a7a76bc50f022d3b162a885ac9d7f0f1c7ad4d278826349a75dc41306913abe18f82d89d2b407421c8e949d5b3aec34c4e9f88120d8a74bc53d0b2d3a563f88ee7090138362c2837886ef01141bb4db588da231a6d6c24b087a245a6d5c5410d5e1bfa3fec7fd0b3d025e05580969b5314fc355859c964f00945934da788420d826d2c6d30b6535662208db49aab355421c8d589b4315f435a8fc69b3b138c6c9c42d1b1712f41eb45a1887610f46ce459f8b4214942cf4d8188523a4a3d2c6a50f4935ce286810480c30efc0304b2396462c942634d5386363aba697c3c90695337e3668432994f3b048224c1f88ea24d23fec7fd10652ca678d8810964f0f247ad4a858b521b04366861b0a7129f61f189ef87c23392431c8631b2a0e1c6d7487383b6161c0b547738ee6002a434c6bb0c35218e1ce83851b2d218603a874290bf134479a485b8b163e3a3d2c56d0f49215e01d8fbc90ab0e3c7e540bd8ada) (ReplayFast.packedGroup 6 0x36e40be8d789c9f158409f4e398cf6386e284871c9be7141c3948dbf86461c7a6d1c32d1b030cd438748798bea21e43894d6b899e1f7a6adc2f31da1353618a85030e2132ce2ae813a8b6302642d841d39966074a690c55d0271331e33e871c99671e4c3db4cab8ac2157438543e589ea0f92642c1990369302e17f8ed0902f135c40b4bdd8e5a2efe31e8706977b057c7ce47498e921f322ddc4fb0b752ee6184870e90ef0ba431486f690db138417e85070e4a0c7c768871d0e3e174c3b7486b83f608ea430c63b0f65217625b83da909b156c1b0480f9d4e1bda401c659017e09da3f3c32d0fa33a6437c47bf885e12f41ed47b385fa1cb427087068f1f21dc387444585d2111437b47898f7a1e3a0b4c58702d11dbe2c18f328d631e1c388460f8f12200a2ddc65f0e1d16c630e823a895321b43e985128907160c756445388ea128a225c58906e1111e2fa8710888b21ac10c442789a6188c37b44258c461f1a206ceb50ded102e335870e87cb198438743cb9d720f162bd85ae878716040b443a98ac204e21afc4230bd104de0168136867702fc32c8274866f2f74655817f19650ab62ab8138855301fc4d54295852a0aa4024804718150aa614a8c31008a303a14ac039007600f46ad424d80760e342bc80591eea0da2105c41309063b9c01487e71fb907262aa884c838b3ef4107880e829300ac7de8ec71fd904062bc814c81df2efc16c40d79fbe1e7a052c56d00763aec0a781f506160292062c30b033202963a287b303a5022e283871c8113007c73b8fec80f3090c062814e80d7321419b8df300d601e40ba80a5005a36fa03cc08901de3214690803700f238e400f805704f220cc3ab8603066e37cc045814f0486035c73e85410b3a1a6c080833b0555040604480ef190a348401b80791c72007c02b87591de201ac103822b1e41035e19b8df3190a348401b80ef00f238e400f80570eae180c045814f048602243ac8ef11d9e01ac80780d7032a36fc156854f040e048a045c08901de3214690803700f238e400f80570eb23bc4767806b066e37cc292856d1cfa403c6df8123040e022c06b81950559035e642801f0db21b3c7388fed1d05022e2928c8500f238e400f80ef1a4200dc02b87591de2022403583371be615b473e900f1b7e04840d485650eae180c1218149038606540f89009053a16b2044c0ef190a348401b80791c72007c02b87570c061d647788ecf00d6026419b8df317722ef470d81010112090c13b82730402053c4088149017e07cc0fd85250ada393c0e281c9069a39f42048f69017639c4016840b198e36fc02f81230416022a044c2a901ae01ac04680ef190a348401b80791c72007c02b87591d9e0224727804d01ba113c7388fed1d060a541268f97020e02e21aec56d0d5e3d4a154ce1b01de3214690803700f238e400f80570eae180c3ac8ecf066e37cc1ae8d6a8203386c0778c851a4200dc03c8e39003e015c3ab86030eb23b3c19b8df30202090c0a78525055104061af8d6b0202035a1afc0ef190a348401b80791c72007c02b87570c061d6476783371be60d7641482a986963e4466340d780d602340778c851a4200dc03c8e39003e015c3ab8f5f066e37cc06b80db009a10dc727857906d1093614a80ef190a348401b80791c72007c02b87591de201ac103824c852b01e471c806b0a9e15046df8e7d03223ed2045c76f01161d0a126c123046a36fa077cc851f4a01e603c8cc6814b01ac19b8df3190a05d40bc817d1b7e386c7e78e7c80f301ac01783371be6348464280791cfa05f42b680a51b023a0c29f80ef1ce20e8c35490031b461672077c0791cfa01ac01780a51b023a0c29f83371be632140be8d2100be006401b842106c20d742b183c11b7e03bc3ac844b00ad03be64280190eca3bc4036812301da3c6a052cd21014a39c41d28446814b0cdc6f98c8500f239f42b68d2102fa0dec80187570c0600dc0a78279106603bc0528e1a832714d483e40ef866e37cc2b68c8502fa01ac01782470d5e35ac2ce808d0a8614fc6df8e83046a3c0a052c3371be63214690803700f239f42b6817d20061d5c301814f048609e4419806b05520cec2ce869b0d520aac1178e8280f301e47278089884e348203cc55500d61dd4740857b005e0e9c1b0841d00f212dc7758371009a118a03cc06b0aaa00bc1d38361084a0f6c1af406b866e37cc6428d21006e353400d80791c3605e40298759049a3b3c6b5806b0a4a15e42b68e4f1cfa01347b48e711dfa006c1cc8fdc80d734846428037066e37cc6a6801b00f2386c0bc8053049a35ac3ac8ecf00d639f40448e391cca0e541f18e4f1ed239c46ac83c9198d02267328d4d066e37cc642801b1a4201e470d8179006e014c0358e7d011236fc3ac8ef11d023ef4741857b201502262aa8e810af606442d790051cc901ae19b8df300f2386c6428d21006e353400d817900a61d5c301814f048a05340e481c50eba1f143ac8ef1100236fc1d48e390062158c73283e31c9e02940448295040e01ac09f40a59a42353403c8e1b066e37cc6428179006e006c02987570c06053c3ac8ef1100236fc1d48e3904fe158c0188245029a07240e28ef90eca2ee45de8cc700be029407785b7032502960368e9f01490ea673280791c3632146a6801b066e37cc0bc8d21006e)))) (q (q (q (ReplayFast.packedGroup 6 0xc5474487870675331e18f8cc6a23708dc2b0823aa233013406e51178162444a15dc793057521e611c855d215d13fe27f88788f0b1e1c38741b58f0a06d288ac55d1d79051e1848330828b051c0a28748888f0c4c223511389123a3a888c50b0209443e33e8274a21b3a643e3510b878e3f02884c4e307a9441e28580d3020944162c48690985b02fc3468fb883631e140d84c17985a305c0c08c36885b12fc258842ca1e315ec87851038cc644061fb8f3789fa3cda87fc03b029d1dbe838876f0ef1431632c80bf218943f61778e9aa1f7100433a8631216143e602d909aa1ef1de484d86bf0e7543d61c08c5ca1e73d9c2d690f18afa1c8286cd0d9187d43be5f08be503022fba876cb671766061455c50eb8286374a874c57d0d21131e20384c6a18713f418a840b0182430a110c22105b1439e6e98c3f02fe35ea872c1fb0cfa09ca871c16908b61c6a870c67d20e14246848886ea1bf10446fb50dd86423a7286dc68301a609d2845c787088d1dc6273908a89af135c1e686f882cf116c3b881670096119286ccc2b02ee320a868c1fb0266115437890d08f7f138c3df50d79f0e18aa772c50d064a3b9286ac2e30ded434e3468720a1a307ec22a831b0de6421a867c7f10479421617a9085046d43362fc8f26a1971904096823ca1930b1c0e0444789fe111a863c36d08c9431638790c390e203f219dc70f067603f2846c4ad211942fe18490be90bb12ac42e50c18de6068416c413385ea04cc3208238a17f21944379079a0f21f7285ac4fd2169321626d82ef190a03c285ec0ad01ed321619987c68f5f32143c2c7af0f0905ae025816a9d973b2c2e750bb814e02b400a50b99d520cc285bce8b066142d61988e8b01fd417e296905e9dcb3b940258104a1670b341608238a16307fc30d474b8e963f32857c239047642b6016813aa15707fc3188f2e843b19ec10e50a983fa0052853d08d0855074e402831103a5429627580f6a12f1a2c84b4d519aa20b62851c1ff05b103ee06080faa14320ec3cd509f85b2068429c509da0e240a43bc509b8a1a0c9439050998bf214e284bc6870a7142560d085c2a11312548444ea786063a9a849c5f70b8542463aa8330a11f030427e80fca11b12f41ea508b816203da844c3510861421e29c868102c209ca842c2cd0381420e11081c08d0319dc34085389e3b07ec78e4f2d8dd63cb282cc38120b1402e2b6900a9e4300ec7904f75871a3dd2061c38d01853d2e2a78f4a994f0e4c6534fa980823ea26d5c3971b553fae01d8fea9eef190c7bb507b8ace3a5a827c53f209d41262a6904886bb05ec1ae43df87460f7a78bc1831e2d3f9e01d8fe69a5f008c6974f3580563cd260fc47b183d3bae1758eea8e1f140c387440b861e102a837c2f920dd41a617790689f8300ac7e0502f831640ba080c049020104e62b0813890ef134c43b41c98afe0722818c39920613f36014907a9b4f00bc6d34e13808e3f32708ce130d3a1a943518e108fe300c43f84d7989da35e2833c04f20cd3e9e0188fa69dd71364775507f89b20cbc7548eea9eef07ec0588f768e1f0c5438745b185de136c3c08e8d01e216c43e34f9d82a63e72205c4fb081541f6283831f0e3941e62818e890f0e03f4125870ea0ef13d428a507589e2134428a4f379e6e03f2839c28305651dce02f80210ee53cae28a8f2b0e1d41c628683250e3941be31e8704a0db0b8c213506989b603ca831c5dd0e11097633c825c9ae71cd45cd43d3864a35ca122c30303320cac15d8245039d0f461e883d3098d416e2ac8f90a0b3007c2a0856b00b221543ac87571d9e3d7c1a684711f2d415e00e854310a93aee01d8eba9b5705ec6d550538b7a41462c285faa09f15a434e859ca09308540915047831e08ea113c227029902d605a814ca087091c37f50418c761c1a81ec54f005640f281fc02b0a9e048281ec34b1d8e048281bc7991e4540d677b8f22a0671d94837501f8df62d1619e8732965b00b48114a9d8062408a54cca9d15322aaa3a5c74b203d2c6e2c381db0cd12a7654e8b4502ea2cb254ec17d03062c6a54cca9d02ee2a62817c5811ff11fa636187e8a05715442f14fbb8aa23eea814c5830bfd408e0de8cb2a0431a9c3a34ffd8ac23ff280cc06d0ecf1d9c3ad4e919d22048280acf7d0241404e0ba8056a023012c1308166827b3ff409e822b085d403e28180fea01714f40be859aa013136c17786f8a00b3a2c1974f6f809e3dba7fbc3a10a86060c7fb47e789b61f9a3b9c77301453ffe2c286689ff315442d74fe98b7a40ca7eec7230e0d3f3e10689049dbb3b742f04f599eb201ba7bbc29b04753ab60168eac818700f47bb80c29e2f00f478b4f9b8b063e6a7d2c02f0ca13e5e01e83689f2316f47c04f8f8ad21a8c2ce4f75807a3da60bf80589e4305e402c49ad849226b278dc4390499035e06b880a9e070f3c1cd834a9dfb13dc7384eed860e0cba409c4e505f2204a3a3c4390e8e407209cc22d02713bae03480f28fb3142c34180d308c51ef63de87d89d731bcc2df84c69d6b032c06880149d5b08d47274e9f8c6a191c29c4e8589ea0f9479585149d0714d429686529d030edc1d7857f06f10f9618783e49cfb12f425b84629ce303fc732c0af0a2936e67178c6d070638f26bcc2ff0e0d302e2768c0a990b0b7c6424c25984a) (ReplayFast.packedGroup 6 0x1a444a520d929e257c23b8938a14f138c853520b89c610aa6c8cd9102fe37da34bc4110d2d48262ab86c30d821aec903ce15240b36dc0bf8c7aa2ab00448aa4ec78b52232a1a7cdb71cf238540158fbd1d8e0d3a901c4771c69480617987049d1f13742428e8ea3ff0b8c83b8f2b103a208c746875521aa1a8419751fd8c7a47828bec72322ea41c42e8917ca3431cbc8d051fb86461c6a8fcc5a30759170e2e885c2a3ef175c322870aa3070b748c150e589e211d428a4d2185ce03c267bcd2119ed424e1898f2aa0b30a6c8725057807a4162824c18320ad407e365901e9eeb00747ba49f585c227d231cc2fd0c7103ee18680fa9eef069484947b785ee3dda202c027209108161028404814b05f405242458f6e0912542c5a5150942a617b90bb215208fa8f7c2e123dd463e074918e8d6313d43588514a3eb31541c98c7490a711ec42951f385da1bda8f8c2eb01e527d617589f4a3df405c07951ed883e08ea199c333102d47ae19382d8a3d3207428b51e78b1a14e26f0c18302ea37826f4c18502f237a24efc9df138e11b44e449df88ee11cc4ef51d19c4e47428f2c2e11e7d474662a91d118e9478e25e84af085d478617c870a8d631ac440d51df89ea2ee28eec4f506123cfa8edcf3b056502de0ff83fc8123024405b51d989da1c2a8ebc495076947561d883530a71474e1848f2c93eb0bbc4fa4771801e07f4055913087ff0bdc3b8409787fe025a31bc1ff0c6d38b61cd8e2c9c4f389c71983831c8147461c08c5e9c4f0e3c1cd8e26828f0b8c0a351cf87d60f628e6c3990291472e2a98557047129362aa83608f1f133c2658a4c84b31e3c12c51c9924a11b449351c7861242428e2c95308da256a4c0c4d1099a132c4c0507f85d641fa8e1c2f91d3e1c2a795c4f51e55470612486a51379131e0fe82d103fe131a04bc1fd012d46fe18383309b9f119c6e782ae930b133c26884cd130918de31b83fca13f0bd484f498b899e1344265898a9d5f0af43904e659c76394c1c78c6a9b9f0c7c39049f7879e27da4bbc2e105be0b8c4bb4d8589ee399407e4d6da12e1c82624d1bf08ea11e44a64c198dde07ec7574c17989235b460c81770306305a6b6cc49030a05ec60b4c19983205f46b64c499b0a31240b9817f182d31266e78175189136166c28d7702f2308a6d7cdaf238205dc0c18c34a38330840be8d749b5f36bc63a81751bd146fe4ac846d12a146f674c82b2a37714d4296864ca37322c423c88aaa1230b8c84890d4a36f41cc52151b588f223128d9c4f7060e02be28b80af01fd46c680280fea35f249423c892c9ce313dc1838e70a2bb307c4ac84731275128e3e984a28c5f18bc8ae51ad9dd63aa488e517589ca45d28d5c5590bc546a60cc81d0a2d313947a187069d87189c761464f8aa23af2100c5610c9d03be009820101dd432e15190caa2470bfc89150ef8a121c7a690d0ef030a45a267bccd919ee060c87746398bb218e438243a9875234843814dbf8a1236fa12bc30d04ad469e2ac8654904b209420540938096024a8d2c17718d928064f281191401468e1d48d210e094686179904084330b7410c519f85c61be2862c3c714a93e7633a840108bd3dc62c48f70950f0c6c0a983150a063e74862827294eb2a1c53a8a00a0c70bf4831519d85fa18b4383519b9d1645928ccc2fd05b1465e2ae85de9d870b9c76191668edf1dbc76851878cf6461a8cac67d0e411dbe2e9876ea32702642195191840609ca899c30922651016202861aa31f1bc410282d8a2df0b748c24e9b9d361f1c04c916ea31b459c199887690fb0bbc43a887d23171e243ee504189ca4102761c0a11d8546262b6814ea30f12247f0508b8626422a8c2c30923070a2c19751818faa1e1c2dd517f835a16da8bed17904b945ee1c6857910ad45e627485d70c721c0a869c31f21a53c1627487090e0e17442eb8f04a2ef15fc29c51758c761c0a8b9c72321c1441e18e9106a2e30c7c33e872b0e3945be30e91128f130bbc3c44edd8ab23b728b6c2030c5e0ff28b5c1d50e8145a60bf8ce2a27744ec25e8f489d673acc3c6463f8c7e18bc84c516785ce135405080f0a2cb0c0c197508f861a423a8b1c6790b5d3c963c080f08f77060c70c478380623c9210bc7830f76085a3c4c7811d1a3a6c10887c684af030427e82570f1203f28b0c1191b11457e2a9864ea21b0b8c886832a9d873b0c10c515d8c7e14e28adc4b707ad1e163c287d4a08f411c11f50998bee42628acc5870bf5455e2a18122a2ab003405b515385f221e438551519e9a44c28a7c2f91d3e453611d802d0471452e281831501f9452617c864909ca1c2a807c315201d3b6e1ac80b31db5451e25a8104a28b05ec61f4a758b9a29d28a1c3e319f145061b583b4a27f068c030513d890e0fec89dc3511db544e60678bbca26f15642f05135815a04d411e5133904a1c42898c237223604ea897c55d0bc144b60fd86410c62421a825c6f3209544ae1fd848709c60d4421551298aa216b429985e0a24f033c0648014a24b138c8894251861e140c387825101f9428e37890a29fbb0be431e8fdc9dff138c77f512389da302c3b785bd0ef1448631e87231af1447e27487090ba21dba85ec61f0e7d184627582f7217916d630885b50c99447616f8330a1b70c7486d51178c86139c88b433b8a06)) (q (ReplayFast.packedGroup 6 0x1a4c0b88565029e180c41687a904f21e9c3e282410322072c27f4a0382e20e3c1488bdd040e3e9a35ec207002e04fa27fca97161e0e3c6d48b190d662c520e5c1cb140e0dec377891f0bea3fac55841cb8dde1a4c34d86ed1406072c5588bad071e3f6c1498a31028e28ca0e5c6ef0d2607340e381cb09fe28ec35e8a3294071bbc3498a03140a1af621d8df50d7a37de5ce838f155137d65d9838f1571379e5c58da396f20e0c55c4d91956a2e241c18b769b1b2a7c59f83831679362e37686ef0a421cc26c0cd6d15522df41c18b6c9adb35b4551838d16d135b61bf83991549359e211864c81eb2bfc07a8bc89ac7158c6d34d4996ce1a945e64d458d461abc5b14d3f9a7e0e1c1c98b689a7f2dec1c08b6a99431af45c54c8b8b12117434c4c3f96aa012459d4c3d968201245bd4c298d4a1a8c5ac46058b06181260ac6f30de2158c29c43478a8a10441e38346981315ac2b68b3e97bb2e045b7838315592e9e2a083811f552e66208854b0c552d962b6859c956f08443a545cf8b7206bc2e74a7589c6362c21942278ada089a52dc309099e47fa527c30709ee3cfa524c31b1ad929162d980b10afa16ba50ec2f909c22f724fec7d70fb627e63c08e8d0fa6217e42f87c690530a148b247c3803e151c1a647c1804e1534092467585ea3a7486085fe88b31aec3608a1d0d821aec22c87c10cea37aa3e0c7c1083a0e7c7e38c3e8f83379c33acfc70839116636086bb083a1b0435d845917322e9c1cf8ab688b31aec36086b5148a29244fc837b0f56296c4fe8171041202c42be869b0cea36dc1f58ef508121f0410884591a9119d635d86c10d6a291452489f906f61eac52d89fd02e20824058857d0d3619d41cf800507d63bd420487c1042211646a24675948a1aec36086b5149227e41bd87ab14b627f40b88209016215f434d8c2b07d63bd420487c10422302422cc3710cea116452785388f83091c14887c10f86180c4144a499cf239a41cf8c8a93f3082435d86c106f61eac52d824713fa05c4058869b041e1534524836108120a443e1c7c30f82211c30189f894b7359c6b4839f1829293e1de8f129493005c0e24a458d821aec5d48b9b073e2ae2516c243102110765168a45083a3912522c38d073e38fa516cc7b18e60e146344a23a1ce05e40b98c2a874f0e9c71f8e2b0722391250eca1d18b631ec1c88c72943b28741cf83991c61287671a83951cb527f62be80b106f616ba20ec3891cb50e9e1d38e3506fa396a1d3c365070a27f2104c2090d861aec3608e15189e0e7c70542098d761b0c1048a1d1c05082610480b1074e1aec35a86c314460d842be8fd5145a10742718b6516ce29141e8845906e12916058857d07b6112c1de8a3d8cea14e2516ca2306c2138c88983709447388c0178031047a34fc6c48215120928768a18e0a92ff007480942098d761b0c6fb86c11c2a1ad47118c4f20621fac3b0801f12fe08246b1803900a9082635d86c31bee1b0470a86b51c46313c81887eb0ec225fc05882091e520eba104c57d0f56380c2d7803d003e05c402b40c585ca08241f080c4940315e47c4497f8d861aec4bf49fd9c620dfc71f49f98c5614a47a749f39f0e048a4d2c3ed1c3d0d3e0ba8c4e868b42e4743433788da41d20a3c30909f636040a340b18b4e24e435d86c30aae15542d480b11b22232a058c0b10d86155c35a86bb0b4e15542d483371d8e0d141bf839908223194614921102e61a0c7668c3c868b482476343378b520d141c8837f11960cdc058892b0506246435d86b50d86169c2ab89f90d0607ec11c8a751c7d0d1635d86c10d6a1b0c2d385570aa215542d48337068a25944fc80b1125614ec4f2891903f604cc90389a51ce617341a749e58506232a058c9e50d761ad436185550d82169c19b8e15148a02c452d90df1c45279636186bb0aaa25fe36089f281631b042aa89f90d6a1b0c2ab823d01621aec2a885a70b520cdc1a289651c2a37dc171823d013227944bf89fd22ca3aa487e49fd93fa28b43418a5c93fb27f44b3867d123127f632c830909f6368a4fcc9070b4e24e419b892b0d761b0436185551d8e0a244f9ce151bee27961cc8c4e868b302c83791750c721c148bc870309c227945278a49142627cc52289c114960d1408c84771b1927964f289cb12fe285c4fc8a55051204640348ca093cb27f44b989e1134a275c4f2847700d20d1465a49fd93fa0a245118a1f143a480a4feca3d060627f46fa90c5140211dc50f4df59b0e35f4208898913fe41fc53749fd9bea360c50e811913fe0d144fe4a1d943e0d1450e4a3d947a3852500ca01144528f68538a3708ee28f2853c68314ea429c8628a2108e6288a862c119140211dc4ff4a75857a0afc3d5906704e10cde35d86b50aa20cdc53a50a79afa0dfc6bf4dc582e630ca53ad20112c90cde76385550aae1b0c35a86c10d760cdc9038d910822322c6e2817f1c450cde19b8ec70aaa15442ab85a70d861ad436086bb129e07b490090a7218a045453a50c5886202642579207242a364490c9109072243126c8cd9118b548662678517103a1e0487e92178222225290ac4f7242704344575211a42230ac0b98c4ea423439c62d906706fe31a2257c4bd095e10aa19bcec70aaa15442ab86c3066d483e26e842b096a148a19bc3d903da044419b894511c6) (ReplayFast.packedGroup 6 0x2d2429e88548423052c1088b4107c62b62108c14b182a08442c187c894431adc3264a138032006c55d47c98f9228165c983ed15c11f261f183e115c908460a581e9071e00f41b28c150aca164429381710dde163c10887c9179236a44168603029a070c30047c98ac61bc4376841f0c9a1b245e642118dde1a9430081df052907a60a585630a4e011437886ed153e29040f4841f0c9a1b2455c41e9809230540b882c305a22acc29f86ab140a0fac2048421152a411c1088fa703d2284c55a86fd0c121f22509c6ed0dde19642288a251426289c0a38a20940b01241bd80bd1409290660a817115520e2c8128a05956a160c40fcab107da2a4a0a5cc150aca158c29381710de6130c16b84b9059612c437782d1103e2a7c5528f710b0a09cc55a8ab10d4a092407a8a41155e1af441686030bea052a40fca05103e03d45c1481f940a149c2b186f309860b5c25c84b11ee2207c07a87a5969201ac5cf803b07461e9240fc4b90ac612c437984c305ae3dc416182d11ac60e941f5841f208e3e9c0de8b49103e01aa502c1710a4e011454b804d140a30542c284b90ac612c437984c305ae3dc429e856515aa1a945038599168620cc1d18fde95ab14f45a78bc5174a00ec1d18227039a2ba254bc53d02e2149c60a8565167e281c5c48583170a2a5c41686031fce2b7a54bcc150aca402c35e837b07461aac1f58b7d083e2e1a503c6a51fae388240fcaf910562eda3f9c3a31e41149e5508b3b0a4e2d4c40f8b55182a16145af857f16b61fcc41686031fce2b6a502c44f074a0dca501c6ed0d361a746148b61083e46ea3f9cc150afe2d6c3f983a116ad215e5ac8d8b16cd207e5ab83e315b51fee00c80568fe7402c3fd45279676149c5aa819116b6150455083830af2007c01d81712001149e37986f10a4e2d6c2ab91768a4f2cec0228aa10076149c5b1857702e20e6c3f990448ff703d45ae47f38736007c01d8fc88a4f05c437984c30de20b5c25c84b10dde1eac22e85891ee20dec34c868f0a7616a4121869b0dfe2d6a022c171032201145508b3b16b600ec2b6852716c61fcc3fd8b53208a20cc13c87a08ff730542c18b5f097212c437984c305ae158c7b88b5507c22d5a3f9c39b071e2d4c5aa85891829149e0228aa1167600ec583819116b605c416182d11fb21ea43018279105a149c3f9837b07460e6c1c78b5916a62d546b18fa723da0faa3f9d04f16c23ab48408aee8a4f06440228b5b167605c45838fd90c0620b43d18ecf0ada2a840de8b5d15820ddc5a9852706f60e8c1f58b59083e2d8434e86bc8a4f14f459d8b071fb2180c416856d0b350dde00c853d1e0501761e7834a808b06440b8805d008a0ddc5a3803b1c421ea413c852716de007c02c8671872a2e3a293c191168e1bc4376856303d63e9c10388430d361a843538baf173a13fe20f864c86ef017416882cb04e20ddc582824b12310dde07a86a50ad201140b8803b1c421ea43018279105a1af4421820706ee1e845b8437783d63e9a14acfa7040e210a07ac6f30dda03d20e5c6f30dde4142022c191155a2a7c54b81711fb2180c41687a70ff6011412486a50ada1e942cc837b0a4e150429f867115462acc21e83eb083e2aa207ac1bd225d01760c882d1059609c40b886f10dde072c02e8aad153e2a5c55a856d06ee16243018c150d321a444168aa3089a1a6c7a98aa880bb1bcc26186f105ae12e425886ef00ba2d1c5828b4f007216247b88c150d32158459e844d169a1e845a184ff0eb1017601d82950b122ec458b83770f5209e43d08b7700ba0dec1d183eb174a108420f80f48f430e6c0f1429580761bcc37886ef182a14e429d8561052a1e8440f8699089a1fca40fcb1717921aac82147f38ada00ec37884b90dde12fc23186910d36410c2ce8b09162a2c3427f882e8f430a5437886ef17622dbc5d78699003e01642268759173a13fe7679030852b1bc4377829517622dbc34c8399089a2e7214ac6f10dde0e8c1cd8b7716da0a4622686988397064416882cb04e205c437886ef039630541488d911b1a2f746c08699181210dc14a838f07362da214ac4ff15490a4614a86f10dde1fcc1488aad153e2ad455182470d22150434d86fe85231fcc3d082908fe71bc43778b0f162e2c2c5848c090d321a4421b869b06d23fbc5d347a1848e1e8440f837717011e8637886ef0f4e1ea412082791fb6016421b801f0d322dda148c6f10dde2d1c59f8b4f167a1a442a0801f0d3621520e5c29503220b44165827102e21bbc2b281cb168e2a7c5828b3f169e0e3c148875704f23d7c41983691e2a36a421b8b43169a1adc3494291871e01720e5c19102e2072c2c18bb1156a2c5c5c4838f0f420dda0e5c29503220b4416582710b1e072c1238b0b16260fb456a41cb8aca06440b884b9097e053c3d387a9048209e43f981cb086e118442b8b8116162a947d98af11fb60dec1cd829116d1215e0b8836906f613fc1c78b0f17ba3ecc1f5842115ed13fe1bd8171155a2a5c1c08fb315462a54148c42107d5072e0b88565029e180c41687a70f8a14b40c886f30dda1bbc349869b09fe072c0e181df0bc20a445018aad155e1af629e8598852315940b88291155a3fd455742918a5a159442b86bd052113fe2b28171170213fc6d48b8b0d662e1a27fcaa5074632845be41cb8dde))) (q (q (ReplayFast.packedGroup 6 0x2ad42c78aad154e0dec1f58409182a15940228783040e0e74554841f15661a74304862b108a1cfc2dc8a9d155d167e2cf839307362a9a2cfc58f0ce22ab22c7c55701790a4637886ef0b120a42294c0390f41149e00f8ebe86ef1bcc37891e6830f114414a4045830e011219ccec102950a5637886ef0b1609bc34c418f8de21bbc0c7428f8a7e15ac7d58da90d36215a0c7c58b0d1d01160c78044849b1bc437786c503bd080637886ef220903d637886ed01e9078e553839d1551077e2c4844d0d1d06463548f52829715041cd85f0825f14fc5ca412b8de21bb411686d1040104a67608b6481eb08b41004079867e1cd2022c2cb05a201142938079029606445a381290d3603d41398bb103be2e040958031025e09340f18af6825f05c45d88e210f5209e426184b1037a2b2400c812f07b63bd2097c37b1e4104ae07a8bb10492130c2588b6f025606f45d583dd15920f3c51a412b803e01340b88bb11c421ea413c869b00761bc4376824d15ee20ac0f18059175e003c095812f073219545ce848901b909360468ead0dc2113c88c41e39056210c5d782071c9d077e0b8852700f206445a3814b008a04a407a8bb11c421ea413c803b06ca077c5b78bdd03c5077e0c88079029601142938b47025203d41b286ef182a163c12681df0c0109365d8869b052903d607a8b6f182a160c5d684b9049a12c437984c305ae3dc419c8b8081eb09341a1801f0a5203d435b8b9d1e421d6476783771756151c14743778de61bb40de85e71d5a0f046ac8af681eb0d0c294837701ea2eaa294c37b0f562f721bbcbaf0a960a3e00f8ac9079e0d2c3f587611e41093601d81710de21bbc296855d0ac204bc2b1812d17562ebc5b7801f06ee2e045ee8579051e053c1218699086e11441268b9c86ef2dbc5d7869b007605c437886ef0f5611741bd869904860a3c0a78529156e2bdc04683b7092a02ea147c7a31d9e3f343e18af708123e52094c191029601e4293804502e21bcc37886ef06ee0a3c29c853b0aba15840948bab175e167c22e868e8b3f2d1c16586ed05a209cc5d88577049238843508609082e290c4f885c70a550a3e0c8807906ee30545a3817117022f7414785998de21bbc3478691086e090c0f4437780f2064414785890b060d765c08bad06730fb4571428f80f206445a3814b0a4e05c416582d104e62ec41248e210f4e1f140b886f10dda1bbc51f86a117662ebc399828f0401084632f8bcc83d32ca4500414b80f20644556412788a21a3a05ec6f30de245da03cc527008a052c03c8a9f154602f40208a92817b02f4552856d02e21bc43778127105a180c37e814f156a090c6454127817a2a942a0856d02e20d74554844f024e2ad43528598824f1bc437785890f561a3c1bd869b0b3902f62b68171070241142a08381009202f455a856d0dde20b43018f5f029a053c1b481c3048610dc7f9881e80f3052c293817100f2049c0f4801f0a8221520f4c38f0ad62cf40f48b7704220e3c01e856b0dde20b43018f5f029a053c1b481c3048610dc7f98b7307da2b720f4ce211ef20ce2093c0790296149c0228171024e2cf401d81e91c42180c416833907422daa19cc56d04233fd410841e996d21bc43778b770b3e11742c487ab0a761a641bd82430dfd049e03c8527008a05c42a0839b03d20ce40938ecf105e16745b28c091e522d3a093c171008a149c03c81e906720e6c2a085f10812049c13c88330b3a2d942948b4d14262adc576412782e2149c03c81e90736049c3e48b4d1f9a2bb2093c541003e0e6c1a583c10be210240b880450a4e01e40f483390de61bb4016808d142600ec3f986ff048602ec09681270bce28845c183771589288637984c305ae12e425891191ee2113c5d24a13811a00b437984c305ae12e42588b3f169e3dc409680ba86730e6c2a082cb05a219642b482730b3a20bc4168ecf0c06388459f8b4d009a40c47e68b4315da113c78041e9873615040b881e90ad23f8c2ce41e98ac20e6c2a086f309861bc416b84b9096207a429c8f710aca16744198279142507a61cd8541003e1bc43768b3f17122d9441788331d9e09e42f887f3081228845be40798296149c02281710de21bb4377869b0d5e1a9435581e90ac219341008409046a10b419c80790b3e0e6c2f887e10fd6180c3b08a1308a21a4c34782430aca162487f8b3e94272d3c3e4c03b0f41167e37984c305ae12e42588b771ee22da219cc5410a7a084607a8b7080f30e3c01e8171008a052c34d85270d5e1a9435581e90de21bb410082350ac21934204807915da2cf400d8e770be101e61c7803d085a1a943578171042215ac34d80bf0dce1bbc6a48b7916022a3c22880790d250846216869b1b1507a637886ef17462f245e5845106721a3c5e18589170e0f845ca414b8a4e052c0f482110b3e1f2435786ab17451f26293814b03d208442cf81710f92284c29e853f01ea2eda509c01910a9167e2cf842914491f263e4853f159d1f260b88527029607a4108859f0f920e3c7f18b648f931f2400c8abe8f931f2442a81bd0a7e3ab45a6459f82e2167c5a18aed0d5e006c07a87c88b3f0e3c01e8c150aca05c4377859f0d361abc3528af5174a006c02c87570c063d7c408836904863fea2cfc38f007a05c4509805904f220cc2cf4a2586ca16441da83ea8f93) (ReplayFast.packedGroup 6 0x2d5c1268b8c8053152c56386bd00520a3c2a5880d171e04e45ca83ad14262e442a0856b01ea011437986ef00ba3b3c41783cf026e08ac5ab817b0d562d0483d915917250f3e2a0805d1d9e20bc77983cf172a12c437684bf15e610cc20c89fb14e6171c3e6861f0b2d284e0d4828f0a9620345c7854101ea2e445098b930b722b1c1e78ecb00b9284e2a5880d171e00a437986ef142504e62a080f50de61bbc1d68b91158e0f3c02e87e5107604e40d4901b1726284e8ac8b4113b705f45534139808a04e45ab89c7830a2a9a406c6bd0aae276c2ab854b051e1af41b280f50de61bc45c8880d172615c42dc85390afa16045cb8b41187a2b1c2a386ef079e01743f08f5f0e7e280480e86090cb619945c68b950d9a29ea406c6f30af61bbc2fd454b8de61bbc4e3854b0af617ea2a5c28f101a0f1c1e486bd0a95203635e836501ea20324f1c6d70e65274e35e83ac938f0f8414786bd075a2ed42a380f5159a009402e87eb0ec22ac401e8054901b0ec452a428f96d60f8c56e402980521af437986ed051e465c5b8428f80522dac35e80f5008a0a3c1a489c4851f278c014855716d61bcc37885390af60a3a1a4c3cd15850a3e1f08b7280531af4022834913a6271c2ab83490a8e0a3c01480f5008a284c4068409069a1fac3b08eef154d203637886ed0c9a195434d86cd0d6a1b3c1038b8d172e2d5c209880c9427026425884bf08662e5420c89e0938f0d2435e8045138e2e3c4e9c3c713ad271e1a4828f005203d42a3856b0b3620bc7678ebf1363017456343498d7a1bcc3768349232e2e422efc64d0d922e6a1a4c6bd0692152e56583ad8de61bb48cb4349808a3d4219cc3410e650a3e35e80f5008a12c437784bf075a3ed44e3840908560ce41478025079227144ee8349092a121c3f08ecf13b22754301882f0cbe152c2ef89d30ad6329a2efc6f30de21bb42ab85390afa177c035454b81ea26c42a589d38dde2ec40c78693145a2d1a147c339008a0eb47da84bf0962271c21586bd06ca03d44e9828f078e0ec44e249b18ad64112147c045136201147da8acf13a611ac20480f515220a3c56449d3805a284c2a5c55701ea011437986f10dda1bbc1e389c513ba125424384910a7227644ea857d0cbe1cc45e64339808a0eb47da84bf0962271c21586bd01ea0ce45c78a271722152c1e78ac68a971bb437789c5092a12443988b9a867301141d68fb5172a12fc25889c708561af407a856b144a2e44563854b079e01744e28ecf092a12444178d73173636a419e8b56851f0ce414749c7808a0eb401686bd06ca03d45108ac7138e0ec44e283cf20462e424e3c0451f6a2e5407a86f30de21bb42ab8a2717220f3c4e989c6944f155c4edc6f30dda177a4e9c9db13a614e431185a313b1271e37689c7139e10443118b8d139a1b4c5cd405d804a0172512c045165928861d6842d078e0f240168a13808a408c56549e386ca0ec24d8c81f0aba2b2a216c0450d7a230a1d6c6bd06ca03d40228af31426271421683ad13a60ebc02286ed13b604ac57e862313b21b5c580442d95e6284c35e80f5008a12c425f8433085a278c4d88af694270f2455d49e38d9a1bbc4e289d913ba121c4ea8da10cbe2bfa4d8c56b194e2aea1d6c6bd15e626c41d68af50de21bb44f1864d0d922c024f1caf306ca03d402286f30de20b0c37682d115fa08ec4de853907620f842bd8afa9363011416184b10dda0b4425f855d0ac2446c57c8afd08660f1c4e989db0c5226c21d6caef06ca03d402282c30dda0b44235842d13c615842ab911b15fa0eb44de49e388d60d9437986f1097212fc509845f15fe10e435389c913c647e429c4a1395e61bcc37783e115f6160c2fd4a03845a10b432a480d8872203481040798dae01e24f8c6f10dde162c1318690937b273c4e38629135d215e13981791eb921565a3865905960b445ad827302f209244dd48458de61bbc8ac483982fa2d4240fc02d1f951fce1a087368f932ecc34e8bca8f8705e471047758bea299a2f8c731157103d61bd85f11dea03d43ba838907062daa3bacaa706fa2a8a07ac37b0be23bd407a8aa516d20e545bd45f186f617c41f586bd898612c41eb45f181ea1af46c085f1008a0dec2d986d31bcd1af635e85f101ea1dd43d3c7a7154a2dec1cf8b7c8d7b17c41bd80450d7a16ca3d3c7a7154e0e1455447a787120e345c646bd8be203d402284b1097e1af43c18cdf1b011af616184b105a212fc321842f0db208ea2f8c5f101ea1a965568b8107122e3a2f8c0f50b3f3dcc553838f16f503d62f8859f0b1e0dec07a8b6f0b2b3bd4097c045098612c454e83da81eb167c1bd83a1074604bc07a859502fa1a947718b3c8d4b158c1bb8b4081eb1a6c0ef8c150d7a1a9434e8a0301ea2e5235ec4b909621bcc26182d70ac63dc45cb41df8d361bc43778b6d0d7a077c5bb46bd8d361a9434e8b5301ea2dd22cacb6b182a16145c98c150aca01142ca86bd0b25165677a83c1008a1fc40d4882f1072406c0228593953a2e42097c59f06f61bcc26182d7097212c429d85950b260ddc7b88b4116d6011416582d10f060fac097822d0c86107c1398b59174a1e8612489bc8be3167c2c7837b008a2ab4551878307d617c42ca853f0b262acc32189e68be3167c5518563182a161455884b909621bcc26182d71ee2)) (q (ReplayFast.packedGroup 6 0x2e340148c1501ea00245c7858f0afa1604022400980620a3c5ab813d171a00a460a80f500122e4c2c285870b0601165bd8c3d20422e5a004c031008a01747da8af303be00a43c1820701ea2a745638b91004241ec41788331df209e4051800900aa2a9a02ec03103be04f45c68029182a01143c1820701ea2e5429f805d17260ab483d8592855b00c40148c15008a1e0c103813d03be2e5429f8591105e211c3158609172e16241da8594851f04f402280290f06158c25884bf045a207c217819080bb16142c3858316f630f402e8b9683bf04f40188b8d005230540228783051e2d5c1168b950d521a7c0ef428f8d4e1abc0efcb970afa2e3a0e5cb670d5e2eca0c3c4b9097e117c54f8ab5154a2aa41248439145504f60188187027a2e520c3c0310052158c37886ed083e177a09ec13d005201143c182c305a2187411d8421032104f603c8031173504be6148d45174904ae17787e680d72e145e2843917410176304901d1f1a18aa018c045005200c402e806b153a2e0a035c06b0052165409783a5027a0d8a035c03100ba00a42b180450de6130c16b84b90962165454e8b83155e2d742c783771ee20e943d28baa806301740148c15008a0d942ca812f153a0d8c557803100d60f845da406b96ba2abc16582d10af6161c2c18bab23ae2d24139806b030a4702018c05d0052011454e812f06c6165460a80311ffa04f45db83ab092a2eac1f08bb50b0e160c5a4806b02fa1a744f340798a4201e202ec05d00523054095858f0af62a941f08ab0825700a409783630b2a017409581cb030e0ed20e5c4910769061e37686ef092a17c2095c029025e0d8c022859500ba1e0c2b186f309860b5c25c84b106ee3dc41d28a9f155204f45488aad15423c341e68d4502f6276202ec187005204bc1b1813d008a165402e8c150ac612e425886ed0dde072c2c7857b0b4604ac19c852283971bcc26182d7097212c41da83771ee221545d8405d830e011401487830ac61bcc26182d7097212c437686ef0b2201741da81cb1ee2148c097834106c61ccc09e8f0c839712e4014856309621bcc26182d70b22061c1da8f710b8a01143c186ed0dde0f6c1b1813d1e1a1cc487681ca827b00a42b18031008a12c425f813c830f00a460a80450dda1bbc02e83ab074a061c2c3812f06c6475c2488731039620e45d941cb93ae0f345684191825e0d8a0c3c02900ba0e941d5812f06c6475c248812b8dde1bb43988129978e0f845c5405d8b2a00a607a804500ba0a3c014858f025204ac2c68ecd009e0ddc121856110e63b8c1bc83b7086e11340c3819116e60f9c56e41918a4e1f847678851105e06445e183e715cd06460c883e7178a15a4336419195ca2ba434e907a825700a42c7805d0256072c0c3cae307ce2eb2095c129051e017407a812b167a15b40be803b201620b4301814f0692090c014858f0d7a03d402286ef138a27741db846b0522077c5bb89d90cd6123c4ea412b80ba04a4014828f0d7a03d41e385271d9e20bc8058187030a2cec0958b4d03223a5c1a3869d168609345a741918ad22d3c12683ce830f04a402e83c7085904a602e812913a62dc41e48aca82531af429480290b1e1af420c828f003e00a42c7805d03220edc35e80450dde15047ad87e10fd63b3c3018761105e0ab44ee89d30a820ab4014828f01ea04a45a4856d00762d940a782430cc20a4403541298a820ab4014828f01ea0ddc2b08bb7209e01ac0c38128855b00a414786bd01ea06141d68b5d025609345db806b0ad21a742cb41918052163c14786bd01ea01144e283ad175605f47718b4880531af40148191075a2e0a0c8c02916d206445c0854100ba0a3c1d886bd01ea011437986ed0dde0f1c2938a57138a1f84767818502fa20bc5aa8b3f025645645c38b850b72159c85e907a83230a3c0148b69003e017407a86f30de2155c4e98b830a8e0f1c1a587e5107606440d4901b170a15ec29c419180522da402e89d317060f1c147801f01ea151c1a587e10c06155c02286f30de20ab429c857d0b0206445c48b3f170e1f0c1168b54851f0a3c014858f15490a3e014828f1549152e1f38ade851f1af414783ad155d14a61d68b7088330eb45d54347868e1aa4767882f1d2d0f3e5a684b1097e10ac5a1841114dd0a3e147805d01ea011437986f1155a2ac455185850a72158455983cf152214f45938ecf105e165c2b68a9f009e21ca1e7c69d0d521aac55a8aa9049a2a82147c05d07ce2a4a0c8c5650af615f45c28b890b72182439f413996aa0b2c168857d0b022e2442b8b3e8257011437886ed0ac23ed409541379fda3b040c841298a522c4202ec6bd00ba0eb45c8405d96d600a45bd858f171e150407a8139172a04dc1e7828f16ae00a45bd858f171e04e45ca813716d6150407a86f30dde16144e385fd03b62b1c5a0812900b90a3e0148b7b0b1e2e3c09c8b95026e2dac07a8045051e2d04766804f04c62e5c20c8873172510662b486090a8216e483d8827105d0a3e0148b7b0b1e2e3c09c8b95026e0a3c5b543cf97260f3c83d428f8b1e2e3c2a080f5051e0f3e4178ecf13610a3e4ed8b64827300a45bd858f171e2dac02286f309861bc416b84b909621bb42b08fb506ee3dc429c8565027204ae0958a0282732e5c5a0854116ae05ec5038aa6826f1a7435586a9172e) (ReplayFast.packedGroup 6 0x52c5d9803101d62d9c0048b39157205fc16182d1179608e41078a19142226cc1c783a30496065c5c58ba914062c620a5c03101d62d9c0048b39157205fc16182d102962ea40ac8bcd02ba2f2c11c86df041e182450c884303220e345a88b79171615541bb415d82b22f3455c8b6702962ea40048b3902fe007437986f10aa614e405e858117163c6c5a8415980621bcc378857d142602c429c414b8062052c5e686c11425052e018804f16ce002459c8ab902fe007437982d1097e052c3668bcb1f7a1e5c30187c316a21604542816c82972d9c512803101d6002437986f105860b44406823914322844124824b16a22c642c082690a722e2c2aa8da281d72d9c34d80eb14262f3435086a7179620345d440eb8d362d9c00486f105861bb437782d11766072c3558d4917522f2c34885b50a5a281a018c14b02b22e2c83380eb176600c40e58d49089a2ea2018cab901d62ecc0a5815917160ddc0048b3916ce00740bf824300622f2c2af8b790736419c21b858d05961bb437782d102ba2c6413a8045089a1a0c3ae8ba914d629a43e28ee70526274c240415d8f5609a4371893a81d7052c0ac8b8b06ee16340278b6700122ce455c817f003a0b2c16885530aaa2f2c5bc8fbd0f3e3bcc8188ba901d609a413a415982961bcc37881591766160429c818b0c0905661b2814b16ce002459c8ab902fe007437884b905961bbc16884bf071e150c0ac8b1904ea011482487590d363bc442d835f024505660048b391572052c1378d492091052e1218b6700122ce455c817f003a0b2c37782d116a209cc13887ab171620443d187a91de209e47de8f7517962ea41af8451024636842a18bb2809f2d9c0048b39157205fc00e82cb0dde0b440a5824302ba013c5a8827101aa01345c588110f461ea477882791f7a3dd45e58ba91b420d7c8ab8bb2809f052c5b3800916722ae40bf86f30de212e416586ef02b2013c025816502be04145c585390c0a2ecc1c789d1135221c44ca460596ce002459c8ab902fe0b0c16885530aaa472c5e58da305af083c4d7415d85960b44139804b04e9052e5b3800916722ae40bf86f30de212e425f814b009e012c5c58b1905ae2f34234824b088226e4515815d1b460e3c29c855517650b5e0278b8b1572002459c86f30de21bbc2c585390d2202c434d90491765052e01a8b670de6130c16b84b909622d445138bcd02962e2c026829104023dc458c8ba901621b942af8247176636ac5bc414b944e2f345a88b6700122ce455c817f0de61bbc0a587a90202070c57581cd0c0a2f1a0a5cb510af2289c5e68b6700122ce455c817f003a1bc437782791de63dd45d4814b17963ef43cb860302023d3c58c845115d61a640e68583178d052e37686ef0d6e16d48068a1308122de40a58bb2944f2d9c0048b39157205fc00e8b51006a415437e405384f2014a093c6f105961bbc168827304e215f4093480d80121bc416186ed05a22032512c00916721bc43768207041e2f2c366915e901b154c406915e94431a841248a1094271bc437790e8940f3e8c211823686bf002459c86ed040e083c1068bcb16021adc1af4a038b1a09a222cc5830de21bbc75b8699086e0da41c58459176527de2be859887bb0b2c168865904e63d7216ac00916721bcc3788ab9030605d45d98b510b0240bc29c855516f22e6c1ca81af96f22f040048b3905aa130c16184b115a207041ee81af13ed03ce85c80f293f70b3416082368bcb17942ad83d693e71bb437786d30e65278e37686ef13c5277645f88cd051622ea464c8c51b6a2322494d1c91251276e14482b293b30c1c6c24871888e21c440249d7851a0aca4eac2e11051274e26791c68aaf134483b8f3b1361128e1f984a28a373a243c3851b0aae2ee24e3ce3b07da39524e2c5070e3126c6170834890e70c7c38f486f8e5e418a12cc1f504b1214618b885090af0a5c78547ed8e4e1fb242ac72f20dd214614b8fb8908f43640ba81831be120e60c2818118551c6e18c871a903f00245958b2108222cd2407c74f0df10e961c383a4901b359c11b438198b60e0463447eb860e44721c0c38119051f9e17c8bbe8fcb34fc5ee47e184fe0b748cd908e8e7f133c39f47dd861a030488047cd871e314a3d2c6d30d8241c23b0c72320c503de05d80f68e7f0b8c52747319e760cba35ec3f10a2d1aa61928e388d3b18f43978d788cdb189c752460fa2ce183c20d42b58516189417187df088a21bc15a87dc83a7066403f81d28be33a6477645978612165a2f1c2ff01ed177e09d823c8b7313a47ee459b83f60c7c88745938c46164a2cbc2dd230246122cac1f50502198c12b4287850e050c6e8459385c6203a2c7cea901e115861848f2a8aaf02fc32c84648a8f207474688768a830c7c82c4529860e41fa293c52707da0f8467745279bc60f8c679442d89c2141c392852288331acc3bc43cf9c4e0e341d183991c510dfe1bf838b18ad0eb61cd90f4874b0e84628436387220dfc62e433386663baa1a6c4f30a290d26184832e868f187404c8c84855b05cc0a4428f8742150400f834b1ef604f20efc52d0a66178a0c8c54d005627cc5cc413d806e0e8402b40458072011207ac03d0147007480a405d8a86166a022c01d1ed100c635581c4805300ac1a64009805200242048190801300c41478b57027a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4023807902b1062637886ed0abe13fa05ac6ed0dde0cf439989e30d361b2c35f80b481d700242a1853f166902d637780b50f4e18040e180eb03122a9455383e3152502d600486f30dde16142fe81c302b203ac0c48ab515362a4c54f85690a8601040bb80b4831306242a1801d0306063c416818d0c063aec5a0418f96ca16742b48b4e831b20b4419860304f23aec09e8ad88313002458e8b35166e05f475d8f79209d03ae0048b2f168e2ec4571857700822ab40ba80ea82b305545c78b9d073e2ab20aac1e307420e8c5c64137908a011c771813706b9052e5d683e1170104de7718137140a2dea09bcee3026e00241f08b331e2e2ac209bc54b170904a62cf86a481d73e844bf4047808e00c2027ca0d0bea2a0a024c7751415011e36a8f6a80630b54018804f17162ae41c48b9a806303ac5d9804f171600c43778047086e04a40248b51031a063c4e882111399012601880eb1766065402441298d861b645e68439175101260758bb300922f1c2bd8047086e013c5c5803100122ce437986f10dda1bbc4e789d11f8a14e45e5853b0aaa2de40a587a31022090c33586991799012602785eb02522e6a023c0eb1766013c5c58031026e05545e38571008e1fd420b815916a201240a6819502bb1bbc2fa89d082b312e425f877d08d2118436289f0808f28041b48b51008e1df458c4155826e03ac5d9804f171600c40048b390de61bc425c86ed097e15ec0ca89cf1f8a14e45e5853b0aaa2de40a587ef14022d443be8469016227c20a5c02b1d9e3bc40148629024504de0758bb3006206544e440eb809e2e2c0a5804f171603ac5d4838b0ad600c40048b390de212e437784bf026e2d442c3815510b6098c35c869915722f2c21b81831f2e3fbc41b41558de21bcc0278b8b01d62ea409b8b511f02161c1c58591006209f425c86ed097e2f3422f84390d46298452f86db0c821874317855f142a29645bc840f082611140fa82d514560a7c4e441378716002459c854302ee012409b8bcd1f1e3fbc80e41378092002459c8177071615ac2a185830b321a6c5b286ff105a090c7af845881d72ae401881370d8a27c45a880eb009e2e2c1c785990b06052e5e383e1173504de075804f171600c425c84bf179a2ae41c78137163211a42208821139206245a84137809e2e2c55c838f00122ce400e8bcd01d615ac2a185910dda1bbc09b8b5102b23eac34d87c902aa090c0a5881103d22f043d184170cbe196c778852b14da171c7914159871e00f40048b39003a3f220aac04f17160e3c0048b39003a15ac2a186ef02aa057433181591f2e3d84090415d83d2197c5194159835216443e4869b071e002459c801d0ad6150c37686630cba3e5c3f78ef1104e048c2e382071dba2f020aac6ed0dde29b43308a308297002459c86f30de21bb42ac91370c9a06a4204841f1e6a2de209bc0091672150c0278b8b00621bbc1308189071e15ac4e889b70cd619847f88f9681d7002459c81831571013e16a86f30de204dc0278bb30afe0162027c04f17360e8455c404f80122ce42a1813701d62ea40278bcd0062130c258814b163205640aa8b011b4e10842ad83db1e6105663cb8ef10c0620bc7ec904f16a22f2c2af837682ab002459c80270de21bb40918405040e2f2c3688f9e829703ac5d48137009e2f340188009167209a4227852d109e369c5e58b01209e3bdc2024137826e2b445cd8b7900122ce437984c309621bb41e481af07ae40f40d485e50bcd04de5bc8ab9072a2e6a075c04f179a12e416582d1097e11ac0758b79026e2c64231843d20ce2d4413d825514560e6455c413781d6013c5e681371f862eca09bc00916722de42a7802b00621bc437685690d460e5c09b81551ea62f2c580882f045e3b3c0148409234e06ba075c0eb0afe2ecc0a5804f01d616342bf8159009a2d440c88ab882b32f345d986a316a211ac25c82cb05a212fc58c846304f610f412a8a390cde057436d40eb88d6013c5e68009167212e425f80eb1766150c0ac8f8f105a180c0e58b1908c63f648338b508397013c07581590062013455c81910fc62d420c8c00916722f345d985431f1e20bc778801d0246081c4198279105a180c2b4846b006200ec1ef814f1602090c7f2802f0ca23b7c36d8109055505660758bb302970e8c55c40eb8de61bc402cc5550a71013e018827d009e2ecc1048a1300b20b5401886f10dda230414c915f179624f4758893a80b300c40278bb3049a2ea42c486f30de214e455c855507322de2027cab90f562c64018824d1752002459c801d030600e41d180590eae180c027869b13e208045a882432311013e018824d17521eac58c8009167200741d181830072016413c88330a862d947718b508063002459c8b67157205fc027803101d6052c5d9854302b206445c582910f562ea458c83a300720114821827916a220cc7c9859d0ace076c5e341918012412459c415980122ce40a58bb3006203ac55c81591dc641245c5415982962f340ac86dd17662d9c0048b39157205fc5a881970f860f743d1839b1de22de4400815d9fca2c020acc14b176600c40758ab900122ce48248b8b02ba05645d483a314c905760758b6700122ce455c817f16a2065c3d0415982b2052c5d9803101d62ae45b3858d06ee09a42af8b1916f2092c1cd8a2e82b3) (ReplayFast.packedGroup 6 0x2d5201cc0390062011c00482c309620b4425f805915422a6c0228aa900d616cc52286c704722acc10780890b0216bc2aa842b1546104450f4089956a002454d8aa105960b4454f827302e626b2035c04515522a8400486f105860b2c37682d1031601ac55980d70b5608dc2be857f1fca09cc6b6818680d72a7c554800915362a8437986f105860b2c168861d0d5a083c11c806b156a1aec2be8139143214e42aa8d8080d719641248273014a2842022c00915362a8416182d10da63694406818b04722acc54f8127041e01145108ab480b300e40188059068227ca02cc0390062011c035818b02e2002402c8b2b017a04a40448b34817b00241cf80048113002458e803b163e130c25c84b1097e02245908555017a2c8c8128137166d016601c8031008e01ac0c58171003a03ac09480c50272056402c8b6302962d3a02cc01d018a04e40ac82d1059609cc00482c3047201645ac8b43041e092450740598afe01643538101041e210a0accb61169a2f247908f7f0f8504e616582d10f5609c40224101969a052459e85550179016600e8b61167600ec30a86f30de23b3c7f6805916a5031600e86e702b204e45448b6116ae2d5459d8c3f0a9a15e402b87590eae3bc43018123024204040a783e30189056600e8b5917462df47de803d1ef904e600e8139170e2cfc0a5cfbd0f323c8209cc01d007a3dd43ac87571de23d7c7de901d169a2f2409bc6bb13ed04a601c80310dda1bbc363833881d71e9c01c8031008e1bb4377833900d616a405e406b9b4a16cc52286c700d603ac09487a7073e0e540e48b6c825316cc34d81370252272c0bf81751dc62cea09bc00905a20b0c11c8b59174605fc16b4129897e12e422f800905a20b0c11c812902fe26bc4e4820f179210e45c34129897e12e422f812916c62d5401e87468253002416882c3047210240948b61082a10445778b53005e2932094c6ed02fe26f44ef8bc900f22e1a075c00905a20b0c11c85b30d36130c25c84b10dda12fc5958b35166e0e7c075845f164600f421c8747142a18a453040eb8012130c25884bf03923eec2158b21103e0f5459883c714a501ae0048005148a369400e80eb0aaa07241e285af0b021e9c035817f02ea2cea035c2d10596160413984bf0972117c37789d1027227244db866b00d62e945b18b4f02ba45ea075c0eb02fe2d5a075c5b30d8e369400482d1058608e40758b8d172a47345b540eb897e12c421586ed16c226f45ac8b5307322a8206bc6c722bd02d62a885e0814b1694813405380122cdc1068afe808b1aec509403980122cbc0238b5b00622ab40bf801d00722d1c01d80450252014c5d886fd0f463bc47de8baf171e0e7c1ca8b9d16de1b240c44053968e0024597801d16b605fc37882cb0dde0b443d58589161e09c412386910d361acc0e28bae808b011c01c8b470012065c5ad8b2f155a05fc16582d107ba2ec402287ab161e09c47db4045808e02945ad403980122cbc556801d16b605fc37986f1016a2c3c01c80450eb23b3c7788fbd171e2ebc02983771f02052a029c009165e157c2ac8b6f22162eaa01ccaad016a04a401c867116dd00e61bb8b5b161e00e40048b2f003a05fc2af8baf1f7a014c3cf40b5955a02d43d5906706ee113c5ce80d7073e2e3a06bcbb116b62e743538009165e0b0c16880d716de157c11c8baf0dc2083c50c40d780122cbc0bf8149175e15645d580d7159102d65ad8129014b02940048b2f16b60b0c16880b51fca08e45d7820f120902d60048b2f16b60b0c16882371f9e2bda052caad170200f45b787e515920024597817f171e34bc7bd87fa80f300f41c68e9480bb00ec4bf4047806200243778159008e150c29e80eb203e2cc2023c18d006204dc02380b500f205640e5818f00ba00ec1218009014a066c417882d10663bc47af8279067e064423f8b368323002437786bf03221a4c21b8a01164a0074109419b8dda1bbc0cd40a582b200c409b8047016a01e40c681cb031e017437686ef014a20bc0cdc1af16c902960cd8159006204dc02380b500f206340e5818f00ba15b477880a5104d066e0188137008e02d403c8159031a072c0c7805d049e094c2b6827d0dce1bb437786090cba199c2ce8a6b14da274441686cb054a180c5468bc3148e3aec0e382e31eca0cb2052c031026e011c05a807902b206340e5818f00ba1bbc533856d00121b9c330859d105a20cc30182791d7617bc0cd8b9316662a2c00e81231e4604f417280a480bb090c0e580090dde2c745a5854303d2159c02e803d105e2cfc0c88b4f03c6209c2f68a6683c71bbc304865d0cce2d343658a6a839700240be81831639063e0c6815900f200c40238137016a002437686ef031e2ccc5a5833d0a8600ec37f869b0e65063e0c6815900f200c400486ed0dde063c01d81e303962cdc19e86bf0e65063e0ac8567031a01e409b80090de6130c25886ed163a007402e882f1de23c8c0d48abf1016063c5a441e980122c7400e85671775078e2b380090dde00ec0a78603105a413c0e58b35203e402c59841cb8dda1bbc2a186ff035f1a6c5a2418d82b201e40188047026e02d40048a9f15622a6c2a18177031a2a4a0c8c6bf0401063e2f285e0831b0734020822682b3011c5568047006201e409b8b47016a2eb40048b2f02ea00747d88ae280f3)) (q (ReplayFast.packedGroup 6 0xda21a7ca231ba60d3c6c4459382e637c22c7ce191ba605dc6c4458d9bd636dc0ba8c7a8af3211c86c8d7b02fa36f22b8c28d0b2515ae17a8c188ad33a243c3914b10061c3a242c3fb090a118a273c62f09ce02a488945678e5e0bcc782454b89d21c2a0b4c16908b61c62135c26b04ce0b6229fc085007e1cf229ec76700dd14ae41d884889ff0bfc8ec40dd801e003406e44dd879a152440590a10b9d131e1708f3c8987142433d872306461c7225fc28b078d12c62ee875f08520f6221dc29b087506be18681ae875b039c86e439387260eb2104c4e50411120618b885688ff0a6c2cd447d89d247da230c2150f81031639480c488b3175484a444d80122a6a222c2ef1d3509163ed824481df03a4077443b863644b2217c2cf098d10ae0de91ce88370a6c868441785fa1dba208c5091e4e063c0c3440f8a12061c38e44058a120bcc18c83dc87bf080c30d43dd8e4e062c3f643d58e4641021e7c4cf119d0f2618c872b1c710f1e398851486ff053c40d414b8e4a052a1bbc6ed23310da60118f5902410d8e26c91ee843309fc0fa821886bf134417091dc868b0b841a2435d84fa0aca19fc31b04f50cf6679817519c90ce62678170861f30c40bb8c6085af0b8426c80f085ab11cc83a42538c3a094a131c4dd04c50b4636286b704790b2e1fb814883970a640e541ab81c21f543eb85b70f0206ac8f842c38eaa26c2152c27f052b0b8c75386f68527133c148c2e3051617c43ef4273900e4392138c4f31e7909be26790d4835f03040d7426988f20222131c505090a148a12cc4cf0a29094e04c8e8e849f13d4388424d8d8a41c2125c4cf2121092627685e2844f1e144d8421384fe0aca108c4dd0926148a107cd550b423652104c63b22250806284918683d31ce476841e3a12e3c7a0e5c1531e15071e2878f63128907161e791d106c60dfc62841af88e2440a0cdd00501f9064618291ac831f06942e1418d9e0e3a2c402418b81ae1c720c4c4f10111061e34486850a7105c617187d10661057627a84cb0e9e21da0adc26508350566170858f1361055e3c08e8d1d3503ae2768c0b1af203ac8d541558f023a3487e8ea30ded053e74488048297141c270871d01ae1c7a0a4c4d50142183a0a0c01d02ea00ec748814e827313749078523096a3e9421741378afa185c29c412f8a0e1802094c7070956097438e412780be406480141018a660a6c0fd85350a5a421a075c2fd233a18e476885d30a71035e2c18ed10b7a3cca062c67d20f902f62de85850a71029617191be8113132c28a406ba1fa1dcc83440599c2a39ec1248dea80a7384c2208858808f1a5460c868e808b142433d8718807300e468b83e31c8500e61f083e71a0100c614d8f0a8057133c27a880e80530d0439a40018062000437686ef0a421fca000c0010072011c004802902022c7a014c0090302061454d400180d63b8c0158029011201ac01c8591008e002437984c30de212e425884bf01ae0004591856b008a014c2c585390a763eac4168f5f06d2010c56b4053897e130c00484b909622c8c02286f30de21bbc22f8a5f1392298c370855f1f0214e459981570bea2822022c009086e10e421d8b37052a2c0a000c047007201ac06b80290112002437986f1058612e437782d1097e150c022855f1fca14e411b85650b16167422f882f1de200044d78a1b142a048c0ad8027141e19ac57f40018072150c023806b01ae022437886f3005201142af85390aca16744188ee7105a3d7c4178ef10dda002416882c31fca08dc32a8409097e12e42c5845f0c3a00ac377805300b2407421c80011392298c530847d1e46055c26791f31412422c432405996aa0834578405380a62d8a022c0390a86011c03580d7005600a404481410b22002437986f1058612e437782d1097e08e402c855b0a7215942c5859d08be1b844168a5f139a29ac50c8f5f09f6056c0228f15145e10e4187825880b3002416882c3008e08e401c854300d6035c01580890b2201645ae8b83176e15ac7d5820f105e20b450c8ef11ebe1b840918f1500022c441b484370529016602380390a8601ac06b808900b201147d5882f1de2202c560820f159d016600482d10586011c11c8089142d00ae014808900d600e4023800916562d642a18181014a2df406b8fab105e3bc44008af51fca2e8c7de801d155100a6044806b0072011c05e8b6d1dc60024595802b16b206042a186f10dda2df406b8f4b1f56081c02c882f1d9e00a420486550ab22e7c75f8b8c817b02240358039008e00c405280bd0a86035c0628b5316d206047d5883304f23dd455140c5818a2d54075810183062a82075d0571541035e37884b90dde12fc34d885b025d03162a186f109721bbc25f86af0302052406b9057170e031401585430de21bb47678ef10052048c20482070caa15645c18ebf16f5035e2a186f109721bb425f8aa515663d2c7d58207105e3b3c77880291f8240fc20486550bd215643598aaf08be2ad42e6843914c103164178f8f17121acc42d40bd8012130c25c84b1097e2c7c5908b231536061482b40a59dc601aa044c03900d6022477185911bee2df2044c3a307163b8c552406b80720554023803900d61644004900680d70024044806b163d0226004818102f62c72035c18102ee2cea02ccb59041e2e8a022cb87041e) (ReplayFast.packedGroup 6 0xbe474f870686bb23e4433835d0e42170c39a84cd10e2252a39ac35d10ce1c8443d85c3915222d41ddc4cd0e690d7647c835d10ee219c480873f12910d764a2890110ce21dc18384f7099a145c40d8e8901fa02fc41187550fee14241ae867b101e011447685eb04260eec47583ef1fba0d942e1435d817e133428b88230eaa23ec8c188eb099a145c411875510ae1a3418f835d1f71215e47d851710461d5442b88ec9203219c43b84cd10f701fc8d948778e4222ba433c86711dd0116391804490cf1c8443340d581ca0c7c346850921a61bbc0fd8c19015a029c33a8f8b0b0e03543f948679246229442fc4cd10b70c440574803928a238c0c888948e43200c495810709e623e4266872111292166182911c900713cc083892b11e6200c4464857850a0aca428c2df10cd04fe85d8248805b04fc0168248909f121c7f040d381a60f4a130cf6f08ce0984232484d8a8603d20a0c5770281212641c8c82908f3a144dd48458c0240a470d40f788ca117c7df83fb01ed210e483889512320a06140894e9077142438a8468906f1f344604835899a132c5384831a36a23322e6c3b5075e15547b345c3895a11a22c9c36d00a1163e002858f188a05d46e5458f82fe3712209c8310b9a170a0bcc58f02f220c42c9817317f2104c61745939836104c5fb417982fe05e46ba8d271add163e2c785930b9a05d4620841317f5164e6e685931a6d163e2c78d288b27104c6e3458f9b06104c6be417b8b1e164c0bd81811af50e6e1cd87a7189e05f46e945938b2636f2419c78d1d121e04746881b10bd20c62e68c34905f0e0c1da443582be035421a482d89ea22d2413c2e905ce25f21cbc3a3072e314a410c2ef104102be03f80ae904321d44fc887a82630bd4098464b8c961f2240fc3fb08be01347f044a7894e09a2311c4e9238515d6311909080a715d40294811a13210421a3d12b068e44f2407c5090e46331a406c4d1099625e2405c35907b1202639186a88f87207441187550f85200e268872185c21d1a304c307230502be27b80ae8b5318242d4419d8e420ddc2c3819d0bfd17a640185e9121d200e2f48802900f035406680149007246c145890090030c2440d90791045195614d86548bdb12b47a245e98bda17a23fac2cd21051fce0fd827a8bab176c2ea85388803100400a47ef998634646f58c7b1b6e39d40ba8fa88f4f1e9c1cd47ed8c7a1d7a3f2c22306ed088600482208f9b36e41c987cd1c491f8e26784cd1291100e48f827f121903de256840301ed0ece78483b28707168c2d3853887030e0c1c047d19d7211623e4c357241510067c58060834f100430d40bb92d611e44aa408f86da0eba008c011001a02ea009c013011e069a19fc161067d09062f581d281e70b8407940c784ba47ea005c0c70482002a3e2c67321310d7e448835f12b91e163c289d48f870b8c3c48eec85872074411878905851f0629888348f5f1b7c52286e48f57171484647a9808e0b3433a47a7830a45123d1c6c704791e86184830314751d5e1838756801f003c1b04799866a111a3cac19f224d1df626f8775892e185223bc47712991dce17b81fb053621ac89c913f21751dbe1a8849f23c5011e85180468ecf17f48ae475d89a2263a3abc303133514ae80d852b0c551d4e0fd85b0801f003c2034701a0c61c043af4751856209da3a7c30905be1d4c2234427884e201c1344747860a3cfa39ac3f10bea474a398c7d51036219419782590d5a09ba128c3150dd6038c744878704a216da14cc1fb05322a1a38fc503062a0b7419887d50f0e1c44744900f07ce1cfa38cc78d10ea1c3c8a58659017e2142381c3551d011bfe27183591b25135e3bf881b10ca41a426b85168dfb190c89546f789ca3d0c38146e79e520f4a33fc67f147919a60ef86688d97080c84c43fd89ca1c1c38182bf0bae174484b81e307fa4262361c2f30e4e1c1a343c31f0d0e1c8235cc40121610a060fa82811d851a7e34f86f68d4f142c35346b787ce145a2dec723008a302c2c280eb85fe1c8c0228f050b7a03aa357c6af0491035e38a80d68d670d4425783d68d5f00bc7f2884d09fd1aae28483250d4f3ad408246a586060f1a351c4cf051646f43ef46a1a0e2114422e8e4484e7133c13987de8d2b14341ee468f8da21b5c3834671801a2132337cd4d07ce403a129ce8d0f0243f412987c6890b1414242466b8c921d7a307c4fd0c1d110e3a884428ccf10f4387465d8e5a418a32dc3230295189e755828b2379052631381488cab07ec86d45fd86a217f430e84af1e91194617f814a8c2f0b8c77646158a0e1ca4291460f8182110c4048795211d1816331830d01823cda12ac2f11f09050612a81408737386464181791be10e0e1cd8e37070639321cdc39b071e38aa2fec4e3190a02646c945f18ba214e22f6c2850502240a2f4c90904fe24b2206c4e10e150ade18482e314b6133c19786a70d5a10348ef41ad856e06b407945e785be47721eec31905e613a41ee45e5887a10e46af45e3850624822e6c5cd188e05d46c145cd82e605e461045c39aea05fc6e645b58e561c6a2d5c729138916a686b81228b4b150c2cc44a9899e11ec27983f309521f7a2d0c67b2135167e61d81831bdd1676612859d1bda05d463e459d830605dc61c42c9859212ec38f459b80d21ebc775459980be))) (q (q (ReplayFast.packedGroup 6 0x76c87c42d385a60e5c1cc42d387220e741cf8c56832b065415842c998da39941c58c5c858f47d463541b590c600120ced0850ba61f92046c08d1f05062e2ee82fd0382068416982c703c213a442e8529182e116c0ce4165896612ec0c582c8823713b427f91c3045e1a2c0b2874080f742dc4024075831e188a034c19905ca06d4034900f0b96046c03d80750e91077e0ef8ec4816f3e6c05b909882a7054c29c43fd854207ec17981ef0d05078e32283fd0ba2175c319909903c51f2627491e10c46191c2fc8a4883970a6c0e541e985f247f40f4416185f20c8c32381608c8b3ddc1fe86f70c8a17e40f146fb8a1a17442eb870b149241c484c86fb1df51a1e0c986868f670f641ed8359077e00520e5c63d03f61a040e546b98f6617442eb8811030e18d435c47b389d247847bb86230c8e17e4208409d8c8a1f22005c09d00151e162eb91c282c318d406b90991e16063c0b08e9e81af13a406b818f212d031e191872322f2031c78282bf0f0a42640c785388f0b1c8c3168f2e818f14cc2fc80c68e1717442eb90968d3f175c311402d85fe13b4655802c8cc31a7c402465b8612209226cc6fb10f103ce26c80f281d70b8407545bb83fe14e22cdc31f2329154e14591b08a5343c42a985ac88e30fdc2388148882f21fc0608886865b0a34196414b85f2052a0a9c31b02a60a7c340919086c7221c141888085af1c2c498415585de05520d8c8cf05062472085c74f129503ae8b38289202d01a603481b11dd501964af8115112601944a2892b11c60b5c1b18a1d018a241c48c830304fe03ac83f889481d70d8c0628919143a241c392810b181622bc0ef80eb0fc2255a1b1c72511c62514270896306c623e41828113112a166c83f85c505163b4417c890686c7238c4a2865b05f20bfc4838895051614a442d432b83ca232a16bc92b12ce0c244718945022646b444a4237920e0a644654067861246b2032c89303c207ac49588cb11f20c140328a1d0f6618ec483894f05120b7419587d70f02459c4824065928a08dc3928967120a23e44b1892b1196275c3ea8787060a16ec3eb87811d120a341b182d700ce019442d914b201e1c3c042807b0cc2002a11bc9450226232c4958963051a23e4182889505c20cac3ea87d70f0e1e0416b8099046e111c4b34237919624ac4b1828d11f20c1444a82e106561f5474482fd09c23b44436814b082e246415782c5115e423c4ab81bd04c608dc421470b90e223ba2ecc6610f09154e17e85d90aa61c2a1ccce2f1ca60e64636497d8562144c1574381870223024b0c54316ca008c81a4949800a31bc0c18e5e9287222449280a1120523861db857f075d015601b8054912725f44a18961129225fc47083330222224a4bfc1ed129125f608a894992ca257c4a4894480d7021403549798c4a0a2c88649499256216c4a481e111f925264718333120b044c44a48fd831a23e2454c67b0b5521ae0f088fc90b7043c4574855817e1212428c96d218624723cac3030e411d4e267919e8cfb0a5c395867d1f5a45ac2e084808ceb19f484d85410b0e07ec073831f0dde19d2272c4e50c92454a398c30d0cc63cda397c29b0ea51a7e7458850863b3e0c11e413385ea039c18e829b03f621ac8a68239218204cc11086810d3d120681485ff0b0e120231cc68b229d174e0db89fa87e31b5c36a8dae82530bd4391863d20de18e42e9812886ef0fc442d425183f60c740738377033e0bd486082508d3f1e5478e468390aa18f443c4251853618f4099914d0d02449c7dc41ad861210d417190bf04a206b480444358faa4472057c0af12890ade171830909ea296c15b87310fae1e1c746869f23bd0336341831b01ca0bdc14d810103f643ec23d8435209614e4066843b223644d400a823903460882261c73b0ef508c639787e6815f130c057810703c213cc118881d0f02248a261c4c3115d217e88e889e8987217c45481c709ee1334057851710461d544828949098607944958307223a23944eb88b69293133427b8517103a3a3440b485f92ce217c454890510461d5418a88e3223a24aa491c8e31dd62252482c1e1015d22a60f380ae90bf13dc26681c70a2d170e184911c8a270c6c7c241cb8396454a26bc4ed1816077c2e144c982be02a223dc29b1e8d101617784cd09ad0c2e185814323510d7623d8512836b3bac03481b4821324144c240af90be23cc084885f06ba02bc26484cf14ee101453c40af90be0d74057810d115102be18881c7015d042642f835d11e6248c2688871115204244464923862617d40e38f2c920b46844c0490180c6051247dc5f507e63cb242fc1c710bd23ae472847911b921ee2798ec90461217e42f921306b9217e42f88f890a7150c1c780f4902f238c40b89648feb143c90647a791fe201445a46bd90a624ec23c89328d6709f43d3426189c61aca118c4cd0d79049e00c812682cf09840b34221846208822e7c2f50fe90626236818884ab0c5c12a4267879a173a049c2670125209e16e882683970c6c0e54101863604020d5c2eb0355055e177815682531c8c094424585be09120cdc3070335146e27a851a90ef0bbc4fe45cf8a92173a433c305060e266242bc30312311cd626787348e7f01fc77e473585c60f1a1aec35d12891c8626882e1078d0d761f8835c83a307441f381ce8b87) (ReplayFast.packedGroup 6 0x55444a41f3815e14241ee896480c70c444c5896500c623ac39f4063931601fc17681990dd20c4427b80e305e203fc3c687910f021d143da81f3112a16c487e827523e20a5c0318a368ac3021c4574377899a0dda2a2c2ef09ee3bf46c285151d9201aa13ac2ef1065064626784d11131051626784cb12a5018e74687c72012151437480210622038c0cc80630e8a171c0e7860b0289062e26784d112dd035606a8956829f133c3ae40d5815e021c47c80d5125622bc0c585b721f60be431e87ed0b72152c2eb85d10a72053c0c8830521f615841ae82748317021c47c80d5125622bc0c585b7831a25920c5d11705ee43ec47c863d0b72152c2eb85d10a7215842db84cb031516de4388a808ac311ac3fa823586d620ba0a7c235029e01fc4c184cd1ce108d6268818b80fe39c20a7c80500fe3a2473887d5099621644c4866b12e9035604388f91dae15840a7895707fe03540c588050f1a3a344b2894f20da258a0c5c3ff06221e3c8d7873e81ab0bdc05790a50a1e0cdc2ee875f01aa07ac2e7822f046a062c465414f829e1582240c4cb1e7a0b7c46f414f89020ffc18884f7029e160e3ea881b223a23ac04489fe89030ffc27b837f09011586456856107fe46e445285831e0e22ca2c1c7db0fa613cc044856f84b229fa2b0c2f70a1e02bc8528561066e17743af85cf03d603541178235031622722b0c3ff237226742b087db0fa6268427980888ac30c1442f4481949609a4528447f8e5e1c62135c47f22e2150433e84bb04d5111617184cf084b11b432b426f860e0b8c27b84cf04b200ac2b086b1103a20042e48e8d0ade1884137435d81320d12035c03f00d603c2005c2eb23e2018c0788021001508c62748230869b1b9c706909a801f003c1e8432989c61e0474690fd0f8e402404c861d0b8a0f6c25e832886731eac804432989c61dbc21942558902170412a432592462512141c4750bdd021e0438271821a24aa128c4f307e60d72125c91b084a24520e8c40b121d067e0868930833b11b44aa417188d611cc2fe893e826711ac3b34087810e241a098c3590d5502ae04b80ab012a40b2043c08711f1042e40e834c81e713441a6408781e6041c44a8087021604a427883cc825302bc4ab410b815e3b62043c0871db21112043c08702160c141948171025213cc0fc412989a20c14235825104e1021e08583250dde1a6c19480e70a1e1cec3bc90710b06021c17a87a920e21de42c1850d064a1bbc07386450d0a175442281eb0a5e06841e9813108ba11442e6836107b1021e08583290a1e1a6c39d8305010e1dec279812903f1021e08583290a1e1a6c39d90710ef2160c043877682531a6c2358475183e31242fe895a810f042c88380af05c21344070830509e607e4235847904a2254c46e89150dd210d40cc82850f620d148f2824b067216dc8f7802103a2151430f85c7010e2402085c69b0652143c0858739102604a40578c49020e259c4c090930cbe255a094c10b06521a6c287873920c6067a085c107112a259c26882b712c903ce08580f3026604a44b141718ebe19240f5819d02520c9488382af02e106762ee810707a602341ec41718bba1d7c073819c826703cc4b182f90c7a1c8c3828779223e19a2079c133020e259444a80af060a255c4a284f101e504ce0b882f5064a1bbc19480e70a1e04cc39d877920e2160c3d491071dca07ac19482af1236233414190ea82672594099867503d6196c182891912ae232c4f284f120e6443443b8735068a18744a784730132422449c465b8a1a1bbc073867b0b42196c4a78f0709e621da0b8c17112c5191677f83bd108905c60b88107100505c6083889512ca13cc341864305c213441828171068a3cf42e280990c891a0e17084d1060a42441a28f3d0ccb10544a7465b9dfe1bf4244881f0a5713e482e40c98192025a222c4f3079b0c140fc42518a1a1bbc0738eff077e1aac05986fe8217042c1288966866f13a42ee81e884a3067c083889512c60b843f68251015e24644ab852b049f07ac465419f92ce051e3a788e281e70b8426880f302e20f3479f410b8216259a030c19f00c1042e0858133820e2252085c10b12ca051c05784f505ea25144b18957080a1e1c205891902661cbc321881d066e253a0a3c10b12ca13d426881a9060a0f0422285f5049e20840a38956888b13d4223887510421e04746894f12c60eee27184448217041c085819191061d3c44d410b92ee196c08588db077623a2085c1910215196e26883050cb613cc47388e9088e17d441086b11e5a237423583f30bfa236232dc4d1060a21641a280990f3225b4279909102e221dc79e861d0b8a2554322c46b0f7d18ce39c88128be7133c15b45ef8cbe3caa2e9c50f1026126c6248e5a84e3238c4a782df08f209c20a2c087028914ae141865a898f19dc8b6414785c613c4198909106721f543c38545028e1c44332852a85cb25dc4c58f3c82530c9409442758c8644920fcc4d1098d07de27487e680d3140c375831103320b94775877f1d121e1c2db914b03e607e40fb80bf04ea196438985f30bde01a2095c4db0dd210d4095917f23dd172e18380ea8a5305f466b44b38742049a22dc49506a23d241de83d9226e09821abc3d91e1e0d5c82642c785a60b1a1cbc005073e0e74611438b8ef2426c35d873a85fb)) (q (ReplayFast.packedGroup 6 0xfc07f915d093e0c6201fc50f0936312418c4035820e081c03181e5078202dc0218437040e018c19080f901ce070c28780cf020a12ac25b84b903be115489f83db07ae2a7401f8813012e3d241ac8f9922ba127c2d980151cea330c63d8e5b1b6e39bc01a8ff6807f10dc287849b18920ca46b48d19198631ec40e803f0032017c3c080810ed61d943a1806f00da021417584d101e1077e21b820700c6070c34981e703c20abc1ed83d70ab60a5c4098f490bc2077c2998370852f10dc349850f0936312414b40cf816e010c21b820700c6143c0678813066e078489f912701660d6407f849f1b390cde06780b7008610dc10380630d26079c15781e1102603e40e1850f01fe457424f80591d9a0c6207fc0ff009a0cda067c0b7008610dc10380630a1e126c6248d190676033c89f8341224d0d2e1aa83d88683396c381837307c6391219dc0b7008610dc624850f093603e4103806303861a4c08682af052f016421b8c490a1e126c750831883bf10dc28781de849711d44b141dfa2ba127c6b48e45088239ea0b0c7e3038e053e28b881d0f020c9205bc20700c6079405b850f0052010c21b820700c6053c1e983410e760be40ef810702c1077e073897d2076075c84d41618a1e0d040f0873b07a60bf4014832102c20b340fd81ff03fa077406e911921321c5432381c7049645240ef90230ab6163c1d888368497143c24d8c491e9a31ac7028ddf1cb2395c4158d4082c30be419080e720960b6427281d722a2426c31c80dc829f143c1a08738816f143c0218437040e018c1a081e50e761ce401484e905f20c841e982fd029e19248a4847d0cd602dc37d81dd055e0b348a9414f87a60bf428682f90642039c0a7904b05b20eb4083829703ae175c26c8a49055d053e27482cd03fe10bc0ee83bd0bf21e1484c40cb89d207ec0b0915280870434083824b0086032c0a7892712b2256c15b895c866f0d447a483d906f20ef429685e085e30c848ad810481ff0d447a483d9077a1f042f0852d0aa24752065c50f0e76081c031832101f2039c0e1850b015e444488380d1019644fc35381e105e2062c0f282af01fe117476680590d7a20c41b5835507363b141ec40599a32330c73d8deb00b2017c02085770eda054207fc50f0e7603fc35e831885e3081c03180af03c2143c22781e501fe00042508eff09c61ecc0598359077a44dc76a40ff86aa0f6489483b08087143c125873b020e081c031804303c20bc44a080ff11210bc6125820700c6143c39d804307a641c479482f11dc20c6668c8e4507c6396a178c20700c6143c125873b0086126c24f835103c20f4c8388f290ef20f642fb85f90f82193c8ea404387a641c479487790bee0c840e180af08a2115c0c383c10a76192c89f86a7002e0d6c02183af0d79010e83883d308a203e43508d19198638d4021805f01021dac76783a70695092e1258956852f07841e9850d09d20be419091e11eee191c31a8e9f0f92426406e909b1e9a162c0ee82cd03ca0abc898426b809a0d32125c2f9020e081c03183210a1e02bc35c84e90e7218cc0f483370e0e174474f913f0d4e092c23586bd06aa2382125d10712ce13d412588570b0607e43c3899107ca2462125c80d14a23a14514418b87f63b6a0b2d13f0d4d050e21b8c49094a133441a860512250426298852d0d31018e04388f900c6171c0b281430212062c08882f1115e25944b3847f1129062e27881110322062c457885104962254235847304d617f42e084051d1209d6847891884d724fc8618910821308c434e91a10212062c0f683fc831709d4236824b115d050e21b826b01b61cac18c81ef21c622bc48c80c11aba050c46541658b8e018c47c80870316059414b4133832204ca14bc8af06220a5c088819112ce0a0c4b142978bde10dc08888af18920a5c40d8329831241d44474297852e07ec18b8e8906761e9a0b2c18b0b8e018c278843711f2021c0b28111115e06441bf82ef9dc21452176c8171289095645985b110fd05963938165038e174a0c5c5c700c623e4043818b04a909d617688aa84ab0444457889509a2092c23a891b218625aa125c31104ea36120c5c5c700c610dc47c808704aa062c3f188af0622092c204811105de03047708d8484970444125418b8b8e018c47c80870222062c188824b08120bbc84780c11d12206c2298133094a133c288873112d10bbe48d891d110e11d42678544849710dc624856f1316361440e841701823a34125891c8317044427884370a1e22c40c588b310fe4394177881d084e0ca44554255886e036c287872704aa126c6248d6904ea22ba099c4f1086e439428a89690266225a229c4f108a6145c26789688adf06242788437189215ba168c4990d820b443f883b107b20de40068cb284d70bc4377826a8bdf0d0440942558e4e204a0b2c3190dde0bc4274872702ca356c12a870b0e35173e48790c31261172617b90a48b8f018c47c80870a1e045c1ff88af0622253c265846d0e7d170648990c3129516de265846d03e50bb648a90c312a909d6060891883e713c428a8d85104603043aa890f0fd6235a07fc8df0666256a031c06312ad0356770873e80d701ac07e406381aa158447c806310e2259a031c11103da07cc05783c90a120f7403184e307f601fc267831109ee03fc77e878d08d6) (ReplayFast.packedGroup 6 0x232c04080b5020a0d3c0ed8123240a169c1d586cd07b242bc2e2802a824733e44d28e02820b00d4287820700c6039c044802f083607ec32a829b06420164080913906f207dc08688cb0102169c00487f107b217143e08d5100570b6c05a898b005613c4194881d1d1a1be449782e50612259a015c95b00562572040d0ed03620e6c0408ee9093208cc3d740f9893216bc32087ae81031fc41d8405983f60c8407382f70ee6412c21d402f820e00d402c82a3011207dc07c820700c6070c08281e90db204d401780b51cf234646db8cc318f61534011805f006e02043b581a51de2163409141a59d9a076c72283ed1ce902d60b68956805f0a8c09a81e10642444406880cf04d60b3416081a5047e00bc05a83d883d3081c031803500b20a8c04481f7026a232c0efc5791d9a06c209ac1e10fe204d481183d8836315e40ed81b117ea31a41f68c86836306c47268d1f07da39fa0d8c18319d2367c1f68dc0826b078419080e7043608943f88135209617841ec4105840e018c01a805905420784151827d011207dc19080e70c3a190431886d1045208b410f86cf209644dc29c885d020a077c1bd83b51fa616141b581b10fdd077e4c580011dd215e410e41b18a1e24a48e2816d11221e84886416d88da253a02cc20700c6079402c4165925e43f444440cf8642059202cc107040e018c0f08035011207dc1038063064201640678105222212ac0b6810303d2042e16682c1021505b61038063064200d40448059019e041427784ab222207dc4c586e50dba11ac0848515103a07f42c5915b02da1fc48aa823c819f033c0d880dd1e9a077a0d8c1f70642034489f86a7036209ae14b816d03ba193c1a583ca83630b34160914c819f1b9436e8451021203740674059840e018c01a8089021a07dc4c583210386143c30e826b0d6a1b3402c81b1222224a48e291c712cd06c613582f1006a02240fb898b040e018c01a861d011204340fb821d0642039c1a782330fe21e2c1ec904b226d01664c580f900b2041427781b080b30164178c04b1e3109ae01a8631040e018c04483210a1e09ac88882f108d6232437186990b160e6a178c20700c60c84135810509de00d430e8089021a07dc4c581b18a2a20744118e8d0eaa06c44bd888712ee0d8c8b241fd840e018c0fe81dd1d7a21720fec2cd05820e6c0fe426b806a02240fb826b00b61b8c235861d021a262c175881d1d1a06c4279889b11120c2417241b18f8e06c2175c51509ea259a0d8c92f12da06c42ab41fd83fa25ca135c0350c3a022408681f713160e6c10ec8bf11a2471c46741fd8b62233a0f4c1dd052e05b4006915503bf3ce411e410ba39642ba081c57b0c9e0f2c24185fb0dbe0eac28c40cf9e9a177a046c10d0e6e18f40f48cb30479022601a820700c6143c0868089011a14342a081db0b35023614d81fb03c21cdc17c84e903d2079426c4089840e018c0f0810d006a143c04485b9011a033c327838a819f081c031913f01120f4c0f282fd011a041c01a85b90dde0784086832101ce143c08186d721ee075c88a8f9920720edc01986a704d6033a081c0350b72262c1e9820700c60c8408180dd19663d3411e89fb0c823af40ee4103a27e16e4190867b043a1a9c08185f7222a00cc89b8c1701321b844b9846b016f27d4078878102150236103806301120f4c01a81e1021a041c0f283d905fa44fc3f8808d0206037413581df016e1b543d141df8fe23a4c11e84f30fea09f41f88973117a1e5445f4103864243ec10e86a706b64262067c50f0932033c49c40b7876a0ec436b86c9219d0226103806303c2043401a83210a1e1cdc17c84e903d2175c0f28089016e1b542d78297059a136205bc20700c6143c086873709d207a405b808903be0c8401a81e103ca040c08381d104fa1fd41a041dfa0d60bc4338837283a318f417c84d90dc20b340ff8f9b0d32162c0ee4089840e018c0f2850f021a1cdc27481e90ba20be40f0803501121b541c181ff09b10226287820700c60c8401a81e1021a1cdc27481e903ca02dc08185d70c7a0be408383b5076e3a8482987f103ba0b3485981df047e09f4082809909de022449482b303a21f54236819d0f0e102c48a408984fa0fc44e082b30fae1f6c3c087d31d0e0ca40448986820713a431e82f90dda041c36b86d3093213640ff81fd080e040c08284b707ae1fc418e410381ce040c88c83d1076102de287810d0e6e13a40f485d70ba2041c01a90fb0a720bac13e86d70daa45043fa80b712560acc25187da868302dc19dc3f31cc90bae287810d0e6e13a40f485d10bae00d487d85390cfe081c03183212222142c0f286ed0c7a0be40f0810701ce136416682970dc211ac2478449089e0f4419b888b124224fc1758556866f0fcc3e642eb9182178c48842978b460f2c2c081dc83bf03747a6813b047d07464ae889109a20562067d1d108e611da05bc88b1242155c49f409791ae102c474404783a224c2021c46d08e624ca01fc9c71a1900d602383ff006a02dc0218097049600fa04bc035008613c405b804710261f8c2358515103a1e04103806303c20c92042c39b1e720d3a036c88111863bac45b4047806a02dc02184370a1e126c624803f838e396a01ac0b7008610dc10380630642039c28780350ef241c41e981d70bf21b9c02382f905ea)))) (q (q (q (ReplayFast.packedGroup 6 0x216042830712ba16dc4aa40ad8a1e0ffc01490fb0a7224ac48c88e312ce253c16f84cb10020bac2358235241902ae01588ae8113430c4b340858b9e249a01fc029046200ac76b4029805200fc3f1812900b6207474682ec807300ac287803880b713c405782ee807f00fc0fd820700c60c6c04b802905f21bb4057802b0a1e045c07284ed07fe144c8258c490936068c26b873903ca3ba4124813f015a046c02d902b1b5e227445b80af189224ac16f865700db132c4a7403f812e00a4015850f022e0ffc0578c49007e22bc0a1804b83e6011e183830d121d00fe05788ad124e253427b8757090100a6015820700c6143c01483ff03ce045a014c029040e018c89f83c10056143c01f81e7022e03b417b8611214a42ec0af81e5008e128435e85b31cb631ec02583a11cdd011e287837b008e126c624804b9986346463d8127010a08ac2c64047900e164a01fc029040e018c015850f012e045c308803f0936312406d8d191ad2079415781a51c2a02147aa8dea807f081c031913f0a1e00ac04b811705ee429485d861101da00a41e0803f064643bc28485f70bf21c7434281e503b60abc0428831008e12842d98cc31a32396c63d84b31cdd011e284836d23aa01b42e6403f840e018c89f850f0056025c08b82f7214a42ec01f846b23721af405d91af09ee0db418a851b0b0500fe103806303ca081c031850f0056025c08b80ed00520f04157803f094216cc70a8cc31a32396c63d8e6f034a37a4259403f805600a404b850f022e081c031913f05ee429485d82af0c2203941b6803f03b2075402581632146088434884650112077c46284cb019100fe1578593010a02fc46284cb132e36144ec830d136900a6287802b00520ffc01cc097022d00a6014820700c6312428780b503ce1ce2014c20700c6079410380630a1e02cc023820700c602ac191850f016e126c014802b05f21c9c04980cb022e035c0728611214a144c09d822f034642a40af87f3009a03e401c803e808f081c03181e5005602dc06d80ab040e018c28781e70e76045c1578249227e04fc17c84e90126039430890ad01f2063c06e804702c616ea06ec18f227e04fc191805101ba077474f90b281f30c8c84c81d72145037627485f90b120dbc79386af22b5033e0e288c0819327ac42389e6816f143c1038063015602d635c80b383ce1cea055c50f0e72025e10381e700c5024e296852f0d3d02361ec80bd076101b603690f2811309b4036c3ab0aa20f62025c04b01263b7c898405ba04604ec29691c2808f136489891c302c642ea01ac1fb0a26002411c402f840e0784031402b840e018c0f08035005600bc083804700da0be41ea4047805e041c03a820700c6079401a810d025213c402d829b038e011a02dc20700c607940158107005e043403a812909e2071c0b0805b03f6139203ac4d1099a2232017c20700c600d4086802b0c860c84073850f00ea00bc37785b921ee03740eb90390862478c7cc8f0e805f081c0318321005600d4321808900ea0a6c067827d03ca041c08684f3012e098404686d51e7207dc01781e5016a34640d2858c805f23040178473118d023603a80ab040e018c01a802b0112190c14d809704c2143c08687370db6112c0f2808d016502ae1038063064200ac01a8643011201d414d809704c202ac06781e5020e0434204869b05f2204c8a4847d0ba21afc81186370a7202d40f2913f002a058c6d788c107e600146358e57197e39642a680190b5102d649c8473124e03241af40b39182231c239833a812f081c031803509e60a6c13e81e5021a11ac36b86d903ee00bc046c1e5026a077a017c3cf005d01d61038063006a00ac0f28089021a190c190808d019e01d42dc83d305fa03fc04b87af016618dc84d8f0d0bf2193c1ab40b38c8619e4339871506ae077481190b2812f16e4083864308d61e9404b87f1084208f204bc3d914ea408c04c8c17079e02dc4b940819e4a207203ac20700c600ac01a8643011a0794044810d0642143c040809702160a5c13087af07963fe403a8736812f190c372873703a24522040c20700c60c8401580350c86022404680cf03ca1254040810b1e720a5c11e8ff908420f62046c0b506b202cc53a4081840e018c190802b006a190c04480cf03ca138c086850f011a1cdc04086dd021204ec11e90b3084207742c586990f820f62046c20700c60c8401580350c860224067849503ca138c28782f91026452423e85d109b21dc40469023059a07fc2108539012e03e4771858503b9025e60b8163012d03e619b88c081bb1b5c12640cf89c60d6405980dd228e10ca064c3f314b902d60fd80c92272025e89f80148103040c04040898912062c067408189061b72036c4f302c100ae083820700c600ac0e381e109e626040a7405b815e011c1af8926808f145c40d881d0f0e1e0404b806d09e2145c411875510361e1c02390730bce247a02cc3891c8100be28a88230eaa0acc45f402b806a081c03183210a1e02240fb802b21c21aa4855877920e217e484c86e70c8202c408381e107a603747a690cb00b60b4437281350af2232418c402b840e018c0f2820700c6143c0738035011200bc0fd829b2272040432a841b06f2232c04080f90a1e081c03180e7006a0224017841b03f6195414d8059020244e41bc81f7021a) (ReplayFast.packedGroup 6 0x64444c816301923482017c96312ca133c017805b0a1e09cc312808905220a9408388ad0986228a044c05b125501a602d8089125d00be02d850f032203544448153112e226403488910c4a0a2c017868d052a221a06ac05b01c201d407680730162037431388e501aa040448d40ed8a1e016c03a802f0cb2209c49789690162256c1e99107017e24743ff87bd105103768c6892d124a09cc2548927068e248206ac0d312b103261288099227a24f203ac05b1dad01a603a888880b7079c02d406380d2259202dc05b00c6241a02dd21701ba016c8d083c901da081c39382f300e607bc437856709d21c248d185350cf21b0c2e285b50c3a17ac7f4905b026a03244a7405b81ba035434a805a81ab037403983dd0a12134447c80d5115d03760f6810d01ba1cac0b040dd822200a448388af11f2238c12088f902c20f2438d8fad0cb2225417388af12ca255c05e80dd0f1a0ae40cc878904ae235a06ec9650dd20c4406e891882c722644b480ab12a5058608888950052241c45788f9100a258c759896481ab0c4406a4153913209cc44b414f9a22334c2208cfe81bb038c06e41438142231209ac8f7131a04d414e8c17118d04d646388df03320b9c08c81b30f5a1ec4185891681df175c2e8818681b3085c69040cf92c611c44a740c988da0b2a05ed08f100a23b2046d12305fe429408d801101b2302c2e88d790ab209743169063005a13b4376831f1f5a03bc7f480bd1f223c2413b808d053e1a3c6d780ce81673d241a88495077a18bc25740b18276041c13880c9029204d4081827300e622544a7896301c2078447180b31232215c05840b38166138c1e9913f03ca449c465835913b61f5c3c08e8d21fa0ce48c941358192133c2788073112a23e48c68305026a253c09683f3028609620a4c10704e2032444a810309e201cc4b3894f061204b412c82d5028711ac09fc5fd127104ce44a8967061221f422388f88193041c0648965012b1434073843700e613a409980c722fa1c8c84e87790a6e3ae4203809507a504ce21b8ee100e61a54495889520ea208c3aa896302530a2c15940c9820e0434064896500e604a4498889b026611ac239819d027e24fa099c4f120ea208c3aa83cd13b623fc0f288d0825301cc21b812908d611cc23681332392248409fc63b04c104ce184889500e6253c49c863b02570d74844412992560c2427881f911290326064893112d6226c23a828b0217476c83a40c99256165c4b140af85ae2292044c2dd12d222cc03f812a810b01cc03a8085020609cc4a888b10f8604ca042c96911660c1c085407590fe2264149889680e7251405781e7027d01a6139896280b702bc0f380af00d21c9c088805b03da01cc064807f1a2501a605781e700b604a40348089123101a6057812900ea018c02d8317053a04440f6889511f2259c4a280e3120e01a44714075827e02bc02d8085022201d209fc05b06ee23e2042c94b010a251a057c0af125504ee0148906815f00a402d8907128a0b742668073149d019e14488ca80b722bc08688af020e143c08b80290276241c49580af12ae07840338945112a01d4471832506661e044b287d7103a084c02d91731231019e0f08895128a259c03388e28277158449580af12ae0b7403a84f111f20c140398f3e826b0b743a340c991e6221406488d2825b0b9c40e918b1045042e17384d1021504ae27b83070aa501de1f4807d00ee1f2c3a6843f0c1a0fe2093d1831d3235aa074c46b05a501ce0e3806480c7081c031407189a615d2009c0e90025000e039800300e1048e17384cb0142020627b80810a29042e278810a82370bfc1ea410b88ea12fa084c2ff181617448b44105860e0b7c88e8a4f0197032c3ea41038a8e0622080c303016103fe3bf8781019647a207cc4d10bcd03760fa82bb211d033618988fa81973a243c3866e819321ec77540bb94ce21c450540b79d121e1c333914a81630b840fa80b0807f09fc01f40b5863e09ea059c0b30c7e426a059c63f083102c613f812a815b099433640aba2ce1e0440e8479094e0522053c40b066a084a04bc2df0659012e23a804a81270b7c32b4085862a0a0a025c30d018218142528d84807f03040cd403980722124627403980721eec6c4403982fe20e46de403589ee20b2017c73b20e100a60178028806322c433188a2805722b423988a6805300ac014803f0062025c0948965128a22bc49588e3102e0ccc2228865112a253c74487b704e900c601c80ab012e0ffc01a892b129e00c42228956806300e404b83ff015600fc01a894f09961724053861105ee0394014895b238a00c402540358072143c04b85c9014e0ffc05584f70c2213ac01f8029040e018c87d80cd12ca011c49588e312320b8c89f8015006a259c33d808503361cd405f846b218e4832042c1e513c900d6171894f086e1a6c28790bf04de1d4c235920d0b8a0db41ed83b5077a0e0a018c20700c6143c18d81fb0536412c21d80350472068c00a815f177a150401880bf0e6e196434080b107363ebc09689ec807f081c031802b005200fc0578039224202144ab8919011222ba042c63d09fe039417c831b03f60a6c11c904b0aba040414d81fb0c7a0be40a990ae807f00a431e82f9040e018c2dc823109d2024c2a585d1039600fc1ff80ab015a021448c90c312ad)) (q (ReplayFast.packedGroup 6 0xaa031c92b009600bc02181e1006a092c4ab910712c6238c457916f019603e2022c92b009600bc1848035005a143c0b68063012a253201ac04300d2019c01a804b00ea079c27a84d10a2a20743c091671d1a01cc008804500da1f7c3c481490aae249449383bb125901d602181e70096134401a84f50a2a20743c08d210132459c411875510361e1c03480751d0a102c109892d124a082449340758086078427a84d10a2a208c3aa890f0b86235a01ac06900ce00d417384d10022247c45a810d09e624c420186a480cf00bc02584f701c6134417381230102145404f809b00ce206a036c8a5058622ca034c043005e13d402580e109a2145440d881d0f02459c690809f0136019c411875503c2079c00880690292441c49385c311bd01a645285c3113d019e3c38e890dd6403c8a58d4d00ee1c3a031d107022d012e0168894808b24bc48e827f0aad00d6022802d805a041c457402d80ce00b40178029120e1c7c4b2402d820e22bc014804300e6078401680350096241c471895700d224e41f9800502320caa025c06d005e019c02181e1020a238a01ac0b1115e018c0398029006a010c025806703c2037c22d893908e6195c267896480cf04444954063816222bc014890700e600bc02181e1009600d431d8111005200b486182ff227e0924054892b00b6410448c81e502be232c4ed87d507e215a202dc31500e611ac23980b704c210d446c404b805e010c0f0811100da00a4495804b08da109404982dd11a9012e18a88dd012602dc21a4035802200d408880290096242c48689090be6240a025c1070222012c02d88b1125a1c7c4b4405b8222012c031805b00ce0c24093896480cf0444039892f124e01a4254892080b713d40a2805b05ba0c2414582b7078e11e44a9405b925e46bc0ae892480970444008896d12d624c41498107116900d609d82ff09da010c008850f00e644fc08890a5020e00d4017804b01521ce46bc8109084610a449589630612010c03982070516460c3ea87871772079432c88e107ae0ac425b8e15103e307a025c02f0022041c01a81111256258c184808f2305010e47c80670096016c0218087010a01d40218087002204ca03ac043010e016c025808500e602240a3807512c902260468088812b02841a2408d80b6010c043844710ea1e048b3894e8113012c44a40858626081c44485f5088e01cc26886b110ea033423587811242348404c913b1285016e02d8011033e010a02dc0730022010c043805b0096226c8c6895509c60c14093812d12d602144ae817120e90216021808705d2081c00883fb02ae12243eb87d908060cba02dc04b0086021c008807312da226c268805b00ce24c4182807511d221643ed834502921f4c04c895d227a082449f825112d501d6008850f0e01019e086804280b70044025889b0086021c4aa80a1021a24c418283448097041c021c8af008623e2022c0111135010e438802f8022259a009c80708c5004609d80130a1a039c01786ef00e602c40218011231a253c4ab867b0b42080477f8489068e0344295401180222252021c013016200bc4b2880912ad00fe039813f129d004e03a8011820e01cc01780130022012c4ab40118022133c04488af060e253c31490908027004437a8073011200bc2788013007e078422d88af060e24e423981e500ce1cd201fc011011223f445740138022040c4a74011805e004408d89648023041c008805b12ca01cc275802f040e1c8c17f80c71e0a3b44016867912ae142440780450b7a3fa42c380f7091e1a3c357817b032e0e02008c08905ba10dc058805b002222cc0a291c50cad004605884f100e613ac044802f0e460bfc38382490c3a0264008803f0996004a01fc2dd115600fc48a401383120fdc236815a8023081c0398249002200bc39182ff1e0a14cc2758ed1018e10dc377831f011a3eb4009846b008638347f483b280b701cc017876112c9012e33d850901ca1bbc1fd8eff0912117c1de83bf103e139c05485851d5e4292017c963005e012c02d808900e6041c04a81290fb61f4c042846b12ae143407386ef07f63bfc04e83bd077e061c098909b20ba12bc2c28f42810b041c079889480b7012c08388950156253a025c05b0a1e045c0258089010a22bc01782ff00e6039414582dd0dde13dc304819b0faa02fc3fb80ad08fa255c471850907f6198477f88f907720ef41918411081e061c2f5883b109e0d9449c83f307dd01a67a483bf00d102b627b8609011f1f6c3e98269129d0216457802f00e61d7c30e85dd05fe078485280990112081c27b86090fae1f6c3dc87d3043209a41ec84b110ba157c48a86870ca5012e044828b08ea012c042810b10fd0216044804b08ea13c414583070e422252025c089005e01cc17f90a5010a22bc01782ff00e611f485284f105160b74304819b00961f5405f8e89100a246447c913f01ae1324047408589e20264042894e811f354c36580b4810b132c056826880d344f42438351011e02a2017c069099e00bc04282fb00e6429404c8089056a258a042c069099e01cc064808501aa256444b918d12a20d1c49d84f307e6145c3e1812d11620c0c069891a81ab01a435180c8810b02c404240c980e6016c06e888880d300bc435896900b624bc18291830fae1f6c3c087d300d201cc058810712b6) (ReplayFast.packedGroup 6 0xf604a838f0712398a01cc5b3007200f4082809500b2037201ec083007a02d405b817507c633c205bc3e319c502d60c1817d01e100f607480e702ee0f8c5f140398b6603240418039061e03a201cc0391bb205d46cb4039830605f46b84001802601d426f83c1021e044c0f581e103da06a47b7810900720004283811b1b9e148401e85b3019202d46bf80b7188503262d980e0807b045c1da400189be04247b78001022e0ed42908d9f1ca200f406c400189be04247b783c1035216cc06485210002041c081810501cb0e8472640c98b663dbc1e081a901920386083810300b20412064c5b31ede03e406480e100b2060c0248e4881c303b45f4403d98d2060c726403983c201d426f8109021e044c0f581ed007a039401c85070b6603846e78cf707c600140c1817f1c0d03860708101129103861f183e117e100e60f681e103d601d40098113021e00f407280010b663dbc30080f900720464070838718e90466300804907c62fc207cc6011292037402440398b663dbc06483e301f100062d98f6f09be1474290849d000200e41588467055e096c808825f05ea11a425e84c11eae0f6a072cf6f022e0ed4290811901ca0f8c00281831cc5039668f818319d100f67b781a901ca045c1da803d0a42046208dc87302d1046663983e317e9045e136906102230d4c420403d86f6137c1e0803d02122134085ca7d0009042658d85870bfe16fc1ed403d807a03dc1f183e119c6347407a8b1b0a92346a07bcfd11982343c02b805f0a7903967b783c1035216cc082809507120e3c06e85211cc50256086810907c631b2009c3c100ea043c08981eb03c207b40d4808d0b66004c7b780e501ee041404980950206042c086cbeb070e2fba085c10918da2f6c61183850b3231d42a6841f190104261c380050b4a2f62081cc6117ae2fa42d28c1c812b024c081810700b20e8404a841f1b2e340c2cc854d1c95041e0028e3d19fe169465b410382060e241c78d0e820b25c44ca89bf006a26a2081c3e3000a214c1f68e5e81ef03947b785b301ee25240028103030638f41f68d0e82073dbc62e810187da2faa07bc0e51ede16cc06480f701f203fe5f883e117d103e60c18d1d07c2340a07bc0e51ede16cc1e081a901e600740c1817f07c632e45c08dfb16fe392402f82b1055e096c12f806f05ea0b643b481b9107a099c72340f387c603b61f38c6281cb064c58d858706ad03267b780e91ede16cc064852119d20f8c6cf40c99ede06d406480e507c6338467b8ccf02ce20fa072cf6f016a35fc2338167041e24d2064cf6f202233dc1f180b51afd004e0f58075011a16cc03084df03c207b41278c1715320ac4157866b0af2148428f8733018e1a1c0dc81a106ae0f6c405852d097a004c064906b0106039407480ed1ae203c61f18cd681db05f467183e31b2d03a660e83e317c1039607280e702ee2f8c1f18c3081cf2fbc1f18c6081cb05d40c18cf107c63762041c0051bc24694619402d9b5e03841cb802b078206a41cf839d17b62fbc61b805f0046010403787630ed2180c39e879f0106049420085250a92153402681510b3a00b460881cd1ffe3f9429f8d4a81c3037402c839d070a318202cc3a1073e016206fc0db00a21002046c49106a2023413040dd859239941d1838d1c7903664d585f513d5035e02d91630b55035682f80d39ece016c1e2407380e603464df89a9139e06344ca409b90ce026a066c177184d027e4d5809f13d1032e4c989a710e2270a064c31f212e1fcc3a840c7855e15ac1584031914222c40188287114502de0c18dfa816b02d460e81851b2d02d60c0817f18c102c62f28e00815b249c4568891006a23da055c439009d02a615e90c8814f227444088b9006a22fa049c0930f9a0e4c1d240a18756369204fc18d1e0e1e644d1409d89a615c204dc9e913ce01c44f0409597b60e2465c40938f9a024c1ca837d18c1024e62b83891c51023e0b78815138902364708f11076d022644a811300e9021e396904080d713f40354073821e01ca042c307216901e640989068023004403c408180221a5a03dc011041501de00883f480eb00444af4073802224da036c3150a06094c43a878d0e1e03f432c885480271a3400940698d124332033c4e10e5a148a032c6f10de614e2031c01100c9011639480450095016e008877d00c9012e191808a808b1f146f9404380221ff41fa403f89f60c2437580e109b610d474487872296403c3878d4d087e0fa43e54035860e0b8403d402f8c3a20647088e6d0d5a385a016c02d005e32041ce8c70805f0e8c1cf8e60805b31e473583a11cad00ae16380e900560e641ca8e3280570e8471640298cee0f7a008c029120e012c008918d09a201cc01a846b0056138c2fe802d07f6055440e803f005e13d41f98516805b24e423989568057012c008918d129d00464b2804303ce00d4021802f008a078449580110056012c2688957005a082404c815904fe2462016c4d106120b7437588e31232253c0fa821304fe02840d580d88057010c0f0802d08da029c44389150c7600aa008c02f12560b7402285e906921f6c3e984f522660aac008850f0e7233e402584d10d6d011601784f5006a010c02584d105ce0784495804500c618ec0158957220e082404c88af01fe03c2015c30900e610dc058805b0256))) (q (q (ReplayFast.packedGroup 6 0x3dbc0e4817918aa005c65a400380ea000434d84df021e044c0f581e103da000c0068f6f039215fc00383d91da602cc2ea837b092e12f425b86070a461b5435d86c7216202e400a8023004a006466d802119d5009666480211995008e673802119e9006655b874b042a336200acbe717ca2fcc55b8bde801b07b40f081eb00ea044c0878001000600341ec85db00260f647f4810f002a125c817802317d62fa45f88be706fa012200ac3d91fd2043c1d7902f00462fac5f88be717da0e44024400d83da07840f580750226043c00080030aaa004c300800d01fe2faa006c1e103d601d400081ed0226043c00185550026180422c865d00c2137c0068019092e168c1aa83830c0e009433b86bb0cfe0f0c19380db0a46014442e8015037206fc8c740258c021a6c01183c302d6090c83280251a12341c6808cd1005710f402740258c020094691805319a9009602783e1029d008e300803b00420104002402182ea029a00cc60100e616bc02485810679004e06980d6801b003467f839f1a020284685400d87120e3468680a11a25001e0e48fbb07b1000e1e081a9000600145f58c931a1e00740c1854306d20484003879f04f2015c1bd80b5071e1234083906b08963dbc04a400389be0f040d480031ede042400680ff0032004c1f08d1c8027004c0c18a7c8027213400940199a06337464881830071003600683a10712340a006c10d17d1000e001802d001a2fb42908bf4801b0e8468a85211a3d000e06483c10352004c0018be319e200e4647400381921a6c0d4800d0005004e34d804319c500361e081a9003a40f402e87591de23c8c01b8cfb10c20d44068400397c22f3c4b08bee80030f0403a810f022607ac0f081ed0352004c000800d06f6028c010800317d62f845e78023003203245f78f23004a1e6a00ccbeb03d602447b380fe800700840f681e103d601d4089810f00260004006837b078206a400c80051fa233bc649817500ba1d643b28ef10006047479182070286343c0ca80b913ba34f200cc02100ea07b40f081eb0226043c0098001001a028c1bd83c1035200ac04885ad1ece15f400c804102ea00ee2938cec803300ec00c804193de337200cc01906f60f040d4903d008233f46838d230756030c68b404187c2137468285dd00b100ee64883e1192d00ae06480370056323c646805d003a40da015c03919ae00ec01587fa807300642a18f2306d21e7c00382790ff500de6788c9519c6017400c87590eca3bc4001811d0286081c05c8ccc804301d40f681e103d6044c087801300020034051837b078206a40108041007200dc03783b50a4215e400b83e3197101be7b383e300ee00740378017195e3ec465d407787ce3662037c17507ce376a01bc037000a3f4403785ad1ece01dc0ba8dd707da378a03bc0570eb23bc4090811d0a9a081c0ca89dd1d06382201cc041006e07b40f081eb00ea044c087801300020034010837b078206a4048803900df020c07b403989be00e40d4837b078201bc6bb8cb101ba005a037c3e700bf33146dd8175002d01060f681e103d601d4089810f002600040068021078206a404d804100be02446368bdb0b320f9c2a48c7f1ffe31f202fc0a300be0364073405f80be31b2020c07503da07840f58113021e004c000800d01460104041809100bf3d9c62e83ed18dd01060f681e103d601d4089810f0026000400680210136028c1e081a901c2039c5568bdb186e2aac60b805f0046010415882af00de090c03b876318fe180c2b980b681c307b40f081eb00ea044c087801300020034051809101b33d9c07940a38bb60442048c1eb0121026e0f58005184603a4048c57f039216b42ed83d88043137c1e081a90b22006c0108c171532020c15882af040e039422680e907ce309c82f807783f618040c98585063e427a010c3c10042001407483e7184e00e682f81931ffe161482683da8043150c2cc8bd50042048408f8027040e02e45e840218ada01043cb8603029a01fc44e401b86f60f040d480370042006c2a180a280370dec1e081a9000a0a3c00b8ca306a60d5400d83e31949006e0d483c1002e2af426f803900360f9c64c8cad012204bc0c985850fa214e201cc13d00571d6c012c7cf00ed005e01b805f003214f43fd400d878206a42d98039013600ac0068105182e0ac410380c901c2005c010c037030605f406c8c9e802f03945e9805f01da01bc00b80250042306c5fb836122aa3d02076c7650ff201da072c17717aa017c0118f591ed903860708bdb1846017c011806f0ed21e7c09283e70a9231fc7ff859c81c300dc06e8ca901b3017c00c80d881bb00dc0ba801d1962017c06cd03300dd03260648bef19e205d467140c981922f8c0bb8be08193060c294400d805616cc006802d17da0e8468a402d873e0e745f7400d805616cc1e081a9007a305c6d782b1055e0e7c1ce8397040e090c5ed8c37005a017c0118041001a01bc1ba84f90ec6159463f8603016f07340a8402b8b660f040d480050106041401580b5016e150c2cc8bd9074632fa05bc3c1035233042cc853b0a9215341b08e5d1cc200342ee91bb06e902d65f58d0f0746343204dc5b30a42418c2bc8058812b33bc6878cd31a22150c0a040598136270201ec2a9132d00e62d983c1035200e42908579020a00f408380e50205) (ReplayFast.packedGroup 6 0x458444140298512458446e4027915e22542e5894e804b0fdc30740238e52012a00ec501003a0fdc060800f088603ea010c11500e9007e3929062803b11bc49c401b8a1201a200cc14b00e9005e50e807480171354005401589b606b2009c0750a121ca4246852300ea22a424685090cf612b42f6845f009a13e402d8074802300040f8400f86ce24e2006c3310faa136c31387d70f023a2403580848013043c03a40078bae17c2000c00100c50016282848d00cd0006006800700ea137c00081bd07b60ef426283d90ac607ac3c1885d037606dc087811303c207b400280090a42029c00991410a72188c87d81ff21461ccc180800f0e2e031c7448e7d017e004447788051149004600887d704aa140407e4013924223c445380351115002626f852304c6122c2154005801a001c03a8001037a0f640f58783021e044c0f081ed09be06f41ed84c510ba06ec0db800900260b64111840d0009004e056800f1d12000c2b580bd115d003e18080a709be1f54432800f0ad6004c29081690d660e6c15982af0eea2482009c301014e148c21687290e2e0044444892f125a1f1c063802e801f02bc00883310cba0b841718898801b001c03a84df000206f41ed83bd097a0f640f5885d021e078400685b30756003c21680028023275c19882e1112d003e03a84df000206f442e83d903d6078408783db097a0ef4003800d0b660eac29181c90ac616b42be905d011a14d413684c50f0606ec0db811303da193439990f30ad6031c162823b0132029c0568031017a1e3474487810faa05944eb80a5236d00362b187830026003405d899e801b125c1c1852303fe18c4434400783d600040de83d90f060dec1f5866b00ea043c0f081ed000b259447c892b031a22ba001c96711f221c4457400180ea137c08781eb03c207b4000865d0006001c006837b000a1bbc2838729018a18540b4848d0926023c049803d182e2a6436285ab0116417c0c9800f0151001600e8601000a0f9c00883e30742318c6138f6f02ee167a002c601000a020c4a48f6f002a060c1f68c5c802b0fb471e40119b7631fc0ba83890b3e3dbc724400d800e000c03a8001021e044c0f581e103da0034505807f133d003632e84df078206a43ba84970c020ed41db8f6f06a2007404183e70022006c006401198fe017c6f7400d819a30ea003c00300ea000432e81eb03c207b4003837b0019001e00b810f148a001c00a85ab0022006400ec09f0195006600c83e70b1e1b5436c841c803300640028c270712366200cc01918c630ec637838502e631dc36c8c4a803305d46ed83891bc500460088072802f035430040118b56012400840158b0240bc2d7855507b10046008801502ea376c1f18de2802b00ac631401180723662006c07500021a6c26f83c1021e044c0f581e103da06a402d84970146168c30080b308b20e0c3038015002202e400683431da60ebc01984bd096e3dbc29186bb0d8e08140148401009a0db400b8019003a361c6e18db31b5a355a00ecab70cca360a00cd03d0a9e01ec2094017802e30145fb8bfb18020ab45fc4017803e005c69880811a69005e81e802102fe34da006c0010b4602cc03a811303c2016c3008459070607b40f584df092e028c00a80110172000c1e0810f0352003400c86b50d8e148c25b85051da607240128023004e005c0b5802d1a66351c6a7801d02fe030a016c3e3009e34946a1843d1a81008e3008036802f009c01c802102fe005c64d4019801a00042d180b300ea044c0f0805b0c0211641c181ed03d6137c24b80a3002a004405c8065021e0064011851f005a0b3416782030c320f0c01d82bf07a2070201dcd3917fa0084695402d800207b40f08075021e016c24b80a30b460194300845903d6137c1c1801500321aec0598113002202e400183c10352186c0d384bd1da60724012802d006f300c60080ab180d00b601380390a9a05fc07a402787c634f2012cd2d17fe34ec01b8c9c80230bd40ff8631047100360f681eb00ea137c00084970146078402d860108b20e0c00a86070b4602cc03280030d360f0408781130352003401186b50d8e184c29184b70976141442e8ed3037206fc0e482d9064e090c318802702d600446348d9f004200946e44011805a00e401080251b9a004421c8dd080730f8c002402d8c020fb4015c3e318dd009e3008027005600b4085402b8c02317c6338c630056303a016c02d041a241a016cc4d00a63032013c601004e042c01283ed1c3a014c6b040118c02013c70e80111c1d009e01380251b3d009e3008df91bfa02c4027402582fe083445d402383da07ac03a84df0002125c05181e100b6180422c8383002a181c2d1806500061a6c1e0810f022606a400c851f0d760814011824307be12f476981c9004a05ac013802d197a366c6ff803782fe005a016c02d07c6399a016c05307c63592013cc651826014c6444025804a31941f18c70804b0094010800507c6366a012cde507c63772011c60108b20e0c1e1802303920d547ce80de804737546c7802118b1006626f85230dbe12ec42e81370d0206e40df91ea802b1b3c00a400d8c0e1a6c30e800d002b1b543f48523096a42c401482a6801b180400680050cca0f9c6d8400d813215342308215004e1e743cf884b04f218ac20a800d00aa317c1f68c76801b)) (q (ReplayFast.packedGroup 4 0x255c0038967001e00344b18725002224640d7859500f2253a008c06300ea0084006801f11c61c94283831f10e6194400c85eb112a241c0e980cf03c623e2003c9570022258c38688af0006008449580750226079444a800712ca000401f88e280231c3445780211256165c32f89070006430c48c80890532089c14688ca801b003400488ae801b2594495870d001e258c1718307011200442048013001a255a009c3070e1a003c4b18979120e01d4129878d0fae185c4ea850104fa246407e831f18590046495870d001e258c038894e801f259c0048075001e008c32c80630a0e1ca406284df00261854108846b123222bc4ab87dd129d003e0008013018a036c45780c500c6045426f861508d6141c39482110efa004c48c8011001e01fc00b8025124e00744924025900a1e4c03f80e30cc209141238ad2802303140318115008e137c30a846b0a0e1ca4108877d00260044007c8f711ea003c012401180fe20143c887b50021005e46f801d11b900460e7819911c5001e00b8907119600840318075002e00440878113125600a415380270e5a45e400b9175010e124c31d8139098e174415f80070d020cfa014c07500c61cb48bc8011008a1974087801709d20ea40898029092618ec13087ae805300a401580eb0b960c2445a402b8512) (q (ReplayFast.packedGroup 3 0x3438684370a02008449580750006044c002889512c6004c3ea87d71d121e1c3c0914b201e2ee405f807d0cb21214005894e802700844958307012e45bc11b4011801e22bc003800d0e1a140400189650002238c044802112560c1c03a806d086a253c7448787231a452c5dc8907017e196414c847b119602744b1400f915e001c0068075004224ac48c800f12c600444b281130002225400a88e28023001403a400f915e001c0068021125601d42ec8904801b0084495807500c6259c007800d12c6007c39288e30ef62464142866111f20c8c00d8dbf009617dc35c865101de1bdc48382811129001e457802100ea) (ReplayFast.packedGroup 0 0x2400088e30022003c12188af000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30462 : (runProg 6 (evenMask 217) (s30462,get4 s30462 0) p30462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h39 h56 h64 h72 h76 h80 h88 h103 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s30462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1292 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z6757 u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7703,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4905 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1417,(R (R Z5849 u56 56) u120 120),Z1417,Z1417⟩,⟨(R Z2267 u12 12),(R Z6871 u68 68),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3034,Z7844,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4979 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1553,(R Z6232 u64 64),Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z7138 u71 71),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3200⟩,⟨⟨Z1004,Z5158,Z1004,Z1004⟩,⟨Z1821,Z6580,Z1821,Z1821⟩,⟨(R u113 Z2605 113),(R Z7514 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,(R (R Z5639 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2177,(R Z6799 u68 68),Z2177,Z2177⟩,⟨Z2952,Z7730,Z2952,Z2952⟩⟩,⟨⟨Z478,(R (R Z4923 u12 12) u76 76),Z478,Z478⟩,⟨Z1452,(R Z5988 u68 68),Z1452,Z1452⟩,⟨(R Z2294 u76 76),(R Z6948 u70 70),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3056⟩,⟨⟨(R Z906 u17 17),(R (R Z5002 u12 12) u76 76),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1593 93),Z6364,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2480 80),(R Z7165 u71 71),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3263⟩,⟨⟨(R u93 Z1077 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z6640,Z1837,Z1837⟩,⟨(R Z2654 u56 56),(R Z7539 u104 104),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1359,(R (R Z5704 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2209,(R Z6829 u68 68),Z2209,Z2209⟩,⟨Z2987,Z7776,Z2987,Z2987⟩⟩,⟨⟨Z531,(R (R Z4942 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1486 93),(R Z6060 u70 70),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R (R Z7010 u70 70) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3086⟩,⟨⟨Z936,(R (R Z5023 u12 12) u76 76),Z936,Z936⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z6420 u104 104),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2525 49),(R Z7265 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3319⟩,⟨⟨(R Z1146 u70 70),(R (R Z5369 u56 56) u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1924,(R Z6688 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z7563 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3581⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3866,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1394,Z5777,Z1394,Z1394⟩,⟨Z2237,(R Z6850 u68 68),Z2237,Z2237⟩,⟨Z3006,(R Z7805 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4961 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z6140 u71 71) u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),(R Z7088 u71 71),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3102⟩,⟨⟨Z980,(R (R Z5049 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1762 u97 97),Z6524,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2557 113),Z7349,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3359⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5399 u56 56) u120 120),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u39 Z1983 39),(R (R Z6734 u68 68) u71 71),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2782 u120 120),(R Z7606 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1316,Z5545,Z1316,Z1316⟩,⟨Z2136,(R (R Z6763 u64 64) u68 68),Z2136,Z2136⟩,⟨(R u49 Z2895 49),(R Z7709 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4910 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1424,Z5910,Z1424,Z1424⟩,⟨Z2271,(R Z6881 u68 68),Z2271,Z2271⟩,Z3042⟩,⟨⟨(R u80 Z806 80),(R (R Z4988 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1557 29),Z6256,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z7143 u71 71),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3208⟩,⟨⟨(R u88 Z1020 88),(R (R Z5174 u56 56) u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1825,Z6596,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z7521 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1346,(R (R Z5659 u56 56) u120 120),Z1346,Z1346⟩,⟨Z2182,(R Z6803 u68 68),Z2182,Z2182⟩,⟨Z2965,Z7735,Z2965,Z2965⟩⟩,⟨⟨Z492,(R (R Z4928 u12 12) u76 76),Z492,Z492⟩,⟨Z1461,(R Z6004 u68 68),Z1461,Z1461⟩,⟨(R u45 Z2312 45),(R Z6953 u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3066⟩,⟨⟨Z922,(R (R Z5007 u12 12) u76 76),Z922,Z922⟩,⟨Z1606,(R Z6372 u104 104),Z1606,Z1606⟩,⟨(R u49 Z2496 49),Z7204,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3296⟩,⟨⟨Z1095,Z5330,Z1095,Z1095⟩,⟨Z1852,(R Z6652 u64 64),Z1852,Z1852⟩,⟨Z2669,(R Z7543 u104 104),Z2669,Z2669⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1369,(R (R Z5721 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2219,(R Z6833 u68 68),Z2219,Z2219⟩,⟨Z2991,Z7783,Z2991,Z2991⟩⟩,⟨⟨Z550,(R (R Z4947 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1491 93),(R Z6080 u70 70),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R Z7039 u71 71),Z2329,Z2329⟩,Z3090⟩,⟨⟨(R Z957 u17 17),(R (R Z5027 u12 12) u76 76),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1734 u33 33),Z6432,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2529 49),(R Z7277 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3325⟩,⟨⟨Z1165,Z5376,Z1165,Z1165⟩,⟨Z1937,Z6704,Z1937,Z1937⟩,⟨Z2752,Z7579,Z2752,Z2752⟩,Z3589⟩⟩,⟨⟨⟨Z267,Z3875,Z267,Z267⟩,⟨Z1401,Z5786,Z1401,Z1401⟩,⟨Z2241,(R (R Z6855 u64 64) u68 68),Z2241,Z2241⟩,⟨Z3015,(R (R Z7816 u64 64) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4965 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z6164 u71 71),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2363 109),(R (R Z7094 u64 64) u71 71),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z984 u81 81),(R (R Z5054 u12 12) u76 76),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1789 u33 33),Z6536,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2577 49),(R Z7382 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3378⟩,⟨⟨(R u88 Z1238 88),(R (R Z5413 u56 56) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z1993 39),(R (R Z6739 u68 68) u71 71),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R Z2786 u120 120),Z7612,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1323,Z5595,Z1323,Z1323⟩,⟨Z2150,(R Z6773 u68 68),Z2150,Z2150⟩,⟨(R u113 Z2921 113),Z7715,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4915 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),(R (R Z5956 u68 68) u70 70),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2279,(R (R Z6892 u70 70) u71 71),Z2279,Z2279⟩,Z3047⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4992 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1567 29),Z6276,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2446,(R (R Z7150 u71 71) u104 104),Z2446,Z2446⟩,(R Z3235 u64 64)⟩,⟨⟨(R u88 Z1028 88),(R (R Z5187 u56 56) u120 120),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1829,(R Z6612 u104 104),Z1829,Z1829⟩,⟨Z2628,(R Z7530 u64 64),Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1350,Z5670,Z1350,Z1350⟩,⟨Z2186,(R Z6809 u68 68),Z2186,Z2186⟩,⟨Z2976,(R (R Z7747 u64 64) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z504,(R (R Z4934 u12 12) u76 76),Z504,Z504⟩,⟨(R Z1465 u76 76),(R Z6016 u68 68),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2316 109),(R Z6965 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z926,(R (R Z5011 u12 12) u76 76),Z926,Z926⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6384,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),Z7208,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z1116 u24 24),Z5343,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1867 u68 68) u104 104),Z6668,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2678,Z7548,Z2678,Z2678⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3850,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1376,(R (R Z5747 u56 56) u120 120),Z1376,Z1376⟩,⟨Z2225,(R Z6839 u68 68),Z2225,Z2225⟩,⟨Z2995,(R Z7793 u64 64),Z2995,Z2995⟩⟩,⟨⟨Z556,(R (R Z4951 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1495 93),(R (R Z6100 u64 64) u70 70),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R Z7059 u71 71),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3094⟩,⟨⟨(R Z962 u17 17),(R (R Z5039 u12 12) u76 76),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1749,(R Z6448 u64 64),Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z7311,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3333⟩,⟨⟨(R Z1170 u24 24),Z5381,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,(R (R Z6714 u68 68) u70 70),Z1956,Z1956⟩,⟨Z2768,Z7586,Z2768,Z2768⟩,Z3596⟩⟩,⟨⟨⟨(R Z271 u8 8),Z3880,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1407,Z5799,Z1407,Z1407⟩,⟨Z2245,(R (R Z6860 u68 68) u104 104),Z2245,Z2245⟩,⟨Z3023,Z7825,Z3023,Z3023⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4969 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z6200,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R Z7101 u71 71),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z989,Z5078,Z989,Z989⟩,⟨(R (R Z1812 u97 97) u103 103),Z6552,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2587 49),Z7492,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3413⟩,⟨⟨(R (R u88 Z1249 88) u120 120),Z5451,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R u39 Z2032 39),(R (R Z6744 u68 68) u71 71),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2803 39),(R Z7622 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1330,Z5614,Z1330,Z1330⟩,⟨Z2156,(R Z6795 u68 68),Z2156,Z2156⟩,⟨(R u113 Z2939 113),(R Z7722 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z459,(R (R Z4919 u12 12) u76 76),Z459,Z459⟩,⟨Z1441,(R Z5974 u68 68),Z1441,Z1441⟩,⟨(R Z2290 u76 76),(R Z6903 u70 70),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3051⟩,⟨⟨Z894,(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),Z894,Z894⟩,⟨(R u93 Z1583 93),(R Z6292 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7157 u64 64) u71 71),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3258⟩,⟨⟨(R u29 Z1044 29),(R (R Z5231 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z6626 u64 64) u104 104),Z1833,Z1833⟩,⟨(R Z2650 u56 56),Z7535,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3811,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1355,Z5695,Z1355,Z1355⟩,⟨Z2197,(R Z6813 u68 68),Z2197,Z2197⟩,⟨Z2983,Z7761,Z2983,Z2983⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4938 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z6028 u64 64) u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z7003 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3082⟩,⟨⟨(R Z931 u81 81),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z6400 u64 64),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7217,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3315 u120 120)⟩,⟨⟨(R u88 Z1125 88),Z5357,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1871,Z6681,Z1871,Z1871⟩,⟨(R u49 Z2682 49),Z7552,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3564⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3856,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1386,Z5768,Z1386,Z1386⟩,⟨Z2232,(R Z6845 u68 68),Z2232,Z2232⟩,⟨Z2999,(R Z7801 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4956 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1499 93),(R Z6120 u71 71),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R Z7084 u71 71),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3098⟩,⟨⟨Z970,(R (R Z5044 u12 12) u76 76),Z970,Z970⟩,⟨Z1756,Z6508,Z1756,Z1756⟩,⟨(R u113 Z2553 113),Z7318,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3352⟩,⟨⟨(R u88 Z1179 88),Z5387,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R (R Z6723 u68 68) u70 70) u104 104),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2778,Z7599,Z2778,Z2778⟩,Z3616⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3884,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1411,(R (R Z5813 u56 56) u120 120),Z1411,Z1411⟩,⟨Z2254,(R Z6866 u68 68),Z2254,Z2254⟩,⟨Z3030,(R Z7831 u64 64),Z3030,Z3030⟩⟩,⟨⟨Z724,(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),Z724,Z724⟩,⟨(R u93 Z1533 93),Z6216,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7127 u64 64) u71 71),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z997,Z5141,Z997,Z997⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z6568 u64 64),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2591 49),Z7496,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3427⟩,⟨⟨(R u29 Z1261 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2107 u33 33),(R Z6751 u68 68),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2831,Z7698,Z2831,Z2831⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1293 93),Z5522,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z6760 u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7704 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z406,(R (R Z4906 u12 12) u76 76),Z406,Z406⟩,⟨Z1418,(R (R Z5859 u56 56) u120 120),Z1418,Z1418⟩,⟨(R Z2268 u12 12),(R (R Z6873 u64 64) u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3035,Z7846,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4980 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1554 29),Z6240,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R Z7139 u71 71),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3205⟩,⟨⟨Z1005,(R (R Z5161 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1822,Z6584,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z7515,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1342,(R (R Z5643 u56 56) u120 120),Z1342,Z1342⟩,⟨Z2178,(R Z6800 u68 68),Z2178,Z2178⟩,⟨Z2958,(R Z7731 u64 64),Z2958,Z2958⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4925 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1454,(R Z5992 u68 68),Z1454,Z1454⟩,⟨(R u45 Z2297 45),(R Z6949 u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3060⟩,⟨⟨(R Z907 u17 17),(R (R Z5003 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1594 93),Z6366,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u104 104),(R Z7168 u71 71),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3291⟩,⟨⟨(R u93 Z1082 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z6644,Z1838,Z1838⟩,⟨Z2662,(R Z7540 u104 104),Z2662,Z2662⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1360,Z5705,Z1360,Z1360⟩,⟨Z2211,(R Z6830 u68 68),Z2211,Z2211⟩,⟨Z2988,Z7778,Z2988,Z2988⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4943 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1488 93),(R Z6064 u70 70),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3087⟩,⟨⟨Z941,(R (R Z5024 u12 12) u76 76),Z941,Z941⟩,⟨Z1712,Z6424,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z7270 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3320⟩,⟨⟨Z1148,Z5372,Z1148,Z1148⟩,⟨Z1925,Z6692,Z1925,Z1925⟩,⟨Z2731,Z7564,Z2731,Z2731⟩,Z3582⟩⟩,⟨⟨⟨Z255,Z3868,Z255,Z255⟩,⟨Z1395,Z5778,Z1395,Z1395⟩,⟨Z2238,(R Z6852 u68 68),Z2238,Z2238⟩,⟨Z3009,(R (R Z7807 u64 64) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R Z6148 u71 71),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),(R Z7089 u71 71),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3103⟩,⟨⟨Z981,(R (R (R (R Z5051 u12 12) u56 56) u76 76) u120 120),Z981,Z981⟩,⟨(R Z1763 u97 97),Z6528,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2558 113),(R Z7352 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3372⟩,⟨⟨(R u88 Z1232 88),Z5405,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u39 Z1984 39),(R (R Z6735 u68 68) u71 71),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2783 u120 120),(R Z7608 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3725,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1318,(R (R Z5547 u56 56) u120 120),Z1318,Z1318⟩,⟨Z2138,(R Z6766 u68 68),Z2138,Z2138⟩,⟨(R u49 Z2902 49),(R (R Z7711 u64 64) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z429,(R (R Z4911 u12 12) u76 76),Z429,Z429⟩,⟨Z1426,Z5938,Z1426,Z1426⟩,⟨Z2273,(R (R Z6882 u64 64) u68 68),Z2273,Z2273⟩,Z3043⟩,⟨⟨(R u80 Z807 80),(R (R Z4989 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1564 29),Z6260,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z7144 u64 64) u71 71),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3209⟩,⟨⟨(R u88 Z1022 88),Z5176,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1826,(R Z6600 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R Z7523 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1347,Z5666,Z1347,Z1347⟩,⟨Z2183,(R (R Z6805 u64 64) u68 68),Z2183,Z2183⟩,⟨Z2970,(R Z7740 u64 64),Z2970,Z2970⟩⟩,⟨⟨Z495,(R (R Z4930 u12 12) u76 76),Z495,Z495⟩,⟨(R Z1462 u76 76),(R Z6006 u68 68),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2313 109),(R Z6954 u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3067⟩,⟨⟨Z923,(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),Z923,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),Z6376,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7205,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3297⟩,⟨⟨Z1101,(R (R Z5336 u56 56) u120 120),Z1101,Z1101⟩,⟨Z1858,Z6656,Z1858,Z1858⟩,⟨(R Z2675 u120 120),(R Z7544 u104 104),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R (R Z5734 u56 56) u120 120),Z1370,Z1370⟩,⟨Z2220,(R Z6835 u68 68),Z2220,Z2220⟩,⟨Z2992,Z7784,Z2992,Z2992⟩⟩,⟨⟨Z551,(R (R (R (R Z4948 u12 12) u56 56) u76 76) u120 120),Z551,Z551⟩,⟨(R u93 Z1492 93),(R Z6084 u70 70),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R Z7040 u71 71),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3091⟩,⟨⟨(R Z958 u17 17),(R (R Z5028 u12 12) u76 76),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R Z1735 u33 33),Z6436,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2530 49),Z7279,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3326⟩,⟨⟨Z1166,(R (R Z5378 u56 56) u120 120),Z1166,Z1166⟩,⟨Z1939,(R Z6708 u64 64),Z1939,Z1939⟩,⟨Z2753,(R Z7580 u104 104),Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3876,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1403,Z5787,Z1403,Z1403⟩,⟨Z2242,(R (R Z6856 u68 68) u104 104),Z2242,Z2242⟩,⟨Z3018,Z7820,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4966 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z6168 u64 64) u71 71),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R Z7097 u71 71),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z985 u81 81),(R (R Z5055 u12 12) u76 76),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1799,(R Z6540 u104 104),Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z7390,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3384⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R (R Z5414 u56 56) u120 120),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u39 Z1995 39),(R (R (R Z6740 u68 68) u71 71) u104 104),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2787,(R Z7617 u64 64),Z2787,Z2787⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1324,(R (R Z5604 u56 56) u120 120),Z1324,Z1324⟩,⟨Z2151,(R Z6776 u68 68),Z2151,Z2151⟩,⟨(R u113 Z2928 113),Z7716,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4916 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1438 u12 12),(R (R Z5960 u68 68) u71 71),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨Z2280,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2280,Z2280⟩,Z3048⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4993 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1568 29),Z6280,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z7151 u64 64) u71 71) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3237⟩,⟨⟨Z1030,Z5197,Z1030,Z1030⟩,⟨Z1830,(R Z6616 u104 104),Z1830,Z1830⟩,⟨Z2642,(R Z7531 u104 104),Z2642,Z2642⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3799,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1351,Z5671,Z1351,Z1351⟩,⟨Z2187,(R (R Z6810 u68 68) u104 104),Z2187,Z2187⟩,⟨Z2978,Z7748,Z2978,Z2978⟩⟩,⟨⟨Z505,(R (R Z4935 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1468 29),(R Z6020 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R Z6987 u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3079⟩,⟨⟨Z927,(R (R Z5014 u12 12) u76 76),Z927,Z927⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6388,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7211,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z1117 u24 24),Z5349,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u68 68),(R Z6672 u64 64),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2679 u120 120),Z7549,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3538⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3852,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1378,Z5754,Z1378,Z1378⟩,⟨Z2229,(R (R Z6840 u68 68) u104 104),Z2229,Z2229⟩,⟨Z2996,(R Z7797 u104 104),Z2996,Z2996⟩⟩,⟨⟨Z557,(R (R Z4952 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1496 93),(R Z6107 u71 71),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R Z7060 u71 71) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3095⟩,⟨⟨Z967,(R (R Z5040 u12 12) u76 76),Z967,Z967⟩,⟨Z1750,Z6496,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z7312 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3337⟩,⟨⟨(R Z1172 u24 24),Z5383,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,(R (R Z6717 u68 68) u70 70),Z1967,Z1967⟩,⟨Z2769,(R Z7587 u64 64),Z2769,Z2769⟩,Z3613⟩⟩,⟨⟨⟨(R Z273 u8 8),Z3881,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1408,Z5800,Z1408,Z1408⟩,⟨Z2247,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2247,Z2247⟩,⟨Z3026,(R Z7826 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4970 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1530 93),(R Z6204 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7103 u71 71),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z991,(R (R Z5084 u56 56) u120 120),Z991,Z991⟩,⟨(R (R Z1813 u97 97) u103 103),Z6556,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u49 Z2588 49),(R Z7493 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3417⟩,⟨⟨Z1254,(R (R Z5460 u56 56) u120 120),Z1254,Z1254⟩,⟨(R u39 Z2035 39),(R (R Z6745 u68 68) u71 71),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2805,Z7625,Z2805,Z2805⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1335,Z5616,Z1335,Z1335⟩,⟨Z2159,(R Z6796 u68 68),Z2159,Z2159⟩,⟨Z2942,Z7725,Z2942,Z2942⟩⟩,⟨⟨Z465,(R (R Z4920 u12 12) u76 76),Z465,Z465⟩,⟨Z1443,(R Z5976 u68 68),Z1443,Z1443⟩,⟨(R Z2291 u76 76),(R Z6904 u70 70),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3052⟩,⟨⟨Z900,(R (R Z4999 u12 12) u76 76),Z900,Z900⟩,⟨(R u93 Z1590 93),Z6350,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7158 u71 71),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3259⟩,⟨⟨(R u29 Z1057 29),Z5252,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,(R (R Z6628 u64 64) u104 104),Z1834,Z1834⟩,⟨(R Z2651 u56 56),Z7536,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1356,Z5697,Z1356,Z1356⟩,⟨Z2198,(R Z6814 u68 68),Z2198,Z2198⟩,⟨Z2984,(R Z7769 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4939 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1483 29),(R Z6036 u70 70),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R Z7005 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3083⟩,⟨⟨(R Z932 u81 81),(R (R Z5018 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6408,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2522,Z7239,Z2522,Z2522⟩,(R Z3316 u120 120)⟩,⟨⟨(R u88 Z1132 88),(R (R Z5359 u56 56) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6682,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2705,Z7553,Z2705,Z2705⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3857,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1388,(R (R Z5770 u56 56) u120 120),Z1388,Z1388⟩,⟨Z2233,(R (R Z6847 u64 64) u68 68),Z2233,Z2233⟩,⟨Z3002,(R (R Z7802 u64 64) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4957 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1500,(R Z6128 u71 71),Z1500,Z1500⟩,⟨(R u45 Z2339 45),(R Z7085 u71 71),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3099⟩,⟨⟨Z971,(R (R Z5045 u12 12) u76 76),Z971,Z971⟩,⟨Z1757,Z6512,Z1757,Z1757⟩,⟨(R u113 Z2554 113),Z7323,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3353⟩,⟨⟨(R u88 Z1181 88),Z5388,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1974 u70 70) u104 104),(R (R Z6725 u68 68) u70 70),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2779,Z7601,Z2779,Z2779⟩,Z3618⟩⟩,⟨⟨⟨Z317,Z3885,Z317,Z317⟩,⟨Z1412,Z5815,Z1412,Z1412⟩,⟨Z2259,(R (R Z6868 u64 64) u68 68),Z2259,Z2259⟩,⟨Z3031,(R Z7832 u64 64),Z3031,Z3031⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4976 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),Z6220,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R Z7131 u71 71),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3195⟩,⟨⟨Z998,(R (R Z5144 u56 56) u120 120),Z998,Z998⟩,⟨Z1818,(R Z6572 u104 104),Z1818,Z1818⟩,⟨(R u113 Z2602 113),(R Z7500 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3428⟩,⟨⟨(R u93 Z1281 93),Z5474,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R Z6753 u68 68),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7699,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1299 93),Z5526,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z6761 u68 68),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2839 u103 103),(R Z7705 u104 104),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4907 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1420,(R (R Z5863 u56 56) u120 120),Z1420,Z1420⟩,⟨Z2269,(R Z6876 u68 68),Z2269,Z2269⟩,⟨Z3037,(R Z7848 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4981 u12 12) u76 76),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u29 Z1555 29),Z6244,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R Z7140 u71 71),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3206⟩,⟨⟨Z1009,Z5163,Z1009,Z1009⟩,⟨Z1823,Z6588,Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z7516,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1344,(R (R Z5648 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2180,(R Z6801 u68 68),Z2180,Z2180⟩,⟨Z2959,(R Z7733 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4926 u12 12) u76 76),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1457,(R Z5996 u68 68),Z1457,Z1457⟩,⟨(R u45 Z2298 45),(R Z6950 u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3061⟩,⟨⟨(R Z908 u17 17),(R (R Z5005 u12 12) u76 76),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1595 93),Z6368,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R Z7180 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3293⟩,⟨⟨(R u93 Z1083 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z6648,Z1846,Z1846⟩,⟨Z2663,(R Z7541 u104 104),Z2663,Z2663⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1362,(R (R Z5713 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2212,(R (R Z6831 u68 68) u104 104),Z2212,Z2212⟩,⟨Z2989,(R Z7781 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4945 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1489 93),(R Z6068 u70 70),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R Z7023 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3088⟩,⟨⟨Z953,(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),Z953,Z953⟩,⟨Z1723,Z6426,Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3323⟩,⟨⟨Z1160,Z5373,Z1160,Z1160⟩,⟨Z1928,Z6696,Z1928,Z1928⟩,⟨Z2734,(R Z7565 u64 64),Z2734,Z2734⟩,Z3585⟩⟩,⟨⟨⟨Z256,Z3873,Z256,Z256⟩,⟨Z1396,(R (R Z5783 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2239,(R Z6853 u68 68),Z2239,Z2239⟩,⟨Z3011,(R Z7810 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4963 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z6156 u71 71),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),(R Z7091 u71 71),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3104⟩,⟨⟨Z982,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z982,Z982⟩,⟨Z1765,(R Z6530 u64 64),Z1765,Z1765⟩,⟨Z2575,(R Z7374 u104 104),Z2575,Z2575⟩,Z3373⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5408 u56 56) u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u39 Z1986 39),(R (R Z6737 u68 68) u71 71),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R Z2784 u120 120),(R Z7609 u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3726,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,(R (R Z5573 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2145,(R Z6768 u68 68),Z2145,Z2145⟩,⟨(R u49 Z2907 49),Z7712,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4912 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1431,Z5942,Z1431,Z1431⟩,⟨Z2274,(R (R Z6887 u70 70) u71 71),Z2274,Z2274⟩,Z3044⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4990 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1565 29),Z6268,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R (R Z7145 u71 71) u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3211⟩,⟨⟨Z1024,(R (R Z5179 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1827,(R Z6604 u104 104),Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z7524,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1348,(R (R Z5668 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2184,(R Z6807 u68 68),Z2184,Z2184⟩,⟨Z2973,(R Z7741 u104 104),Z2973,Z2973⟩⟩,⟨⟨Z502,(R (R Z4931 u12 12) u76 76),Z502,Z502⟩,⟨(R Z1463 u76 76),(R Z6008 u68 68),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2314 109),(R Z6955 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3068⟩,⟨⟨Z924,(R (R Z5009 u12 12) u76 76),Z924,Z924⟩,⟨(R (R Z1628 u24 24) u64 64),Z6378,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z7206,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3302⟩,⟨⟨Z1105,Z5340,Z1105,Z1105⟩,⟨(R Z1865 u104 104),Z6660,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2676 u120 120),(R (R Z7545 u64 64) u104 104),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1374,Z5736,Z1374,Z1374⟩,⟨Z2223,(R Z6837 u68 68),Z2223,Z2223⟩,⟨Z2993,(R Z7786 u64 64),Z2993,Z2993⟩⟩,⟨⟨Z554,(R (R Z4949 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1493 93),(R Z6088 u70 70),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R Z7047 u71 71),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3092⟩,⟨⟨(R Z959 u17 17),(R (R Z5036 u12 12) u76 76),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1736 u33 33),Z6440,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2531 49),Z7285,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3327⟩,⟨⟨Z1167,Z5379,Z1167,Z1167⟩,⟨Z1940,(R Z6712 u64 64),Z1940,Z1940⟩,⟨Z2754,Z7581,Z2754,Z2754⟩,Z3593⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3878,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1404,Z5788,Z1404,Z1404⟩,⟨Z2243,(R (R Z6857 u68 68) u104 104),Z2243,Z2243⟩,⟨Z3020,Z7821,Z3020,Z3020⟩⟩,⟨⟨Z671,(R (R Z4967 u12 12) u76 76),Z671,Z671⟩,⟨(R u29 Z1509 29),Z6184,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),(R Z7098 u71 71),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z986 u81 81),(R (R Z5056 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1800,Z6544,Z1800,Z1800⟩,⟨(R u49 Z2579 49),Z7490,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3385⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5417,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u39 Z1996 39),(R (R Z6741 u68 68) u71 71),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2801 39),Z7618,(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3737,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1327,Z5611,Z1327,Z1327⟩,⟨Z2152,(R (R Z6778 u64 64) u68 68),Z2152,Z2152⟩,⟨(R u113 Z2933 113),(R Z7717 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1439 u12 12),(R Z5964 u68 68),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨Z2282,(R (R Z6895 u70 70) u71 71),Z2282,Z2282⟩,Z3049⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4995 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1569 29),Z6284,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7152 u71 71),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3242⟩,⟨⟨(R u88 Z1033 88),Z5198,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1831,(R Z6620 u104 104),Z1831,Z1831⟩,⟨Z2644,Z7532,Z2644,Z2644⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z1353,(R (R Z5676 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2188,(R Z6811 u68 68),Z2188,Z2188⟩,⟨Z2979,(R Z7753 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4936 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1473 29),(R Z6024 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z6994 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3080⟩,⟨⟨Z929,(R (R Z5015 u12 12) u76 76),Z929,Z929⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6392,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z7212,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3313⟩,⟨⟨(R Z1119 u24 24),Z5352,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1869 u68 68) u104 104),Z6676,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R Z2680 u120 120),Z7550,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3854,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1380,(R (R Z5757 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2230,(R Z6841 u68 68),Z2230,Z2230⟩,⟨Z2997,(R Z7799 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z558,(R (R Z4953 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1497 93),(R Z6108 u71 71),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z7064 u71 71),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3096⟩,⟨⟨Z968,(R (R Z5041 u12 12) u76 76),Z968,Z968⟩,⟨Z1751,Z6500,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z7313,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3339⟩,⟨⟨(R u88 Z1175 88),Z5384,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1971 u104 104),(R (R Z6718 u68 68) u70 70),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2770,Z7594,Z2770,Z2770⟩,Z3614⟩⟩,⟨⟨⟨Z314,Z3882,Z314,Z314⟩,⟨Z1409,(R (R Z5807 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2248,(R Z6863 u68 68),Z2248,Z2248⟩,⟨Z3028,(R Z7829 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4972 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1531 93),Z6208,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R Z7104 u71 71),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3158⟩,⟨⟨Z992,(R (R Z5098 u56 56) u120 120),Z992,Z992⟩,⟨(R (R Z1814 u97 97) u103 103),Z6560,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2589 49),Z7494,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3420⟩,⟨⟨(R u29 Z1255 29),Z5462,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R (R Z6747 u64 64) u68 68) u71 71),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u39 Z2807 39),Z7690,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1336,(R (R Z5621 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2171,(R Z6797 u68 68),Z2171,Z2171⟩,⟨Z2946,Z7728,Z2946,Z2946⟩⟩,⟨⟨Z466,(R (R Z4921 u12 12) u76 76),Z466,Z466⟩,⟨Z1446,(R Z5978 u68 68),Z1446,Z1446⟩,⟨(R Z2292 u76 76),(R Z6908 u70 70),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3054⟩,⟨⟨(R Z904 u17 17),(R (R Z5000 u12 12) u76 76),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1591 93),Z6352,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),(R Z7159 u71 71),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3260⟩,⟨⟨(R u93 Z1070 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,Z6632,Z1835,Z1835⟩,⟨Z2652,Z7537,Z2652,Z2652⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1357,(R (R Z5698 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2199,(R Z6815 u68 68),Z2199,Z2199⟩,⟨Z2985,(R Z7770 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4940 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1484 93),(R Z6046 u70 70),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),(R Z7006 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3084⟩,⟨⟨(R Z933 u81 81),(R (R Z5019 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u88 Z1650 88),Z6412,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2523 49),(R Z7240 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3317⟩,⟨⟨(R u88 Z1134 88),Z5360,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),Z6683,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),(R Z7556 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3858,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨Z1389,(R (R Z5775 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2235,(R (R Z6848 u68 68) u104 104),Z2235,Z2235⟩,⟨Z3003,(R Z7803 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4959 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1501 29),(R Z6132 u71 71),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z7086 u71 71),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3100⟩,⟨⟨Z972,(R (R Z5046 u12 12) u76 76),Z972,Z972⟩,⟨(R Z1760 u97 97),Z6516,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2555 113),(R Z7331 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3355⟩,⟨⟨(R Z1200 u71 71),Z5389,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z1975 u70 70),(R (R Z6726 u68 68) u70 70),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2780,Z7602,Z2780,Z2780⟩,Z3619⟩⟩,⟨⟨⟨(R u39 Z318 39),Z3886,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1413,(R (R Z5847 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2263,(R Z6869 u68 68),Z2263,Z2263⟩,⟨Z3032,Z7835,Z3032,Z3032⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4977 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1535 93),Z6224,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z7133 u71 71),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3196⟩,⟨⟨Z999,Z5146,Z999,Z999⟩,⟨Z1819,Z6576,Z1819,Z1819⟩,⟨(R u113 Z2603 113),Z7512,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3430⟩,⟨⟨(R u93 Z1286 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R Z6754 u68 68),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2835 u120 120),Z7701,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1307,(R (R Z5528 u56 56) u120 120),Z1307,Z1307⟩,⟨(R Z2133 u97 97),(R Z6762 u68 68),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2893,(R Z7706 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4909 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,(R (R Z5864 u56 56) u120 120),Z1422,Z1422⟩,⟨Z2270,(R (R Z6880 u64 64) u68 68),Z2270,Z2270⟩,Z3038⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1556 29),Z6252,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z7141 u71 71),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3207⟩,⟨⟨(R u88 Z1016 88),Z5172,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1824,Z6592,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z7519,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1345,(R (R Z5649 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2181,(R Z6802 u68 68),Z2181,Z2181⟩,⟨Z2962,Z7734,Z2962,Z2962⟩⟩,⟨⟨Z491,(R (R Z4927 u12 12) u76 76),Z491,Z491⟩,⟨(R Z1460 u76 76),(R (R Z6000 u68 68) u104 104),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2302 45),(R (R Z6951 u70 70) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3062⟩,⟨⟨Z920,(R (R Z5006 u12 12) u76 76),Z920,Z920⟩,⟨Z1604,(R Z6370 u104 104),Z1604,Z1604⟩,⟨(R u49 Z2492 49),Z7202,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3294⟩,⟨⟨(R Z1091 u81 81),Z5329,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1847,(R Z6650 u64 64),Z1847,Z1847⟩,⟨Z2668,(R Z7542 u104 104),Z2668,Z2668⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1368,Z5716,Z1368,Z1368⟩,⟨Z2217,(R Z6832 u68 68),Z2217,Z2217⟩,⟨Z2990,Z7782,Z2990,Z2990⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4946 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),(R (R Z6072 u70 70) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R Z7029 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3089⟩,⟨⟨Z954,(R (R Z5026 u12 12) u76 76),Z954,Z954⟩,⟨(R Z1733 u33 33),Z6428,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2528 49),Z7274,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3324⟩,⟨⟨Z1161,Z5375,Z1161,Z1161⟩,⟨Z1936,(R Z6700 u64 64),Z1936,Z1936⟩,⟨Z2743,Z7578,Z2743,Z2743⟩,Z3586⟩⟩,⟨⟨⟨Z265,Z3874,Z265,Z265⟩,⟨Z1400,(R (R Z5785 u56 56) u120 120),Z1400,Z1400⟩,⟨Z2240,(R Z6854 u68 68),Z2240,Z2240⟩,⟨Z3012,(R Z7815 u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4964 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R Z6160 u71 71),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),(R Z7092 u71 71),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3105⟩,⟨⟨(R Z983 u81 81),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u39 Z1770 39),(R Z6532 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3375⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5412 u56 56) u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u39 Z1987 39),(R (R Z6738 u68 68) u71 71),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,(R (R Z7611 u64 64) u104 104),Z2785,Z2785⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1322,Z5588,Z1322,Z1322⟩,⟨Z2147,(R Z6770 u68 68),Z2147,Z2147⟩,⟨Z2916,Z7714,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4914 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1434 u12 12),(R Z5950 u64 64),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2276,(R (R Z6888 u70 70) u71 71),Z2276,Z2276⟩,Z3046⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4991 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1566 29),Z6272,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R (R Z7146 u71 71) u104 104),Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨(R u88 Z1026 88),Z5181,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1828,(R Z6608 u104 104),Z1828,Z1828⟩,⟨Z2626,Z7528,Z2626,Z2626⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1349,Z5669,Z1349,Z1349⟩,⟨Z2185,(R Z6808 u68 68),Z2185,Z2185⟩,⟨Z2975,(R Z7742 u104 104),Z2975,Z2975⟩⟩,⟨⟨Z503,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z503,Z503⟩,⟨(R Z1464 u76 76),(R Z6012 u68 68),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2315 109),(R Z6962 u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3072⟩,⟨⟨Z925,(R (R Z5010 u12 12) u76 76),Z925,Z925⟩,⟨(R (R Z1629 u16 16) u64 64),Z6380,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7207 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3303⟩,⟨⟨Z1114,Z5342,Z1114,Z1114⟩,⟨(R (R Z1866 u68 68) u104 104),Z6664,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2677 u120 120),Z7546,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1375,(R (R Z5743 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2224,(R (R Z6838 u64 64) u68 68),Z2224,Z2224⟩,⟨Z2994,Z7789,Z2994,Z2994⟩⟩,⟨⟨Z555,(R (R Z4950 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1494 93),(R Z6092 u70 70),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R Z7054 u71 71),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3093⟩,⟨⟨(R Z960 u17 17),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1737 u33 33),Z6444,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2532 49),Z7288,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3331⟩,⟨⟨(R Z1169 u24 24),Z5380,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R (R (R Z6713 u68 68) u70 70) u71 71),Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z7582,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3595⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3879,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1406,(R (R Z5798 u56 56) u120 120),Z1406,Z1406⟩,⟨Z2244,(R (R Z6859 u68 68) u104 104),Z2244,Z2244⟩,⟨Z3021,(R Z7822 u64 64),Z3021,Z3021⟩⟩,⟨⟨Z688,(R (R Z4968 u12 12) u76 76),Z688,Z688⟩,⟨(R u29 Z1510 29),Z6192,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R (R Z7099 u71 71) u104 104),Z2382,Z2382⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z988 u81 81),Z5071,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1801,Z6548,Z1801,Z1801⟩,⟨(R u49 Z2586 49),Z7491,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3405⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5441,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u39 Z1998 39),(R (R Z6742 u68 68) u71 71),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2802,Z7619,Z2802,Z2802⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3741,Z35,Z35⟩,⟨Z1328,(R (R Z5613 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2154,(R Z6793 u68 68),Z2154,Z2154⟩,⟨(R u113 Z2934 113),Z7721,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,(R (R Z4918 u12 12) u76 76),Z455,Z455⟩,⟨Z1440,(R Z5968 u68 68),Z1440,Z1440⟩,⟨Z2285,(R (R Z6897 u70 70) u71 71),Z2285,Z2285⟩,Z3050⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4996 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1580 93),Z6288,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7154 u71 71),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3244⟩,⟨⟨(R Z1039 u68 68),(R (R Z5204 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1832,(R Z6624 u104 104),Z1832,Z1832⟩,⟨(R Z2649 u56 56),Z7533,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3801,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1354,(R (R Z5689 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2189,(R Z6812 u68 68),Z2189,Z2189⟩,⟨Z2982,(R Z7758 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4937 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z6026 u64 64) u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z7001 u70 70) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3081⟩,⟨⟨(R Z930 u81 81),(R (R Z5016 u12 12) u76 76),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u88 Z1643 88),Z6396,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2515 113),Z7216,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u88 Z1122 88),Z5353,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6680,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2681,(R Z7551 u64 64),Z2681,Z2681⟩,Z3542⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3855,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1383,Z5759,Z1383,Z1383⟩,⟨Z2231,(R Z6842 u68 68),Z2231,Z2231⟩,⟨Z2998,(R Z7800 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4954 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1498 93),(R Z6116 u71 71),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R Z7082 u71 71),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3097⟩,⟨⟨Z969,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z969,Z969⟩,⟨Z1755,(R Z6504 u104 104),Z1755,Z1755⟩,⟨(R u113 Z2552 113),Z7317,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3351⟩,⟨⟨(R u88 Z1178 88),(R (R Z5386 u56 56) u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z6722 u68 68) u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2777,(R Z7597 u104 104),Z2777,Z2777⟩,Z3615⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3883,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1410,(R (R Z5812 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2253,(R Z6865 u68 68),Z2253,Z2253⟩,⟨Z3029,Z7830,Z3029,Z3029⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4973 u12 12) u76 76),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1532 93),Z6212,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R Z7122 u71 71),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z993,Z5100,Z993,Z993⟩,⟨(R Z1815 u97 97),Z6564,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2590 49),Z7495,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3422⟩,⟨⟨(R u29 Z1260 29),Z5464,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),(R Z6750 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2828,(R Z7696 u64 64),Z2828,Z2828⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1337,(R (R Z5634 u56 56) u120 120),Z1337,Z1337⟩,⟨Z2176,(R (R Z6798 u68 68) u104 104),Z2176,Z2176⟩,⟨Z2947,(R Z7729 u64 64),Z2947,Z2947⟩⟩,⟨⟨Z476,(R (R Z4922 u12 12) u76 76),Z476,Z476⟩,⟨Z1448,(R Z5980 u68 68),Z1448,Z1448⟩,⟨(R Z2293 u76 76),(R Z6946 u70 70),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3055⟩,⟨⟨(R Z905 u17 17),(R (R Z5001 u12 12) u76 76),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1592 93),Z6360,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2471 80),(R (R Z7162 u64 64) u71 71),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3261⟩,⟨⟨(R u93 Z1076 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z6636,Z1836,Z1836⟩,⟨(R Z2653 u56 56),(R Z7538 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3823,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1358,(R (R Z5702 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2205,(R (R Z6817 u64 64) u68 68),Z2205,Z2205⟩,⟨Z2986,(R (R Z7775 u64 64) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z512,(R (R Z4941 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1485 93),(R Z6052 u70 70),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z7009 u70 70) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3085⟩,⟨⟨(R Z934 u81 81),(R (R Z5020 u12 12) u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u80 Z1651 80),Z6416,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2524 49),(R Z7247 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u88 Z1136 88),Z5363,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1906 109),Z6684,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z7559,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3861,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1391,Z5776,Z1391,Z1391⟩,⟨Z2236,(R Z6849 u68 68),Z2236,Z2236⟩,⟨Z3005,(R Z7804 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4960 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6136 u71 71),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),(R (R Z7087 u71 71) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3101⟩,⟨⟨Z979,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z979,Z979⟩,⟨(R Z1761 u97 97),Z6520,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2556 113),Z7344,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3357⟩,⟨⟨(R u88 Z1228 88),Z5397,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R (R Z6731 u68 68) u71 71),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R Z2781 u120 120),(R Z7605 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3620⟩⟩,⟨⟨⟨(R u39 Z320 39),(R (R Z4904 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1414,(R (R Z5848 u56 56) u120 120),Z1414,Z1414⟩,⟨(R Z2266 u12 12),(R Z6870 u68 68),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3033,(R Z7839 u64 64),Z3033,Z3033⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4978 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1536 93),Z6228,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7137 u71 71) u104 104),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3197⟩,⟨⟨Z1003,(R (R Z5153 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1820,Z6578,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z7513,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3451⟩,⟨⟨(R u93 Z1287 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R Z6755 u68 68),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7702,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30462 ok30462)
