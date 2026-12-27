import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s20540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 15906218125) (lf 112161863598126) (lf 15906218125) (lf 15906218125)) (node (lf 14430134419) (lf 1130538757541249062) (lf 14430134419) (lf 14430134419)) (lf 16175177961)) (node (node (lf 9597722763) (lf 16912769148) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 15033417824) (lf 31339772796967) (lf 31339772796967)) (node (lf 778315) (lf 891787498379329544) (lf 778315) (lf 778315)) (lf 8121147449)) (node (node (lf 46732801122309) (lf 864790095440904244) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980123837) (lf 918834387998048310) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1044925280483409956) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 123158188507292) (lf 105562780467216) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259970569) (lf 1130531058946473992) (lf 57729259970569) (lf 57729259970569)) (lf 16712016101) (lf 3350935))) (node (node (node (lf 1597579) (lf 711647910458277904) (lf 1597579) (lf 1597579)) (node (lf 131404458745999) (lf 138550545711156) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002018649834406036) (lf 10402529348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 112711552835717) (lf 918820090991370268) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 963856090620674076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 738667310071709708) (lf 2056395) (lf 2056395)) (lf 136905641238745)) (node (node (lf 100615985488019) (lf 1116999922857476160) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 954868682575216704) (lf 8523341855) (lf 8523341855)) (node (lf 7315726437) (lf 972886377069330500) (lf 7315726437) (lf 7315726437)) (lf 3375377)) (node (node (lf 12148056197) (lf 7527172381168909221904) (lf 12148056197) (lf 12148056197)) (node (lf 1679563) (lf 1130494775464869902) (lf 1679563) (lf 1679563)) (lf 68726792478765) (lf 3375437))) (node (node (node (lf 11074117765) (lf 10940039198) (lf 11074117765) (lf 11074117765)) (node (lf 16174653585) (lf 136352327729216) (lf 16174653585) (lf 16174653585)) (node (lf 122609976533143) (lf 138004279394384) (lf 122609976533143) (lf 122609976533143)) (lf 9298276040563618382004)) (node (node (lf 10671480971) (lf 864777994370547742) (lf 10671480971) (lf 10671480971)) (node (lf 136902151184565) (lf 864785694911365164) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980386013) (lf 891790796914212878) (lf 16980386013) (lf 16980386013)) (lf 2072701)) (node (node (lf 1269907) (lf 1117004868713644108) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1117002667207360584) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 1108004263508508752) (lf 7449944167) (lf 7449944167)) (lf 3408159)) (node (node (lf 1368201) (lf 131951865233436) (lf 1368201) (lf 1368201)) (node (lf 120960038027404) (lf 1130537656821645332) (lf 120960038027404) (lf 120960038027404)) (lf 139104127590573) (lf 3539287))) (node (node (node (lf 13355835527) (lf 13690830915) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 138552156323916) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900403601495457864) (lf 6124994647185017716744) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 136905775538359)) (node (node (lf 9731956873) (lf 918841537910636588) (lf 9731956873) (lf 9731956873)) (node (lf 2056383) (lf 8265060175009817395246) (lf 2056383) (lf 2056383)) (node (lf 15101321375) (lf 747680006884605974) (lf 15101321375) (lf 15101321375)) (lf 8523817057)) (node (node (lf 10671546511) (lf 131952335110256) (lf 10671546511) (lf 10671546511)) (node (lf 1646665) (lf 1117024657439916144) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3457325)) (node (node (lf 11611234443) (lf 10604232734) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 90170356006948) (lf 53331750395977) (lf 53331750395977)) (lf 132507192058031) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810471) (lf 131953073193006) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610181) (lf 138001057972280) (lf 64327403610181) (lf 64327403610181)) (lf 111830139851395719213236274)) (node (node (lf 1155085) (lf 1032259) (lf 1155085) (lf 1155085)) (node (lf 65424633258023) (lf 138555109113976) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827037) (lf 1044909887320621064) (lf 1827037) (lf 1827037)) (lf 8121131113)) (node (node (lf 117108525670533) (lf 900825489529700416) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091053) (lf 9298276005921082507318) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1107975676206120996) (lf 1876131) (lf 1876131)) (lf 3449251)) (node (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 57730333745161) (lf 1130538755527983112) (lf 57730333745161) (lf 57730333745161)) (lf 16712016073) (lf 3506497))) (node (node (node (lf 1089541) (lf 918841536031588368) (lf 1089541) (lf 1089541)) (node (lf 11745468561) (lf 112162400469046) (lf 11745468561) (lf 11745468561)) (node (lf 65426915254295) (lf 129752774836292) (lf 65426915254295) (lf 65426915254295)) (lf 139104664576181)) (node (node (lf 7527046280383705464964) (lf 1080971123422527516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 66524279136309) (lf 8265096195010743402526) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1098955282677628940) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933528)) (node (node (lf 118209782210711) (lf 107215269642304) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292335) (lf 9150593972437638709312) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 130849266335812) (lf 7852630117) (lf 7852630117)) (lf 3522833)) (node (node (lf 1368103) (lf 1080943083862753296) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 1062934733740933134) (lf 1663115) (lf 1663115)) (lf 62129722466349) (lf 3490125))) (node (node (node (lf 1543577607) (lf 11678277678) (lf 1543577607) (lf 1543577607)) (node (lf 16174817425) (lf 116561655005256) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571222) (lf 1130538760896692312) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023543)) (node (node (lf 11745353871) (lf 963857187447791646) (lf 11745353871) (lf 11745353871)) (node (lf 499755) (lf 1008900882987483180) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 972855590743834638) (lf 14832803997) (lf 14832803997)) (lf 1139548161054703836)) (node (node (lf 10478164980977407000588) (lf 112161125810252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042086981) (lf 9150548943038434689100) (lf 55531042086981) (lf 55531042086981)) (lf 7449927719) (lf 3522847)) (node (node (lf 1351817) (lf 94568603549726) (lf 1351817) (lf 1351817)) (node (lf 129757137707148) (lf 828747553654112278) (lf 129757137707148) (lf 129757137707148)) (lf 8855504637150434525356) (lf 3391835))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509769) (lf 8559964864919107715080) (lf 123709622509769) (lf 123709622509769)) (lf 135805189939383)) (node (node (lf 9731940489) (lf 1116987276527599660) (lf 9731940489) (lf 9731940489)) (node (lf 2056347) (lf 963865986225324078) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1044917583901917206) (lf 1843297) (lf 1843297)) (lf 8523620417)) (node (node (lf 10671595665) (lf 1135043458626453624) (lf 10671595665) (lf 10671595665)) (node (lf 40136939708425) (lf 698134917183275016) (lf 40136939708425) (lf 40136939708425)) (lf 13282196226605860044900) (lf 3457327)) (node (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 53331750395921) (lf 828753601303609382) (lf 53331750395921) (lf 53331750395921)) (lf 1080995317913796782) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 105565196386356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762089264516544363790356) (lf 1062950677531951160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9224480056519836713138)) (node (node (lf 42334217707533) (lf 774708756574732316) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669463) (lf 8855301932278463594524) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 8560262102494514708488) (lf 1810587) (lf 1810587)) (lf 8121032761)) (node (node (lf 954862087049461892) (lf 954868685058244672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 9150485886046581620800) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1071947978161913894) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 1400995) (lf 138548129792016) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 1130512367516958732) (lf 128106595147913) (lf 128106595147913)) (lf 16040960235) (lf 3227973))) (node (node (node (lf 4630585349) (lf 1116982327450206224) (lf 4630585349) (lf 4630585349)) (node (lf 1974447) (lf 138550679928886) (lf 1974447) (lf 1974447)) (node (lf 119311441748167) (lf 108862053679174) (lf 119311441748167) (lf 119311441748167)) (lf 136905641205941)) (node (node (lf 1171471) (lf 1134992876326379548) (lf 1171471) (lf 1171471)) (node (lf 1405189058732695606) (lf 1080950780444147742) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6241820749) (lf 7305649321597894688782) (lf 6241820749) (lf 6241820749)) (lf 1121531562716496056)) (node (node (lf 963870385950048390) (lf 1080973874818842696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702584) (lf 9298239982621621616704) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6778560549) (lf 1099005860212703300) (lf 6778560549) (lf 6778560549)) (lf 3326231)) (node (node (lf 10847144912192639614982) (lf 95667980976156) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388872717) (lf 747682760227078164) (lf 44535388872717) (lf 44535388872717)) (lf 139104127639757) (lf 3391829))) (node (node (node (lf 2617434119) (lf 12214362166) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 136352864600136) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1130537662458789992) (lf 1777753) (lf 1777753)) (lf 69826975162455)) (node (node (lf 44531361898509) (lf 1116982328389730334) (lf 44531361898509) (lf 44531361898509)) (node (lf 94905178124558540946620442) (lf 1116987274044571692) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 1107963581578215438) (lf 6510338135) (lf 6510338135)) (lf 9335178535360133824700)) (node (node (lf 10537312397) (lf 1080987068958376032) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 1008922873220038740) (lf 1630279) (lf 1630279)) (lf 16577798375) (lf 3162407)) (node (node (lf 1908873) (lf 109961766567966) (lf 1908873) (lf 1908873)) (node (lf 16040648847) (lf 1130522263792844822) (lf 16040648847) (lf 16040648847)) (lf 1957999) (lf 3318163))) (node (node (node (lf 1188989885118226438) (lf 15033983072) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 134702591025301) (lf 123159664394326) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930389) (lf 747672310303211528) (lf 136904298930389) (lf 136904298930389)) (lf 9150697582724241866934)) (node (node (lf 10134659219) (lf 1008901980485435427) (lf 10134659219) (lf 10134659219)) (node (lf 4362575901) (lf 7822338320538517733428) (lf 4362575901) (lf 4362575901)) (node (lf 15101305049) (lf 9076689879462610255894) (lf 15101305049) (lf 15101305049)) (lf 8389533793)) (node (node (lf 15100797073) (lf 138546921832515) (lf 15100797073) (lf 15100797073)) (node (lf 57730333745223) (lf 1130485978969063432) (lf 57730333745223) (lf 57730333745223)) (lf 13282196226605860028488) (lf 3424567)) (node (node (lf 11068532857727317475340) (lf 123156845821996) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 62127843385361) (lf 91269867634726) (lf 62127843385361) (lf 62127843385361)) (lf 62129856913489) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 9664225296) (lf 1335431) (lf 1335431)) (node (lf 12819226767) (lf 117659824472116) (lf 12819226767) (lf 12819226767)) (node (lf 134704738771155) (lf 1130537659237564472) (lf 134704738771155) (lf 134704738771155)) (lf 68727329169461)) (node (node (lf 112711552835723) (lf 864780749122306076) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010591510958326464662) (lf 7896125283639350624284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826971) (lf 6789068428839538032652) (lf 1826971) (lf 1826971)) (lf 136905775554777)) (node (node (lf 30238650327059) (lf 1080969474624847936) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228309023) (lf 8855355995265201438784) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 972878680488017976) (lf 1990851) (lf 1990851)) (lf 3326217)) (node (node (lf 10773348923200854310916) (lf 8264925050528321617936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874296258696) (lf 1062934733606715404) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16040943787) (lf 3162439))) (node (node (node (lf 9463472261) (lf 89619862372368) (lf 9463472261) (lf 9463472261)) (node (lf 1581229) (lf 116561118134336) (lf 1581229) (lf 1581229)) (node (lf 135804250415303) (lf 1062958374113345606) (lf 135804250415303) (lf 135804250415303)) (lf 139104664330421)) (node (node (lf 9961448974183116652550) (lf 107212853723164) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953526455) (lf 8264925065921484406828) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 747675608838094862) (lf 6241755165) (lf 6241755165)) (lf 1007731)) (node (node (lf 253979) (lf 109959619084355) (lf 253979) (lf 253979)) (node (lf 565315) (lf 1135012667670364224) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1071965570347958342) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 15503646887) (lf 112160655638556) (lf 15503646887) (lf 15503646887)) (node (lf 100344827885064449117683724) (lf 1044920335634071572) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104396091597) (lf 3359063))) (node (node (node (lf 10134560903) (lf 13087801408) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 117661435084876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769431) (lf 1130538762775740532) (lf 66526963769431) (lf 66526963769431)) (lf 113039213253971786519461942)) (node (node (lf 1225023080250834952) (lf 86869874860062) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548443) (lf 7527091332868290822190) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 891794095449096212) (lf 6376054815) (lf 6376054815)) (lf 8523849841)) (node (node (lf 8117414155484147122316) (lf 123158389571680) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15503794375) (lf 1080987064327864416) (lf 15503794375) (lf 15503794375)) (lf 16040911047) (lf 3309863)) (node (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 130855441318030) (lf 1130538756467507222) (lf 130855441318030) (lf 130855441318030)) (lf 13503584177088541573222) (lf 3514795))) (node (node (node (lf 13490004101) (lf 16107724912) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 14362329174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117012018962530504) (lf 1044909887320522760) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 66528440393833)) (node (node (lf 7748434236364146507923) (lf 1116988376039227438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 8855301946572114755638) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 828752496758816804) (lf 827427) (lf 827427)) (lf 8121098305)) (node (node (lf 15101075613) (lf 94567664025616) (lf 15101075613) (lf 15101075613)) (node (lf 57729796874309) (lf 1130512367248523272) (lf 57729796874309) (lf 57729796874309)) (lf 16712016103) (lf 3359035)) (node (node (lf 15906218155) (lf 11543756844) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 1062940781927301158) (lf 5839167571) (lf 5839167571)) (lf 13577312605488510992464) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 116559910174766) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 101165472186424) (lf 16309182611) (lf 16309182611)) (lf 132507124990184)) (node (node (lf 11476770955) (lf 16912449603) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 136355548954736) (lf 31339772698647) (lf 31339772698647)) (node (lf 680011) (lf 7969885227341442498568) (lf 680011) (lf 680011)) (lf 66528440295513)) (node (node (lf 99516339626131) (lf 1008905283517022260) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058205) (lf 8855446061760190873654) (lf 12685058205) (lf 12685058205)) (node (lf 1925349) (lf 1062939679261327396) (lf 1925349) (lf 1925349)) (lf 3293443)) (node (node (lf 1008911880251736208) (lf 109960827043856) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 57730333810761) (lf 1062934733338279944) (lf 57730333810761) (lf 57730333810761)) (lf 136905372803273) (lf 3375425))) (node (node (node (lf 1335443) (lf 878296495001272336) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 12080627764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 16844980292) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 136905641320661)) (node (node (lf 112711552966797) (lf 918841536836894748) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 8264916051025648255006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1663131) (lf 76971183210508) (lf 1663131) (lf 1663131)) (lf 136905641238713)) (node (node (lf 118208171532435) (lf 1135012670153392192) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575607) (lf 8855401031261475225664) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1044943972181000260) (lf 7852597349) (lf 7852597349)) (lf 3408145)) (node (node (lf 15369412773) (lf 8855337954478412857360) (lf 15369412773) (lf 15369412773)) (node (lf 15772262603) (lf 1130504671069667342) (lf 15772262603) (lf 15772262603)) (lf 62129722662957) (lf 3391821))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 1581201) (lf 138551351017536) (lf 1581201) (lf 1581201)) (node (lf 135804116066455) (lf 129752774836304) (lf 135804116066455) (lf 135804116066455)) (lf 9150688575524852891828)) (node (node (lf 11745222795) (lf 900806791725080606) (lf 11745222795) (lf 11745222795)) (node (lf 16711622837) (lf 7896125292435443646508) (lf 16711622837) (lf 16711622837)) (node (lf 15101304989) (lf 8560181040999756775438) (lf 15101304989) (lf 15101304989)) (lf 8389566573)) (node (node (lf 1269899) (lf 1117004865827602499) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1135017065716875336) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 1099005860212703312) (lf 7986815079) (lf 7986815079)) (lf 3440927)) (node (node (lf 1908903) (lf 136349911810076) (lf 1908903) (lf 1908903)) (node (lf 129756131049612) (lf 1130538756333289492) (lf 129756131049612) (lf 129756131049612)) (lf 139104127393965) (lf 3277145))) (node (node (node (lf 11208417415) (lf 13691805772) (lf 11208417415) (lf 11208417415)) (node (lf 31339638464533) (lf 13691240524) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691900407449987498056) (lf 675614715459846152) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 136905775440087)) (node (node (lf 9731956873) (lf 1008900885470511148) (lf 9731956873) (lf 9731956873)) (node (lf 1466523) (lf 918829989951537198) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 7305739397988488773654) (lf 1827031) (lf 1827031)) (lf 8523817025)) (node (node (lf 12819095703) (lf 131954482593904) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 1135039055949430896) (lf 44535120453701) (lf 44535120453701)) (lf 9076870068535266164902) (lf 3506477)) (node (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418185) (lf 137999715794980) (lf 62127843418185) (lf 62127843418185)) (lf 16175194287) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 136351119769646) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 972878684984377400) (lf 48933972254741) (lf 48933972254741)) (lf 16577896691)) (node (node (lf 24740152582149) (lf 1597566) (lf 24740152582149) (lf 24740152582149)) (node (lf 65424633159703) (lf 16644030584) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1071931485487497224) (lf 1810643) (lf 1810643)) (lf 66528306077785)) (node (node (lf 810733704834072708) (lf 900825483422752832) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091037) (lf 1116992771602710582) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 91264834371622) (lf 1925351) (lf 1925351)) (lf 3482023)) (node (node (lf 319523) (lf 123154966773776) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 698136016963354636) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9150666052579048063176) (lf 3522881))) (node (node (node (lf 872488965) (lf 954842291477438480) (lf 872488965) (lf 872488965)) (node (lf 16174669997) (lf 123157516910646) (lf 16174669997) (lf 16174669997)) (node (lf 103367511432038939215151174) (lf 138004547862596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139104933028069)) (node (node (lf 7527046286980976582794) (lf 1116982328255512604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 66524816023607) (lf 8855446048566051340318) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321741) (lf 1107962482066587660) (lf 6510321741) (lf 6510321741)) (lf 1121531563521933496)) (node (node (lf 819742003734659206) (lf 918844286085726280) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292319) (lf 9298167925027583557696) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 134148203872324) (lf 7315693637) (lf 7315693637)) (lf 3358995)) (node (node (lf 10846928735012479320070) (lf 1116971880881782800) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 698140415546802196) (lf 1679437) (lf 1679437)) (lf 68726792233005) (lf 3539277))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475363537040) (lf 117661166649416) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 9076770979996205891734) (lf 1062977065811017832) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69827109511255)) (node (node (lf 6420178585566483398790) (lf 1008913529518686238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516147) (lf 9150666019036560490540) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1044913185855504398) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703804)) (node (node (lf 10478164998020038606868) (lf 112163273293900) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 97926090784102505085681668) (lf 963882478899740748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7986798631) (lf 3178789)) (node (node (lf 1908901) (lf 95668115193886) (lf 1908901) (lf 1908901)) (node (lf 16040681671) (lf 1130504671606538262) (lf 16040681671) (lf 16040681671)) (lf 9298240007368015970476) (lf 3440987))) (node (node (node (lf 40133315338247) (lf 14362001475) (lf 40133315338247) (lf 40133315338247)) (node (lf 93089501971846011145191444) (lf 136353669906516) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 136904298930391) (lf 738665111048454152) (lf 136904298930391) (lf 136904298930391)) (lf 1117028513516142806)) (node (node (lf 1187981) (lf 1135001675037114412) (lf 1187981) (lf 1187981)) (node (lf 9224227824150015983770) (lf 8855446057362144362542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288977) (lf 891795194960723990) (lf 6510288977) (lf 6510288977)) (lf 8389599345)) (node (node (lf 12953313437) (lf 136350381621368) (lf 12953313437) (lf 12953313437)) (node (lf 48933703852103) (lf 1130480481410842632) (lf 48933703852103) (lf 48933703852103)) (lf 13282160193960349040712) (lf 3506479)) (node (node (lf 24741897609229) (lf 112161729380396) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 1130504672680280102) (lf 62127843418129) (lf 62127843418129)) (lf 1974385) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 11745452175) (lf 109963242962996) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726248130400632852) (lf 1130533261190987832) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007157)) (node (node (lf 42334217805837) (lf 878296495806578716) (lf 42334217805837) (lf 42334217805837)) (node (lf 100617327796375) (lf 864776898818342940) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 8781695088973470040072) (lf 1827027) (lf 1827027)) (lf 8120901689)) (node (node (lf 7822230220957683957892) (lf 963875884313002048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362592287) (lf 9298059838636526469184) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1107976775717748774) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 1466531) (lf 9664708624) (lf 1466531) (lf 1466531)) (node (lf 127557845983430) (lf 85221547048972) (lf 127557845983430) (lf 127557845983430)) (lf 15906726091) (lf 3260741))) (node (node (node (lf 4630618117) (lf 1116971880478695440) (lf 4630618117) (lf 4630618117)) (node (lf 12953444497) (lf 12214845494) (lf 12953444497) (lf 12953444497)) (node (lf 119311441748119) (lf 138001997496390) (lf 119311441748119) (lf 119311441748119)) (lf 136905641074869)) (node (node (lf 17043571204107) (lf 1135014318951071772) (lf 17043571204107) (lf 17043571204107)) (node (lf 106115288719541) (lf 9298275992726942973982) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 738668409583337486) (lf 8389369941) (lf 8389369941)) (lf 1121530463204868280)) (node (node (lf 963870386419851398) (lf 1117002666804314179) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1581247) (lf 1080969472141819968) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1108013059601662020) (lf 15906709733) (lf 15906709733)) (lf 3375389)) (node (node (lf 12282355879) (lf 98966515908636) (lf 12282355879) (lf 12282355879)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639725) (lf 3424597))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 138551887888456) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 1130538761970434152) (lf 53332287348821) (lf 53332287348821)) (lf 69826975031351)) (node (node (lf 44531361898505) (lf 1116979577060089886) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564861) (lf 1135001672554086444) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 738671708118220820) (lf 8523620447) (lf 8523620447)) (lf 8523800687)) (node (node (lf 12684861589) (lf 1135030262339436640) (lf 12684861589) (lf 12684861589)) (node (lf 12027736542807803314182) (lf 1080981566769725526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 15638257863) (lf 3211559)) (node (node (lf 15637880969) (lf 112160789856286) (lf 15637880969) (lf 15637880969)) (node (lf 16040845455) (lf 1130531059885998102) (lf 16040845455) (lf 16040845455)) (lf 62129856929839) (lf 3375457))) (node (node (node (lf 1188989885118226436) (lf 16107044899) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 134702322458773) (lf 131955757547606) (lf 134702322458773) (lf 134702322458773)) (node (lf 136903762026697) (lf 891787497708224520) (lf 136903762026697) (lf 136903762026697)) (lf 1117028512710705334)) (node (node (lf 12013723795) (lf 1008901984982138926) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 8265060178308352278580) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 1044917583902015510) (lf 123709958095064) (lf 123709958095064)) (lf 8389533761)) (node (node (lf 15101075615) (lf 138551552360572) (lf 15101075615) (lf 15101075615)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (lf 136905372803303) (lf 3178809)) (node (node (lf 11068532865973856059404) (lf 131952938975276) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192721) (lf 137999850012710) (lf 62128917192721) (lf 62128917192721)) (lf 7584194665) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (node (lf 16040452239) (lf 123157382692916) (lf 16040452239) (lf 16040452239)) (node (lf 134705007239381) (lf 1107986673805738040) (lf 134705007239381) (lf 134705007239381)) (lf 112434676557187077582389332)) (node (node (lf 112711552868493) (lf 900805692213452828) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 7896161312436369653788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 666609716033650700) (lf 1728715) (lf 1728715)) (lf 136905775554745)) (node (node (lf 47832447049751) (lf 1080971125838446656) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341879) (lf 9150503900445091135552) (lf 8523341879) (lf 8523341879)) (node (lf 1990819) (lf 1044936275599687736) (lf 1990819) (lf 1990819)) (lf 3162383)) (node (node (lf 10773348927598900822020) (lf 7527136352371890192400) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874296258696) (lf 1130533258238197772) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 15772246187) (lf 3293511))) (node (node (node (lf 10000343173) (lf 107212048416784) (lf 10000343173) (lf 10000343173)) (node (lf 1417361) (lf 117660629778496) (lf 1417361) (lf 1417361)) (node (lf 119311441649815) (lf 1130533262130511942) (lf 119311441649815) (lf 119311441649815)) (lf 134705544077493)) (node (node (lf 9961448981879698046982) (lf 774706001822973982) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136902151184567) (lf 8264952087519248678956) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369885) (lf 7305739393590442262542) (lf 8389369885) (lf 8389369885)) (lf 2072827)) (node (node (lf 221203) (lf 109964250038344) (lf 221203) (lf 221203)) (node (lf 581699) (lf 8855355999663247949896) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 1107994367903793222) (lf 15906676901) (lf 15906676901)) (lf 3490077)) (node (node (lf 8486322024707295297670) (lf 116558702215196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100344827939109294114947084) (lf 1130531059751780372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091565) (lf 3408215))) (node (node (node (lf 13355786375) (lf 13423108168) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 666607516205088776) (lf 66526426882121) (lf 66526426882121)) (lf 113038991888536552793096246)) (node (node (lf 79724190736521) (lf 810742501865848876) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056381) (lf 8264961095818015064110) (lf 2056381) (lf 2056381)) (node (lf 8523603999) (lf 7305649325995941199894) (lf 8523603999) (lf 8523603999)) (lf 8523849825)) (node (node (lf 1302559) (lf 1117024662070427760) (lf 1302559) (lf 1302559)) (node (lf 15503909063) (lf 9298276029010826690656) (lf 15503909063) (lf 15503909063)) (lf 16040911015) (lf 3326247)) (node (node (lf 3020251147) (lf 131951999451166) (lf 3020251147) (lf 3020251147)) (node (lf 130856783528078) (lf 747687708499165220) (lf 130856783528078) (lf 130856783528078)) (lf 13503521126143666995246) (lf 3195235))) (node (node (node (lf 900799099506311300) (lf 16644333688) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 1071931485487398920) (lf 778333) (lf 778333)) (lf 66528440393785)) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 9150449851752004452406) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 90165322743844) (lf 942183) (lf 942183)) (lf 8120967233)) (node (node (lf 15101075601) (lf 95667175669776) (lf 15101075601) (lf 15101075601)) (node (lf 44535120437257) (lf 85221278613512) (lf 44535120437257) (lf 44535120437257)) (lf 136905372803301) (lf 3391803)) (node (node (lf 11611185293) (lf 98967723868206) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (lf 132507192107241) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 138001057873976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1990771)) (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508519) (lf 138554572243056) (lf 65424767508519) (lf 65424767508519)) (node (lf 614427) (lf 8560181037701221892104) (lf 614427) (lf 614427)) (lf 66528440295481)) (node (node (lf 117108525670547) (lf 1116991674574110772) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980091061) (lf 1008906380545622070) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1071946878650286116) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 123158188507280) (lf 112159850332176) (lf 123158188507280) (lf 123158188507280)) (node (lf 48933703852041) (lf 1130533257969762312) (lf 48933703852041) (lf 48933703852041)) (lf 16712081641) (lf 3408193))) (node (node (node (lf 1597587) (lf 864780748316999696) (lf 1597587) (lf 1597587)) (node (lf 1433773) (lf 105565330604086) (lf 1433773) (lf 1433773)) (node (lf 1761367) (lf 138003205521476) (lf 1761367) (lf 1761367)) (lf 136905641320629)) (node (node (lf 6346382602072256233604) (lf 1008895937198424092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515577) (lf 8264952079822667284510) (lf 1515577) (lf 1515577)) (node (lf 9224371956932425629850) (lf 1062926485121794060) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 136905641107641)) (node (node (lf 100615985488007) (lf 1135014321366990912) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575599) (lf 963875881829974080) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 118753162035268) (lf 7047258181) (lf 7047258181)) (lf 3457297)) (node (node (lf 15369281669) (lf 8855355968876922372112) (lf 15369281669) (lf 15369281669)) (node (lf 13758980235) (lf 85221681266702) (lf 13758980235) (lf 13758980235)) (lf 68727060930637) (lf 3440973))) (node (node (node (lf 1105927) (lf 11544059948) (lf 1105927) (lf 1105927)) (node (lf 1974465) (lf 12885934144) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061571270) (lf 1130531064315183192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298262528114529304756)) (node (node (lf 10671480967) (lf 918821190502998046) (lf 10671480967) (lf 10671480967)) (node (lf 16711688377) (lf 8265060173910305767468) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 8781541969884674048014) (lf 14832804045) (lf 14832804045)) (lf 114852565098911132447113276)) (node (node (lf 1286173) (lf 1135019264605519939) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 8265096220299510841420) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 1108013059601662032) (lf 7047274567) (lf 7047274567)) (lf 3473695)) (node (node (lf 15637880999) (lf 138548935098396) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097464460) (lf 738675561106538518) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007368016167116) (lf 3342681))) (node (node (node (lf 13355901063) (lf 14228414548) (lf 13355901063) (lf 13355901063)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509781) (lf 7305586267904576503816) (lf 123709622509781) (lf 123709622509781)) (lf 136905775440055)) (node (node (lf 1187983) (lf 1008913530458210348) (lf 1187983) (lf 1187983)) (node (lf 2056371) (lf 7896161322331974303790) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 828744800177422358) (lf 14967038111) (lf 14967038111)) (lf 8523751521)) (node (node (lf 12819095695) (lf 1135043456478969976) (lf 12819095695) (lf 12819095695)) (node (lf 48933166964805) (lf 1135043453995942008) (lf 48933166964805) (lf 48933166964805)) (lf 1908841) (lf 3522861)) (node (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 44535388905489) (lf 1062939682415673380) (lf 44535388905489) (lf 44535388905489)) (lf 16040943791) (lf 3260777)))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 1138821) (lf 1138821)) (node (lf 11142112669538808283150) (lf 138550143057966) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 1044936279022436408) (lf 64327135043605) (lf 64327135043605)) (lf 16443662547)) (node (node (lf 24740957921293) (lf 734173611149213724) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 16912466044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 1098953083654373384) (lf 1810635) (lf 1810635)) (lf 66528306077753)) (node (node (lf 954848892909928580) (lf 900827140743299136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 7527172407557188288576) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 891803991053746214) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 1351843) (lf 131951059927056) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 1130494775330652172) (lf 128107668906183) (lf 128107668906183)) (lf 1925227) (lf 3547567))) (node (node (node (lf 1409359877) (lf 963849490866397200) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 131953610063926) (lf 1581231) (lf 1581231)) (node (lf 103366625961301253300994070) (lf 138004682096708) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 139104933028053)) (node (node (lf 7527046286980775231620) (lf 1116978477548462108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023605) (lf 1008893186406088734) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389402717) (lf 6789077437138304417806) (lf 8389402717) (lf 8389402717)) (lf 1121531563521802424)) (node (node (lf 963857191810515078) (lf 918844288233209928) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 1008911878103760960) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 135247849717828) (lf 7852564549) (lf 7852564549)) (lf 3162391)) (node (node (lf 10847144912193109418018) (lf 86871887822876) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 1130485979774369812) (lf 42336231399437) (lf 42336231399437)) (lf 139104396091627) (lf 3244369))) (node (node (node (lf 4764803079) (lf 12080144436) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1130533264412213352) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 66528440148023)) (node (node (lf 1187857) (lf 1080950779504255006) (lf 1187857) (lf 1187857)) (node (lf 516139) (lf 1080958477025542188) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 1071934784022380558) (lf 14832738461) (lf 14832738461)) (lf 1139548161054572732)) (node (node (lf 10478164998020038606860) (lf 117656200593475) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926681079912863791333380) (lf 1008918475173527628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6912794663) (lf 3195173)) (node (node (lf 1515657) (lf 98966650126366) (lf 1515657) (lf 1515657)) (node (lf 13624729743) (lf 137998776172566) (lf 13624729743) (lf 13624729743)) (lf 9298226494919463764140) (lf 3473755))) (node (node (node (lf 9740205138888510980100) (lf 15033720928) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043081) (lf 747672309497905160) (lf 136903762043081) (lf 136903762043081)) (lf 1117028513516142774)) (node (node (lf 1543675923) (lf 94568939765804) (lf 1543675923) (lf 1543675923)) (node (lf 4362575925) (lf 1008901982499110958) (lf 4362575925) (lf 4362575925)) (node (lf 12986944728738600517712) (lf 8560181045397803286550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389599329)) (node (node (lf 15100797085) (lf 136352529105016) (lf 15100797085) (lf 15100797085)) (node (lf 57729796874311) (lf 698136016694919176) (lf 57729796874311) (lf 57729796874311)) (lf 13282196222757368004680) (lf 3391797)) (node (node (lf 11068316684945203691532) (lf 116559775957036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192777) (lf 137999849914406) (lf 62128917192777) (lf 62128917192777)) (lf 62129856946281) (lf 3342703)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 112162266251316) (lf 11745419407) (lf 11745419407)) (node (lf 102762974726246480931749908) (lf 1130534360702631992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727597867093)) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015642742935) (lf 7896107269240841109532) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827019) (lf 9003056017858387312648) (lf 1827019) (lf 1827019)) (lf 66527500640313)) (node (node (lf 954862087519248516) (lf 963875879145463872) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8523358271) (lf 900825487046672448) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 101160439021624) (lf 1925315) (lf 1925315)) (lf 3260681)) (node (node (lf 1351717) (lf 7379400270195359711248) (lf 1351717) (lf 1351717)) (node (lf 118760746303624) (lf 137998105182220) (lf 118760746303624) (lf 118760746303624)) (lf 15906726059) (lf 3293509))) (node (node (node (lf 4630683653) (lf 1134996725959720976) (lf 4630683653) (lf 4630683653)) (node (lf 16174817455) (lf 109964048269376) (lf 16174817455) (lf 16174817455)) (node (lf 122610110881991) (lf 1130522267014070342) (lf 122610110881991) (lf 122610110881991)) (lf 139104664461525)) (node (node (lf 17043571204103) (lf 89620667678748) (lf 17043571204103) (lf 17043571204103)) (node (lf 12416639157) (lf 1116979577463177246) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 6789149494732342476814) (lf 6241820701) (lf 6241820701)) (lf 1024123)) (node (node (lf 1269787) (lf 1135017065582231619) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 9298276011418640646208) (lf 1581245) (lf 1581245)) (node (lf 16443580645) (lf 972886377069412422) (lf 16443580645) (lf 16443580645)) (lf 3391773)) (node (node (lf 15503581351) (lf 105563585773596) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947140) (lf 828747553519894548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104396091621) (lf 3473749))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 13422805064) (lf 16308936883) (lf 16308936883)) (node (lf 48934106603593) (lf 1071986464089030764) (lf 48934106603593) (lf 48934106603593)) (lf 113039213253971786519593046)) (node (node (lf 44531361882121) (lf 1134996726899245086) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548467) (lf 8264952088618760306734) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 891794094777991188) (lf 6510338079) (lf 6510338079)) (lf 115457101795695841518534718)) (node (node (lf 14832345237) (lf 1135030264486920288) (lf 14832345237) (lf 14832345237)) (node (lf 98531217821732469624815622) (lf 1135024762298269782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257831) (lf 3227943)) (node (node (lf 1044936279761125512) (lf 116558836432926) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 130856783528134) (lf 1062934734277804054) (lf 130856783528134) (lf 130856783528134)) (lf 69826572574823) (lf 3408225))) (node (node (node (lf 13490004103) (lf 16107462768) (lf 13490004103) (lf 13490004103)) (node (lf 6936804533563976614036) (lf 136353804124246) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930377) (lf 74772159954952) (lf 136904298930377) (lf 136904298930377)) (lf 1112522164304265398)) (node (node (lf 14161207443) (lf 1008901980485607470) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 8855446060660679245876) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1071939182068891670) (lf 843877) (lf 843877)) (lf 8389402689)) (node (node (lf 12953297041) (lf 85771570872336) (lf 12953297041) (lf 12953297041)) (node (lf 57729259986953) (lf 1130504670667014152) (lf 57729259986953) (lf 57729259986953)) (lf 132506789404873) (lf 3211577)) (node (node (lf 11068532865973856010252) (lf 136350985551916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12396716465226405969936) (lf 1130522264866586662) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 62129722695761) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 702640711203520528) (lf 1204363) (lf 1204363)) (node (lf 96218744414351) (lf 131953475846196) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771093) (lf 1130538758749208632) (lf 134704738771093) (lf 134704738771093)) (lf 112434528969722038816768052)) (node (node (lf 95118293049477) (lf 900827138327379996) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 8265096193911231774748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 8781316788803793485836) (lf 2056403) (lf 2056403)) (lf 136905775456473)) (node (node (lf 10256777031044682629126) (lf 1116998271643877440) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 9298077853035035983936) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1107986671322398776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211535)) (node (node (lf 12148121765) (lf 8855301925681393827856) (lf 12148121765) (lf 12148121765)) (node (lf 127557845983368) (lf 1130534357749841932) (lf 127557845983368) (lf 127557845983368)) (lf 9224444023324234301610) (lf 3342663))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (node (lf 1974445) (lf 123158187999296) (lf 1974445) (lf 1974445)) (node (lf 135804250415255) (lf 1130538759688732742) (lf 135804250415255) (lf 135804250415255)) (lf 9298276040563618513108)) (node (node (lf 10671497359) (lf 783715955963707422) (lf 10671497359) (lf 10671497359)) (node (lf 16711622839) (lf 9150404810258172526636) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 828740402130911246) (lf 15101305045) (lf 15101305045)) (lf 2056435)) (node (node (lf 1286299) (lf 1008918477656555596) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 1080973870188331080) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 8560262136579375169606) (lf 16443547813) (lf 16443547813)) (lf 3522845)) (node (node (lf 1368229) (lf 117658213859356) (lf 1368229) (lf 1368229)) (node (lf 100344827939109294114897932) (lf 1062934734143586324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057627309) (lf 3424599))) (node (node (node (lf 10134610055) (lf 13422362691) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579237) (lf 131955086458956) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287332425) (lf 7305577260705321746440) (lf 53332287332425) (lf 53332287332425)) (lf 113039213253971785714155574)) (node (node (lf 9731956877) (lf 864785697394393132) (lf 9731956877) (lf 9731956877)) (node (lf 1564851) (lf 819750798149206062) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 738672807629848598) (lf 15101321431) (lf 15101321431)) (lf 8523849793)) (node (node (lf 10551960982613777399830) (lf 1135039058432458864) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14430036103) (lf 1117015861346893920) (lf 14430036103) (lf 14430036103)) (lf 16577781959) (lf 3375405)) (node (node (lf 7181017131) (lf 136350046027806) (lf 7181017131) (lf 7181017131)) (node (lf 130856783495310) (lf 828752501791981604) (lf 130856783495310) (lf 130856783495310)) (lf 16175194347) (lf 3309923))) (node (node (node (lf 1006739467) (lf 16643981379) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 136354475212896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 1098953083654275080) (lf 761931) (lf 761931)) (lf 8121147497)) (node (node (lf 46732801122323) (lf 95668451393582) (lf 46732801122323) (lf 46732801122323)) (node (lf 8389107741) (lf 864791192469504054) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 891802891542118436) (lf 843843) (lf 843843)) (lf 7584096321)) (node (node (lf 105563720745104) (lf 98965710602256) (lf 105563720745104) (lf 105563720745104)) (node (lf 57730333745221) (lf 137997836746760) (lf 57730333745221) (lf 57730333745221)) (lf 16175145189) (lf 3473723)) (node (node (lf 15906218149) (lf 105564793733166) (lf 15906218149) (lf 15906218149)) (node (lf 16309199059) (lf 1130534359494672422) (lf 16309199059) (lf 16309199059)) (lf 16175194349) (lf 3277175))))) (node (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 123156980039726) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1130512370469748792) (lf 1744981) (lf 1744981)) (lf 7986913395)) (node (node (lf 7453250302387237781643) (lf 1335422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 16107159664) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 972852292208951304) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440164409)) (node (node (lf 99516339626117) (lf 1116992774085738550) (lf 99516339626117) (lf 99516339626117)) (node (lf 12684992669) (lf 9150666024534118629430) (lf 12684992669) (lf 12684992669)) (node (lf 1876163) (lf 1098968476817162276) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 123158188490896) (lf 116557896908816) (lf 123158188490896) (lf 123158188490896)) (node (lf 57729796874249) (lf 1130534357481406472) (lf 57729796874249) (lf 57729796874249)) (lf 16175145161) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 900827137522073616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953444525) (lf 109963377180726) (lf 12953444525) (lf 12953444525)) (node (lf 48934106488855) (lf 138004279394372) (lf 48934106488855) (lf 48934106488855)) (lf 139104664576213)) (node (node (lf 7526974222789667537028) (lf 1080953531236483100) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737953558581) (lf 8265060166213724373022) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1071933684510752780) (lf 1810525) (lf 1810525)) (lf 136904835801273)) (node (node (lf 118208171532423) (lf 105564056043584) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575583) (lf 8855446067257749012544) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 127550328799300) (lf 7047258149) (lf 7047258149)) (lf 3490065)) (node (node (lf 8412526040113556504708) (lf 9150666003643397701648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925323) (lf 1130531059349127182) (lf 1925323) (lf 1925323)) (lf 68727060930605) (lf 3457357))) (node (node (node (lf 1006706695) (lf 11543273516) (lf 1006706695) (lf 1006706695)) (node (lf 1974417) (lf 112163608428616) (lf 1974417) (lf 1974417)) (node (lf 8191327264458147414166) (lf 1062968269717995608) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9298276040562678857908)) (node (node (lf 11745222791) (lf 954849988058832926) (lf 11745222791) (lf 11745222791)) (node (lf 1116998273120780468) (lf 8855446056262632734764) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353237) (lf 9076689875064563744782) (lf 16980353237) (lf 16980353237)) (lf 139104664527037)) (node (node (lf 10478020865789331144716) (lf 1135019269370642508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 46734412161093) (lf 954875279644983372) (lf 46734412161093) (lf 46734412161093)) (lf 7047274535) (lf 3490079)) (node (node (lf 1515685) (lf 10470015004) (lf 1515685) (lf 1515685)) (node (lf 1062970472097464460) (lf 1130494776001740822) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007368016167084) (lf 3359067))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 136903762043093) (lf 675614716265152520) (lf 136903762043093) (lf 136903762043093)) (lf 136905775308983)) (node (node (lf 9731940489) (lf 1080958479508570156) (lf 9731940489) (lf 9731940489)) (node (lf 1400987) (lf 8265096203806836424750) (lf 1400987) (lf 1400987)) (node (lf 1826975) (lf 82468741349398) (lf 1826975) (lf 1826975)) (lf 8523751489)) (node (node (lf 8191210140077751713934) (lf 1135043453861691459) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259987013) (lf 129752774959212) (lf 57729259987013) (lf 57729259987013)) (lf 66528037642313) (lf 3359023)) (node (node (lf 8633859947400709554314) (lf 105564659515436) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 1130537657895387172) (lf 62128917192781) (lf 62128917192781)) (lf 16040911023) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852390) (lf 11677974574) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632900) (lf 1130531062167699512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577880275)) (node (node (lf 42333143965709) (lf 711654507528044572) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107859607) (lf 7895981168451274506268) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 1107960283043332104) (lf 2056413) (lf 2056413)) (lf 8121032793)) (node (node (lf 954862087519248530) (lf 918839888039215168) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592311) (lf 8855337980866691924032) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 972868784883367974) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 1368227) (lf 136349106503696) (lf 1368227) (lf 1368227)) (node (lf 119310502125705) (lf 1130504670935449612) (lf 119310502125705) (lf 119310502125705)) (lf 7449976939) (lf 3195205))) (node (node (node (lf 2483101701) (lf 1008895936393117712) (lf 2483101701) (lf 2483101701)) (node (lf 1433745) (lf 136351656640566) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151126) (lf 138005219033156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 139104933028021)) (node (node (lf 7527046286980976582788) (lf 1134996726765027356) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1405189058262908980) (lf 9150666011339979096094) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321693) (lf 675618014800035854) (lf 6510321693) (lf 6510321693)) (lf 9187586568371679461560)) (node (node (lf 963870386419851410) (lf 963880277192015939) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1044953867785797700) (lf 7852564517) (lf 7852564517)) (lf 3277079)) (node (node (lf 10847144907794593103878) (lf 94568469331996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162629) (lf 1130493676355878932) (lf 59928820162629) (lf 59928820162629)) (lf 132507057873101) (lf 3375445))) (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1130534363923857512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975260759)) (node (node (lf 9346855575561) (lf 1080971123556745246) (lf 9346855575561) (lf 9346855575561)) (node (lf 417835) (lf 9298276000423524368428) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 1098956382189256718) (lf 16980353181) (lf 16980353181)) (lf 1139548160517701820)) (node (node (lf 85837127663780156267462668) (lf 1080987066810892384) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681115941660810297348) (lf 1117004866230616140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040927463) (lf 3326245)) (node (node (lf 1908921) (lf 105563719991326) (lf 1908921) (lf 1908921)) (node (lf 14966907023) (lf 1130512368188047382) (lf 14966907023) (lf 14966907023)) (lf 9298240007367613317292) (lf 3539291))) (node (node (node (lf 1188989884648439812) (lf 15033172035) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973740181) (lf 14228111444) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622493385) (lf 7305658325498614562824) (lf 123709622493385) (lf 123709622493385)) (lf 1117028513516011702)) (node (node (lf 82814444134824463330082835) (lf 864786796906020910) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362575917) (lf 8264961099116549947444) (lf 4362575917) (lf 4362575917)) (node (lf 15101321433) (lf 8781541974282720559126) (lf 15101321433) (lf 15101321433)) (lf 8389599297)) (node (node (lf 12953313425) (lf 138549404876924) (lf 12953313425) (lf 12953313425)) (node (lf 44535120453641) (lf 1130481580922486792) (lf 44535120453641) (lf 44535120453641)) (lf 13282196226605860044872) (lf 3424565)) (node (node (lf 11068532865973856059428) (lf 117659287601196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 53331750363153) (lf 1130512369261789222) (lf 53331750363153) (lf 53331750363153)) (lf 7584211049) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 116560312827956) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 1098979474550980664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 66528305913909)) (node (node (lf 112710479093899) (lf 810737553593761820) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 7822338307344378200092) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 9076842994153359736840) (lf 2056415) (lf 2056415)) (lf 136905775554793)) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 7822338327135587500096) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 891813886658396216) (lf 1925283) (lf 1925283)) (lf 3293449)) (node (node (lf 55528894341157) (lf 7379472327789397770256) (lf 55528894341157) (lf 55528894341157)) (node (lf 127556839325832) (lf 1130531059214909452) (lf 127556839325832) (lf 127556839325832)) (lf 16040943819) (lf 3342661))) (node (node (node (lf 4630814725) (lf 1135014318145765392) (lf 4630814725) (lf 4630814725)) (node (lf 16174669969) (lf 112163071557696) (lf 16174669969) (lf 16174669969)) (node (lf 122610110881943) (lf 1130531063107223622) (lf 122610110881943) (lf 122610110881943)) (lf 139104664461493)) (node (node (lf 25840603766799) (lf 85770363232284) (lf 25840603766799) (lf 25840603766799)) (node (lf 136901614297269) (lf 1134993975972691998) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369933) (lf 7305658328797149446158) (lf 8389369933) (lf 8389369933)) (lf 1040507)) (node (node (lf 237595) (lf 1135017070347386952) (lf 237595) (lf 237595)) (node (lf 1581241) (lf 1116998269160849472) (lf 1581241) (lf 1581241)) (node (lf 15638241445) (lf 1044943972181082182) (lf 15638241445) (lf 15638241445)) (lf 3440925)) (node (node (lf 12282290311) (lf 109961632350236) (lf 12282290311) (lf 12282290311)) (node (lf 100344237589254090412032012) (lf 1130504671472320532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057823949) (lf 3539285))) (node (node (node (lf 9597689991) (lf 12885450816) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 116561923440716) (lf 16308953267) (lf 16308953267)) (node (lf 66526426882133) (lf 1099008061853302892) (lf 66526426882133) (lf 66526426882133)) (lf 113039213253971786519593014)) (node (node (lf 1225023080250851340) (lf 1134993975838007326) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1548459) (lf 7084369475098456277038) (lf 1548459) (lf 1548459)) (node (lf 8523604055) (lf 81369229721620) (lf 8523604055) (lf 8523604055)) (lf 8523849849)) (node (node (lf 12684861581) (lf 123156242088032) (lf 12684861581) (lf 12684861581)) (node (lf 14430052551) (lf 9150666047623862812768) (lf 14430052551) (lf 14430052551)) (lf 16577847527) (lf 3260711)) (node (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 122059348295822) (lf 1130537656955863062) (lf 122059348295822) (lf 122059348295822)) (lf 69826572574767) (lf 3473761))) (node (node (node (lf 9731907717) (lf 16107044931) (lf 9731907717) (lf 9731907717)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905638600) (lf 972852292208853000) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2039929)) (node (node (lf 14161436819) (lf 1008913530592428078) (lf 14161436819) (lf 14161436819)) (node (lf 8389107765) (lf 1008905281033994292) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 747687703466000420) (lf 942181) (lf 942181)) (lf 8121098337)) (node (node (lf 15100780689) (lf 86871082516496) (lf 15100780689) (lf 15100780689)) (node (lf 48933703852101) (lf 137997836648456) (lf 48933703852101) (lf 48933703852101)) (lf 136904835915977) (lf 3309881)) (node (node (lf 11611234445) (lf 138550008840236) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 1130531060959739942) (lf 1728595) (lf 1728595)) (lf 7584161873) (lf 3277173)))) (node (node (node (node (lf 1335435) (lf 878287698908119056) (lf 1335435) (lf 1335435)) (node (lf 131403384971407) (lf 136351522422836) (lf 131403384971407) (lf 131403384971407)) (node (lf 1098999269854716114) (lf 138001997414468) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 112434676557187076642734132)) (node (node (lf 112710479093893) (lf 918823944650850332) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 9150548916650155622428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728667) (lf 9002677717688710758412) (lf 1728667) (lf 1728667)) (lf 136905775325369)) (node (node (lf 10256777044238822162438) (lf 1116998268757762112) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 918839885556187200) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 108857020432452) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 15369347237) (lf 864770301748576272) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1130538755796418572) (lf 1663051) (lf 1663051)) (lf 1941613) (lf 3457353))) (node (node (node (lf 10000375941) (lf 10469531676) (lf 10000375941) (lf 10000375941)) (node (lf 16174817453) (lf 131954281152576) (lf 16174817453) (lf 16174817453)) (node (lf 118211661586583) (lf 127553751547984) (lf 118211661586583) (lf 118211661586583)) (lf 9298276040563618513076)) (node (node (lf 11745239183) (lf 864780749256523806) (lf 11745239183) (lf 11745239183)) (node (lf 12953526453) (lf 8855301941074556616748) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 78070694838286) (lf 15101305037) (lf 15101305037)) (lf 2056427)) (node (node (lf 1302683) (lf 1080976071694614604) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 9298276015816687157320) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1044953867785797712) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 1515687) (lf 123155772080156) (lf 1515687) (lf 1515687)) (node (lf 129757137707210) (lf 1071941933398343700) (lf 129757137707210) (lf 129757137707210)) (lf 139104127590605) (lf 3490135))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579221) (lf 136353133035596) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 666607517010395144) (lf 66526963769429) (lf 66526963769429)) (lf 136905775538391)) (node (node (lf 9731956877) (lf 918828892922937388) (lf 9731956877) (lf 9731956877)) (node (lf 1564827) (lf 7896107279136445759534) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 7305658333195195957270) (lf 1843423) (lf 1843423)) (lf 8523817073)) (node (node (lf 10551960982613777399822) (lf 1135039060579942512) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486466154191170060422) (lf 1135030259856408672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781927) (lf 3391789)) (node (node (lf 11745468587) (lf 138549069316126) (lf 11745468587) (lf 11745468587)) (node (lf 1071978770662473870) (lf 1130504672546062372) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16175194343) (lf 3342691))) (node (node (node (lf 5033287691) (lf 16644595832) (lf 5033287691) (lf 5033287691)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 1007709) (lf 1107960283043233800) (lf 1007709) (lf 1007709)) (lf 8121147481)) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559221) (lf 8855355989767643299894) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 972867685371740196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 123155906789520) (lf 100065222246416) (lf 123155906789520) (lf 123155906789520)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (lf 136904835899593) (lf 3506491)) (node (node (lf 12684992653) (lf 109962840309806) (lf 12684992653) (lf 12684992653)) (node (lf 16309215443) (lf 1130537658029604902) (lf 16309215443) (lf 16309215443)) (lf 16175194345) (lf 3342711))))))
set_option maxRecDepth 524288 in
private def p20540 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba68ec28b19e9346e1b08d198ada345e2928cfa9a270cdc0be4d11805e00ac6504d0f99ca0134686c7e700de0b763e887168543157402d835e853f0a7c16e82a081b700e406d8cc299eb062c3234cf183160a140d88a270add33be21d835e99d7002c096469b986201ba323c54700a206c2320c60b0d3619c213ec7eb0e5d09ee13e82d504f504ce2718357088904be0998017025d173e1d083d68b97191c28286408a07173c28185ca9017202c3b0c7f30ec11d963c6876499cb15142b64ce383b20842670c5910bd1336e04080a499a30ca414c4ccf81e204b2666c5010a0617a2665c6e513c133263c087e8998f03c40884cc58102032a661c081015119ce30586428cdf19bc28686728abf157c0dd477190021dc2660c143027a029a65fc3fd0c2109be137810a83bf077c2f441e1832207840134cbd850a06c265cc0190a3932be2a6835386760d4a619c33b00aa0d523fbc7eb0fed30c63c5871097e303d42198404978301b43a6c74d100a1c4a513c78b0fc11ece3cc88030e211d3e60c826317811c2640087b28c1f147435e860f09490d3619c834c8e03200c3cc41998312066233fc6bd0cfd1b3e19c852506f20d320efc1df05d519fe30684a48c6b14941be856c8c4f0abc3a888030ee502be31c86cc815703c4086400d81560034057447d87d2035a1dec6350c4e14721dcc3b908fa0ef2217c42f0e121d0a14aca7b14fe1b64540429394f629fc3798a3c843b132c36741158d761b34367860b0a721472087c10f001e0452035c5270331001606a8049009a0014675800501aa01ac024804b008e32bc67081c319e606f40df8cdd19ca1a4410e83d119e90876679874f19cd054e21c835e800b035403580cd009601340238045000a000433f8cc1186230cc6868161042a063c10e80cb0386003400e83a91a6e289c69c855b03760a3c14b8295052606f468b8d3b05d633f42a186850a4e15b43f187010e9a066c12d826319b2054c0854a27808a17441ea84e302591cfe1168184843b021410e80ca8d0f196c27b856c8cff1cfc06a806b019a012c02380450d0e2fc465c8bf3197a10ec2218a271a1e19fc6894cbd82c232c4099812d0652084c07980f505d60f341e7833519761292513c16117e62fc4220843f144e0d5c1e683d114a2129468885851976293c1168ce313fd289e221843b06ae289c52882bd0d6132ee0c284c302f9001e00380011b0532de12b82ea8e0f094414d468781aa01ac0668047008a00140008cb7051e0a5c65d81c3037a1a1c21d8cb1197a33446658cb3197e1a143834cb182c232c40654687808a32ec0de81c3196e0a5c14780d500d60334023800500021a1c6618cd1199632cc2a185270ada1f8c380874d033202446b08cbe99870584065801d025a0d5c3588a50997706cc65b46878d0e346468d86831a391a1e65d8d3f0d0e351265dc6950d0a35023bacd850ee932de06a8047008a35d410a8cbf008a35d41168cc8996300740964a47827a3602383c5250a861c1c6b047f981e204c239fc0d5009201343fc8ceb04fe01240258047008a338439f8d748ff309fc06a80cd0096013402380450ff23304686821519d91fe613f80d5019a012c02380450ff235d46768cb88ff309fc06a806b019a02240258047008a291c65c8161026635fc1e683cf1ae2089c3fc4a47996203540238215197d1fe6044843f06ae27a40468091136e291c09e84cd1b011c1638287f8996309fc0358049009601340228ccd1962336c06a8049009601146ba8ce09963333413f806b019a012c0268047008a33b46778cb7031e06ec2af855b0aaa06f40df8cc7198a330c6588ccf197533be02280cd04fe333467680d50096011c6ba8cb899db0584095801d0195338e2eb8a5499b7337c0c781bb0abe156c2aa81bd037e33c46778ced19b6333c6714d85900a1d32667c6850e9d333606a80490096011c39f827f045a0354025804d008e3614664c0d500d60334044804b008e01146b88217042a15846648ccd0876070c0de81bf199632cc65e874f0cee1a143468cd1199e182c3384d7197e235c465c4cc981aa01ac0238217042a333466481c3037a06fc6658cb3197a1a543a74d7182c20f3c1e6818502fa04cc6bf84c3087e36023a7c5410a4a00140008d710e0f15b404887e903321c1c3a740878286021a6c2ccc1042a34326c1c5250ada357c1a74d81894a0b6c0ac473f9b0232ba084c1090e7d360610a8ce09aff03c40954d73874235ca6bec9cf02da26d26bdc3a107b5042640987d2820b042408280269af305cc4f04d7787420f024d6c17302f226b26bac18f0ac206ea6b2cd6513c135ce25f83c09ae315046b04d6f860a35b635d86ce9ad720143c747b990261ee26b4c7270fa9359e3ea875f90121d7a3dfc7d90f7d1c2638487bc9acb05ac4e34d638ede200439b4d61800e0004292834d0ada357e3c788050fc535762c885c6901b353440647f18aae19b2385c70b0fe1356e0c8819305d53566385872501ad1cd63c2872790121cd2386c70d0e4d1db6404876c9aaf0d0c1a284a49aab04dc25d814a8f17200c3a8470f8e1e1e2a3b4c7f30ed11d9e40987669aa706840ea48079012201a6a8c7831a9f204c39f47478fb21d1a408c81310213536386873a9a9704dc046814d1a93035c39a88090e45351e2ce82e70949) (ReplayFast.packedGroup 6 0x12c02480470fd233dc66e8cb30ac208541af80631a12150c3428d1a8e5f1c541a081530e321c5c3c087d10fd21d643ce80650e5e34242a1868500e6346c67b856106bd1cbe0a9855d0356187468d85410a8e34143978cf68f7b062c0d8479d8e2e1f443ac87190f021fa438a834102a6337430e86a319ee019c2b0879d06be34242a18d1a8d47062c2a386a28f3b1c542ae861d0e321e043f4834102a6019c1af8d1b09ea15042b88d050ef317ac10b85e90b2217cc68141f98b2a07e23bbc30505d51cc60df8cf68e5f085c03147158e2a33f2344c68902a51c6e6508d11052f033c036406380c6063c14b855e8e2b31ac0268da518d6013434ec7190f021e740a9854506a51a1e3f487ff0d0d1a3e3c087190e6234e20e9c68f02a5047e024865d03a6047a34dc63519f51976016806e8187030c0134427884e0d52313c42b090e1ef440087ca8c3b1a440a945ff8a8a360a2ecc719199215aa2c7c67d02a51416664871889f30e0467d43cf8dca28fa1c6c06519dd054e68081cf02a507161e784a483570d04032844306bd054e68081d11b4233dc67c81c503563404635838d02a6019466e828309f2342414f861d0cee012c039875110061dcc158875b0f021ffc2a586a10cba341c68286070cae17fc3738a2c89f30e346358d0103561a7430e415398d6368467b8cf91a0207142a9834103560d841af84251b3a054c68081ab18d60e34350861c871b368467b8cf918d6071468084f900ca3374141838d0a6a341c2828d09053e19ec51745058356340467d837f19fe14140e28553087219aa1c6ccf918d6071427c806519ba368467b828300c232cc025818b1a02154c0d583610b1617ac2ff86011a0a340c2a4820b0b1e0e340d844f99b4233dc67c8c6b1a0207142a9834103560d841af84251b3a17640a9cd0702a6012c2a5867b09f117660e281ab06c234042a9834106be33e46d08cf71b3a31ac025818b0a6a162c2f585ff0c02341468185490b1e06c43ad87810fda176436981539a12054c30eccff06fe33ea2edc32f02f90f76133867b08990f661ec849507b913f6296840d0c391136142862700e51026401871a838b340422681c519f90e362ed875b0f021fb2109c8130ef20b420e2c1c50355074e39787eb0e2907161b48cfa8357340410981c5039e019c67b818b00b631ac0328cdd008a33e414181d31b5e06aa0e9c06500b6019c67b8c6b19f201141c68cdd09fa074c2a58d090d2e341c2a48d050bfe13ec27a8cff0cee154c103805b18d617a42c88d030d86102467d44fd9afe1a6a1c6ccf719f2337414181d309ea152c2a48d091a0a17fc1c68cff19f600c403787130e2e20143e8878f0eb21ddc27e438d8aa60e3421c858b0a0a19aa0e9c283031636bc0d841c58426340465e81d31a02071410941ff89be13ca0e2ccfd03fe071465ec1d1197907fe02281ff18d532f667e8c6b008a32f403181ff83fe33da34dc69d1a121a6c0394cbd9afe33e40228cdd197a364a6b8c5330b2217ec2e44d41860a09d265ec06f18621e561418d948cb700ec03d460b8c1619aa27cc0730c0e196c3ca875a84273404109844d83a231aa073c03901ce01ea109cd01039e33e42268d7f0426070c67b804b00de1c5c3e8875900e6367c684444d9a82084c2268cbd19ba13e46848d7f00de1c5c3e8875900e6364a27ccd7f0aa613e427a844319f614b4683860b0ce209fc14b8cf70096363a65ec2131afe012403787170fa21d646c984f909ea1a8e14181b08d2710746b8444d842633f402684f51afe113232ec6770d3a1a846848d070da6181c32b42138cba35041098cf90d4e1a8c67f8d071afe32f40374073831601ca109c65d0b1215e40e18cf70316012c1098cfd06820d7c6ce8d7f00de1c4c38b88050fa21e3c3ac81b10a96342434e869719fe1a4c6834d9d850a0a0c6ce8d089b5f35fc34d411f81da047a32ec65d1a83012c6c9465d838633dc32e8d091afe1a6c2a5818b1a8136b60a8817c99df154c1a08cee9b1f1a6c0d84cef871a33ba3cdcd8f0f3519760e18cf7039e33e41098cfd1afe1972109c1c3042536ae025806e8cbb054c67f804b00de1c4c38b88050fa21e3c3ac87770cb936a627184a49b4f05846624da59afe01ba109ccf7009607fe6bf81ff195d054e1a08551071a054a0fcc21303f202140f34d9f8d2e35c6683852d19f535060d882851b3d1e563c087fe8c3720143ed84fe881300c42048d710c361c163828794997b1c4c402878f0d2733ec19c80311a8119ce0c5804b00e7152c65e407180e20004039465d8cba13f6349804b03160abc0d8825b09fa19ca6d1c33900620d3a6d0c1c31a01367e0e78cf88ce719cc67d465d84fe0a0c32e8d9d888633726cdc7270e8119762a986710c16366a32cc65d09f619626cdcd0719f636660188d708ce700c41a78d71080e341c29a86729b2f062c2a5828b036136560c5854d0361364e0e18cf68f33054401f80aa889b113403741ff8f32200c388806e83ef07fc0fb82ea8d13155c3448d918c82341a6c7c7d10eb1363624a83be9b1719f46844d898a2617a221bc5210ad910ce21b84330949361e2b68d8386a6360638087e09aff00c467d4d758316151c27f4d71867214b46a0c409069d113638c87810f3a0d4a225c44b0926113269dc40b069d34e6024811f0006)) (q (ReplayFast.packedGroup 6 0x2ae1a2840480fb04fc0b340638d761b4202cc55d0355001e0c881f88007000c67e826f00aa1a22001c00302a6001c0fb8cff0b1e362a003c153000e070403e8561035634242a1800300b20d041af843b19fe110421f8425031e2f845f18cfb06fa18d403187e519a61fac01d80f10f86009c23083a9080e12940aa80aa80fb001c03e80b90382110c684843b19fe054c67b85470006016408f804f1966038c01d8cfb19a606b61be806281c7038c03d411f82a614142a3861d085101f603e80b988c633e203ec0030382001c02c834106be156468282a11a12054c67b854703160a1403e8cb3017206b410385d28173141408f815280fb000c0e08059009e082c03987550ff61c7c05c807b001e00e40968ca102b601f205cc0b90005001e001838f19fe07dc00386048173033407480b883ef07040a986950d061a2c67c8d091a0e110c2ae82910c81001e1b0800319f6054c2a386590a4a0d040e0805917c22f8c1ab81f7007603c46678131065606c402780071966101c06080ab0222009c1818d5a8363151c0c5828f036107de1b08153000633ec2a3838f03ee33fa32cc6590d131a2467b465984fe000c67d838f19fe0d840a9835706b2196434a86830d1633e46c88d088cb3054c2a3827f0006070402c813101e207de0318cd28383000c0e081f68c8f12341ed41f7800607340fb42b181c6032a0fbccdd19ee01440a981f7056233fc30ec37d19f50ac666e8cf700a207dc1b08cf719f20a0c0a9800300a209bc2c78d090d0a33d43a888030ee60ac42a385050eb61e043f485690ffe016c1a0861d1a0a15641af84250dce196230ec28302a6000c028826f0b1e342434285470a0a33d408fc75b0f021fa408f41f78c3a33fc66e815319f21a543448cf70316151c14181f70c8d1a260e080028ce30074052461d99ba000c13781530b1e342430e867d000609bc2c78d090a0a054c39886558a860a3c68e461d82a6000c137858f1a12150c2828cf9085218160e08cf68b1f0e3c1a08439054101f603e80ba8acb1cec16887d90efd157e3c0875a8a0b345c0a944f987420f12137c26f08c707340014063806a18d46af806284df09bc0a98cfd06ce33ea137ccf902a633f42a28cfb0a4a360c13744298d0a01cc147ca270ad909be30e8ce483a7360c2b541bf9b0215aa05cc0b900fa32820ddc3a107a9000e635815309f2000a08fc5ef0ad1047640487b0800731ac0018cf7009631ac1478cff000633dc0e981530a8e1812076c0e50195000e0df800280c70ce42928d3a808b00c4037400380c610941478cff18d6054c67c86950a0a000c022804b0092011c67b8cdd1966063c2b08443042a34240dd827f0252163c3c0871900e203340028cc51941000e67c8505051e33fc63581530d2a018c001844304dd000e67c850502a61594001806703a9000e0a9828f19fe33e434a850518d633742148d09023e15740768003023a13d42a085470ae234143bc8cf6823b18140a940038a0a054c635828f19fe33742148d090aba1a5403184250fc21f943f388030fd61f4439687510f861c5c351846300de01c469c8cf709d2000c68880cd04fe06ec08e8151045a056c0c1411f82a615940c781d481db33e4282828f19fe31ac0a9869500c61094669865d0e321e043e287e90ffe118c07684431a12150c2b6856f09ee1b9432a40ed80c610941478cff18d633e40a9869519a6197438c87810f8a118c274871110061cb438b87d10eb2141466e84290d46047c0768d0919ee09fc08e818f00ce056c2af822f0e7d14161478cff18d6054c34a8cfd0a8a013430241f78eb61e043f4869a80c7018c63581bf19ee012c338815318d60a3c67f81f704df34242a1860483ef1a240318c6b17c62f84148850519a603c43fc812f002a002c022806500ba058c67e8cb30d3a1c6c0a880eb04de07dc052450580c61a24148867118d6054c3478cfd0aba19040df8d0719ee148c2a3804b0ada141432e468f809a1a7432e468982a633743ce8cf70ce2151c635828f19fe0124302c60519f51a1e39a83308ce30a3c0e98cfe884f0cec21346058062343431a45d381ca32c207ac67f094a03d4202442988521812147cc6b02a61c541478425087210ec6848cdd0c0a33e433885d305161cc2338c153051e1c5421c8d8a8c0b1a1414385d38d1e163e2a18686851f31ac031828f00961cc2147c0630e2a31ac0a985d319ba163c33886051a12150c147865d19a50a3e03281530ff209fc1478cf7031606c43ad87810fd215b468d85230d26341c35284788c0b19c438a85d319ba01940318c6b02a615741488641037e1fe46838cf719a6148c2a3802d0ada357c302467182a6362c33b85d319ba018c148866e8b1f1c542e98cdd00ca018c63581530e261c6438b879d100a1e043e88cf70f1e1fa43ac818b0a8e06c413f87f919a600b43028d090b1e3462302c0650ff2334c0a9855d0c82341c67d8523081a0d3e19c834e8ba71cbc031871502a61c4c38c8717100a1e043e887db0fd21d643ce8cf70316151c68e81af19ea342413f869f0aba19043388d070c0a148c2b5856d0d1234142e98d75067233ea3cec1bf00c733e4031879d18d6012c67b804919ba01140238cb3042a01c406680051b4e32823ceccf900c61cbe6d28c6a80c71c541a08c6b02a61c643978781008a) (q (ReplayFast.packedGroup 6 0xac06a837b0f1a1e5c0e1861d17f2012c03641cf807a2ea4158821b042a31545fc8c2909ea15242f8807786f21ca201ec1cf170602c4251849101120f14173814105b212640a183d70682016c61483b107220a5c03b8027007a08121c8c4a3039e2e0c24c80b107ae30a41d880d106c20e44625803307ea1e4203bc4a3092202241e281cf1706126405883d718520ec402d834101a2050409e8143052e009c03b84f583a2312a03bc37900ed0a5e49581d106f2312a0e7c1cf005607e40de829717ca1c4c6b584f4839f07e414b8c31039d07e61bd8c28839f03440238bf903f22f5401582970e2635ac0e78cf5189613d40e58be489eb1e3461441cf80560a0c60881cf1896071c5f285f70bb107e65fc802b008e32bc14b87130e2235ac27a878b0f7a09fc0fc44f589ea1cac6144caf86de0e1c1c28c3918960e3462341f98e221c040a0813f03f230e4032812a8bb30e1c2a385d8974b136c0af42b1828604fc02b82b096db03940be4b698f0a0cc24cbc7610f0d033e4cb8b69019e03445bd4b6996d2034c5c9499796da2e2c06a8ba4830704f409f8182932b0d041ea407780ee26844ca8093132d3286310816684e7010c139400580560012637c62d02cd31ae28585cc8a6b14d4350858a98cb0ecc1c0834c8513076435b81f30a0a1d7440887670d160a2410740af898e0c140574c61812605322d7c5af0b6e14725f8c30b099e20046b686211685182e1ab80c90c15165e35f859709492f8e0918127004d09ce13987fc97c30d0c1df4b438b6a16b428e4a2f8c5218dc28e42c989a2134c59241f5895e204a0f8c1f5059207c2409c2f9011a0532404cd2719120da469b4805899218b44004803886a0f5a400c30b02cd1f2626787c88fff0bbc3e647fd8a7a069a3fdc5b9077d1fd60d9829e8fe713046b647ed8dc21bb45a147eb860235b23f4c0590daa0a6a3efc08903d91f762868d888fb71f4410847d98d6e1ad45a147d18e8e1daa3e7c53d0a76018a3e6c1d903e51f2e2d584b70d1d1f261858d6c8f8f03ec20847c58c5e059a3dbc3090f6d1f0e24a83c4836f06dc14c47bf86121dc626081668e871dc43a147b789821eb23d9c6830f6d1ec61ad851c8f5b16ec6b647a989020eea3d3c709081d1dde04987768f4710642524777868e1df43bb83b88f3f1ddc1db477d85e612c404980ff029d1dde30887388e9b1efc40a447d812202dc0af847d0c0a1d12029c74d0eee01540298c608eef1d34637805118c91d36024804b009a337a297c04b06e6153403787b306a90abe2978265055d1c963be874d00e10a86321863d04a21dda035c527005e1c4c3888d850f1601ac0cd872505e607641504005800a01ba150c54700961c943de824f062e08443b482a08e2f103438b46958a8e1a5431a479d95062a2436c8a8a8a0b084c3ae81f287eb14142fb83f4881700b41bf840a8f371eec21545d98a4e17622ccc59903810a5e0158047052d001600280708a8300ac2a080d50be217662ec806c886b10d421884a48f2b13341df420b84161c920dfc541037d10163088404838b0f340e2478f82a2037466d452f84ca14bc0cd478d8a621caa0d5c3a303551dd6128829c855f1dd415747818a92012c069820b00da30c40d7477f89d2061a3bec03504c6066a3bdc3fb1b51102e205834e879300e403d43c3878612341e4434b806a0d2a394c7290065109e02984268ef3188428e47738ec20a823b7c49309360f6a3adc49909460f5a3aac5450a4a361a041c08303811d4627481808e930ebc367434b88160d2a39fc3a1077d1cf6260811e8e771b340ff46a3828a061a32ac0510d450d4e2928654837f0d4c2f881be8e63101c3cc472f897e0efa38ac5230d1a15b2019c0330e291c5e296834e8d87139c195807c8c3f0b4c151460b8bc60f62294c5290d86187a2b8c2830e2d15462a886970c1515be2b884f50add1b2e34286ca8e5b0e94043472b87620d32394cd5f0e3d1c962a381ae8e3f14942b5471b8ab2038a38cc6790ad11c5e0fc826f8f3609ba38ac3b10d9d1c0e249849b07ad1b3624486cc8dff137c2e746d58ac2038a368c55301c51b3624683d681eb355c07a46cb8a8e33c2364c3751a1d1b1617c8d4a8853151c214444d8096113234ec05d19d91a6e35f8d4687bb012c1ee418980aa1e52035c18900d502be35d80ae8d2726b46be414b826e052a0afc13902bd1a3e35a86c4833706240cd414d826e05320a7c137029d051e09b8146829304dc0a4434b86720d2a0aec13902b90d5619d8354835f062c0d7468b8d6e1b52344c78d0e911a0e3c6873c8cb31e3439446418fb21ea230ec7810e310a3e3e8828e8c231fcc3d346098fe61e7a302c7f30e4913fe40084fe8ba720043b7435f90120d7a148c8090521167640487a2871f204c1c740ef902603ba2c7c7eb0ff914163fd87ac8013200c00444ff8fea1822243c7df09fd118e3ee84fe88c31f3c24344418f96121a202c7cd090d0e3e3e3848686bf1f2424342d18efe0b42150c77d05a10a463bd82d081df1cac07740098dfe0022147c703001109be02a8d9484b31af465f421d868a2fc20fcc055195d07de35d821c81f3050407c41e78d7a18420e0c19103cd056609e8158834f06340d341ab8d7e16720b3c6bb0d99054e35d86ca823f1aec36440e386820d7a05cc19304b1) (ReplayFast.packedGroup 6 0x5ac09c8009060629fc5038a810d6a0bec0ec8c55153a1d043af870481df3464004807f02d600241818a7f140e2a044ec86b505f6076462a8a9d02721d043af82910e2e093452d8277099a06543ef84f880ff01fc2cf8009140e05ac68c8c550c2629fc54089d901de0bec54e86330e820e94533407f964e002450386130232184c03f4119899a29fc4f88a5b03b217c2077ccfb14fd01fe5938a7f13e207642f8873f14b5002600489be805f07cc2828763090a19041dd4009801235541828cdb015e054c0b3859f09962652004cb271572360c575808d05f223d44788d55060a336c12d80af02a6059c573859f094e132c27e8ae10e661ce41f586050ec2184436283bb01b20ee40f981f1090601fc023802f06920b3c0ca827b04ee03ec1288adb03361d2c2048009017604640774d839aaa0c1466d80af02a6311c2cf8a07132b346417c808d03b226546bfc8e503e535f60d4829a9aeb14ec6ae4d55937e03340c38a0705fe336c6aa825104ee09e40ca80fb1a320be404681d919da051a6aac2ff140e336c53f81370d6a0bf468c808d03b21ca439987390ec207b40ca8277049a2c141094cdb9aaa32fa662ccc50016336a6afc5850c0535662d48ca49aab354431782451a2d354612282948be30bec2f8880b0e2d351e2738d7a9a332c9c4f84b05862e0c7c582499585f213f44ca4ced91ca07b20ccc7410e8a0a443b4819898ab0c7418f8aac96bb0f6c2ef85af077d2ca639c876103e12c9e6768d470b9633b4593862f1aa22ca45ab8c5496532d5c5ae4b27847235445938ced0c5e34645944d5199da31846a34d4b8b3e1f226a3c239197d34ee32683f907eb13641fa4d1b8c5e172c0c34d198dbe2cb268bca8114f61b7c53e4d138c5e172c0bf455b8ab617a2688c08f0291343e17e81f89a1b0bf46aa46b38b061aca684c35907b1079e1ff865f0c4a079a683c0c904453416066817e9a070d9c6404d0184a20a6267fc3471a4933f61608cfb94fa1b5c5404cf9891212341ef4cf789c60f5267ac0ab094933c636c895899df1b5c5944ccf999e28f2676c239047a0a4a66fc29b19bb192434541b7824a06da669c0cd0309333e53f8cc98dba2a02660c0a3099a13e265fc0cd030d32f63ff87610e891f6e2eb87da99730c146234cb38ec630461f28c10996316ec1734b578dc61b9c5ab4b5b8dc62d6a1cdc583073532be31785ca852f0fac2588296932f149c4cb87fe98c316ec3e44c5786ae0e5262ac6f916b1312e0478d48988f16e40fb4c4385e207e261cc35707b130c61f28347077130a627385e3019235ea3e1c4890f85078e35f81e305d530461a3864107712a7626d8a9c97532ea45754bf99ab21d125ccc0c517312f961268212818f0c740af40c3818e030a5eac0b7063a1f2a5e0c08d0e522ef63ff88e58ec21ce21d1c8e50a3a076447b410787461d02081c103020e009a5d4c0b715552e6606080269707022415841e784aa079a01ec03d0069239647188e50a392d9e4a789510a392d161298026874b12cc403868e87471c9c39441c187460e940e04a9d816e057a4caca9d03f22d12495c343132920066a883308fe702140e047178b561c5a3e5c4d902bd1e4619582ea8f1b1bbc5ae4755823613640ae472b89360efa394c4bb10251c9633086650a391c5e04881f28e0b07bc1488195049a09da2eec5dd0bbe147235cc4e307b511f618e847c8763137c1d841bf86da06fa105c3670ea903a629180e88277012c10540ef827603ba27fc6b909fd1b5617c85708d87137c6bd468789be10ba173c30505cd0ac617e82b08cf312fc27c40d38082034a2fbc37f1b3100d601a87168be30bec3e544f589ce13d20a1c53b0285176618087f28b97133c400406780ce1b522b8c4b918c1152625c868718c115060d98cd08a63198433285ae8a4f0bbc19844fd896a204a0fcc4b903f113d619680c900f9126609486c2885f12fc27943f5885e05721d8c3db091a13ca1c8c0b102bd0b9e3178152856312ec0a6429781ae1c843918d4f0b3a1ea40af41cf839e0f6a140c5c303ed080e274818483f3023c0a641cf998a01841ea41c3861e076419882d103330a0410641438082080c0d34135898a0e843bd40e98a8619e42b640d5850606c2069c13d0286080c05240ad803632e2035c5fb0bd1017e4be80ff12e900f638284fc806f180429985c88067310c01e8be5185214c401b849109460efc02f8ba900662e6416c813d028601ac06680e917060dec023806d01aa1c4c0f48d6b1b0a02b41a7819b007e101c12d8bbd0e4a102c38b8c11188e315c3528d6d0b9501ae24884a3077e30a402f8ba9007a2f940198b9900d633040f480391706034c1bd804701ab14c401b8bc10331017e06a80331732037c076805f17f230e40198b9901be03b402b8b8306de01745ea813d027e15c46898c1081db128c24c8143027e032c10d83d481ab00cc5cc80df00d6050c09f8061044a032a035c4a3027a12441df800c807b00cc5cc8041094604f42488143077e07ec0564033807a01ac01981bd17f101ae0e781f9170500ce01e80330396312a019c1cf17060354015804b00da1c4c6b58033185100f60e78b830056035401e8b67026a2f940e18c4b070e149c0768bf900961504035806c81db00f45d48143027e017c10a80ec83872f9461481cf1706)))) (q (q (ReplayFast.packedGroup 6 0x1f121a7c0310a560d3a4d2c54d18651cd639a83308927124c27949a39676268c1f089a496770fbc1f48b3a98d729744f98093138131565348a7b08ba293a4d0c4c5083d0fb61f683f313412ea607583c2974b35a42764b5d897e36342794b598602054a5abc62f16192d461808c468d731ae41ec4ad7897234423b5c6e916ad097e184825e83871dac0e1480389c6200a2a4c2f90a911fa603287e886370c6c56b4b1788762c5a56ec31506220c3c56e4b4d98ee0de46484b4585f20532596c92b004d2ca603383d8818f02dc0634aa789262a9a58bc06501c5005600a800b01491ae635c80e2961b0c140314b03892e12841ea4af786b2158a57ac3811a490b4609f82d095db12bc3624aeb83f60f0a56ac4ab09522c5a564ca3908a628ea554ca6d08a629da54bc4af095612a454b43bf89122aa212ac4cb077d094e12982e504aa33d23d1c50118d5106e20d87a2958f0fa45864ac582120572535ca6b08b2117c5324a6b94ea114c5354abb81c614340554303860604f4556cd5b168a0baa555c5bd19812aa624683d4954f126c1ef4aa582962a8e6cd85d287fb0f6c25283fd0f190a262638288953b024c2d48b290da9083e04985a9041d29f629c85c892b3131c1de816684d703fc135814a92a3185c53e48f780ea090c4c548cb8a66357231fc53d0c7d02b657780ad0a391ec628e8013034d0a360d3853b077d02b605680210195097e2e0862b02a5087e18c828c829f04dc10f825f029d1e4618d87908c1f0c7c54e44778cce04b2219c24f14f90e8e1808ada85ef03240c2407580ea2a0209ac13d026901d603a86e714f50a5e32f83ff088903e620080f905ca12920d4c55d0c1d01d603a8245147903ce0ec82f3052103be17b868e80eb0a543d88cd3035208e468b822d00ea2a040778a0708ee2762077c00915ea2c0c12780ee80eb0c2c56d82c5045a1f242e58539099e04f4004832301e62b244ac8b5915da2ab45a88c55016e0a5c5a685b100e903ce18583230d7604f42e58adb058a08b43e4859f0a72133c07985c90b2a0bac12680ef0746002455d8aa5165a2b521d1ca070d6e315421983eb074611de5ae811887472a8c1d18aa888672b145968aa687470bcc0ec84b1012200ba077c6b700122b1c5758ba915ea2aac17981d918aa1f7c09c80ee81e71aec6ad86210a7200242d880750a1e232c47b89510746046203ac6bb1ab62b6c39287550af206e4358829f15ee03cc03a83a1086501d60968477001601d43fe81d48f631ec40d44b2d83b20462582c30919412bde15e829a94fb0bd453e814a95e7366c5ea4aef803e0064065425784ae0a6a323c4890c8d1e4626b879085030c2414047358e6a052a0d4c1a9197d254e3bd895295b7131c63741a9847206a253ec0ff16591de62dc811e8ecf132c3b342178742085c1ed41a9997e08b40d447738602059a3b3c5bf0c56047a3aac4cb03ee059c2d885bf0ef1046618e8118835306a468245718aa61472282c4cb0b7213e2167c4cb057316e439f42898c5a047a0d4c1a9197d097e131825f0ee607b210fc2f30ea9083e3e688e50ae106a64f88245137e087c0d4820f160a2b6c18d8aec841f0a2419b820e85130c040048af515ee2b5457785d715e6076404682f9026e07cc144876308f63534409420f940e0b3c54041a9843e06a4540831f140d06a615c808d05f204dc1808327001229f457a8af715aa175c35b81d915e607cc282875d0ec6093440887671a9a083c40981a908f6337a579c59f0b5207dc5794a7d95020ae450382cf8d6e023417c81370602002406681d9059e13f440984a702ce29ec53386df0c5a29f2167c3010e661ce41098761059e07cc0f6859f04c207dc3f5800d098e043c64c4b5f84c207b210fcd51197d021610f80848eab1ccc39c82130ec20b3e167825d03d91d0e30986aa8c47095c311825882970bd425a80ff0295174e18c875484d71cdc2e9826a851b046c26c828d0e8605725aec1d913e12cb66b1826c9657007c00880a6964f366c36a443f8dce2a02149c2ef03dd0026593800905262cac59680cd030a08c409e83050d760cb46ad85cb0f92133c05786290c6e03242738d570f1a10fc2e4859307b52d6e17781f2965b32fc595c22d00112b9e13c804304ed10fe27a84e707420f7c252843f01e92b86010801301492ae626d832102b926561828639098e018a47ac0b11a111f7e1908ba48aeb15d41ac839685271f7c0048231052523c61878330901702a40ac47df801208d414a477b922e1b744ab43a7874e1dea3edc53b0b8d1e46329868a8f1b17942f3851c8b33142c2e34125824a04840134409860a1f12042c0850b310afe204879080130afc004874d947a29f43718a80857f1e34657874c80130afc00447b182d628f23c8cb5f16b62caa204c4090dba33ba3c6ca7f0e9a1e340b58cc914791e3653f8009019a33f40c2474d8012033415f81868e970fec21147058e9a10aa2f8c40109490a5e2d48091052d01fe1ed83d9074e1ec2004ca81001217c403f85cb0c5e1b8c53e45f1950201fc36e8a7e80ff01fc51e448580ca04c2204c78d16590e961d08b5c86930bec0f9880b0d1d06de19581b685a309443c8419b81de2a7203fc24500fe00242e5862f1a2d046605b87db153903be3a382d080ff00240b589d901de167c68c800900fe) (ReplayFast.packedGroup 6 0x19ac1b086770ad90126648836700aa17fa015c1890056013410583750a8a0124029856e80930dd402685fe805706240168005031a00ac5f6804b009219cc3c587e104fa151c3658053886e17ac0148c2a8093307c35e8c2f01d2110c2ae80590a3e19d41b0827f036100ae0c48525070200ac6b587e30ade2cec2f5802917f617d45f9402b800a00b40c4805300e20e042928da3080e00ac16e87e70ada2cec27d8bff027600f45d9402b805a06240298381005603545ff8035176500ae292803107020d341d58da3080e0014016818900a601c435f86bb031a010c078813b009601240d8827f022204340d1819d0b9a06bc61d815100562e420d7c6bf09420ba424b848f068212140d4843b189104ee07880430d7e12841748497091e06345f78c01068206a40d1811080e30e0429282e105ca19242a1829b0ada1f8c3f08d6b0f1619cc5f78bff00ca17dc01a8bf5176610ec3fc40538702149401886bf0d7a1aec29e80530a8615b43f187e10fce35ac3c582dd1b460d343398407075619140d0819d0b9a2fec015806f00e22e3402380cd19862e82029c53d0702149435f84a10d7a0ba424b848f031a014c1a0851d035214fc2b687e705ba04ea029c3810a4a00c435e86bb17de30f459d87e30fce35ac16e8da30092101c0298c3483131a44016413b9802035602580d481d31afc25082e9092e123c6178c1f00db0d040d440538d3218f2024c3891b5500b66028beb005a301c0e58c0f0a4a07245ba83690a9a012c0e985eb005217cc609402d8d7e1af40c68341005a303c29b8570805b2fac0c6800503922dd4025802d183a152c17282e105360d041c080490ab23054029871f0bd617b40148c1280a70e04018804b0fc21f9c3c582dd035e04ec03682071746033434e40498a9607245ba80310d7e1af40c6851d0a76068c60980530fc635ac3a48c08805b0d0435f84a10d7a0ba424b848f00b2110c2ae81a906c219d4335851f0b0209fc33b81b1181d00160e482e105ca0a640e5800516ea2fac607804b0a8e012460e8189180a03a429286bd0e3e15b42f5867700521fc40168c1281d31f9c16e80d4809307240028b7517d6012c5e581cb181e34743ac878b05ba1f8402480e903130e0460240e981d23064139865d176d014e35e86bb0a4a0e042b680e90cee18fc60c4049839600146078beb179634743a98d6b03922dd40fe81fb18262e3c0158c04805b17b460a402b805614846324005839600b4029800517ee012c339875905ba309c018806f06f63102002c02d05ca0b8414c8005009200a40c48bc717f60a1c2f68a2c8313012401486850a86014c02586730eb21e2c16e87e119be035461540498d0a150c02985eb009215bc2b4838709ee2fcc14286730eae163c369865680931f843f3878b05ba19cc5e3804901aa2fb2002c02d0a86014c32481cb05ca0b8414c8353000a08f41228189178e2ff402482870bfa2fcc5fd838715f614842b586ab0fce09cc16e865d176506261a986850a86012c33986cb0f160e041ba87e10ad2147c0c4825b0899062635f86bd031a307c3d88559185900161a98029031214840028bfa83130d541c3818886ab0d54025842886ab2f1c1438a2c86a71a142a185eb005200145fd8bc70a4217d402481890ada1f9c16e80d5184506261c08c2280531afc35d8188800b012c039878b0fc21d6416e86850a86113412d8353085201bc00284370a3e00a40d381fd03f62e6a1a9c04b00e61d6416e80d504fb0e1c6114053839607245c08b7316e21a1402941bf8d7e1aec2f585ed170a06260fe87da80a707245bb835306f22df2016c1cb05ca0b8414c81c90d7a00b40298b8116e62dc45c485470caa15743c586750cda1f845bb84390cee18d45bf405386821afc25086bd05d2125c247818d00a62fdc5e38c01009215740d486750a7a2fb421c8bff01aa2fd40c4871280a7012c029855d18a62f6432a875905ba30bc06ac3810089014e02583410d7e1af40c6851d0a3e14f402981bf01aa19d421c827c81ab2f6462c868d01a909f62a3804b0d7a125c24e84490cda19dc06a856d179a2f5c5e881890fc506fe02986bd18a6309c6288675006201bc21c8713188a06266b585f680a71af40298c53184e19d41bf84391889014e35e8389070230bc61284390ce900b60e582e505c20a640e4802d00a631bc0c483750702307a0c4c1c919b62de2029c0530d7a09f40c48b8116e62e245bb82830cda149433b81b0831309f40c481be84fb1af45e98bd9179e2f3465086750cda109433b83551b0230ca0c4c28304fa062432a8c3684fb1af43ab875904fa0b7469c806f084a00c433a8c2e837f1af45fb8bef18022fb43368525006219dc364402d8392014c0e582e505c20a6429f8b9f17ee2dcc5e38bef18020dd42ab8bfd005a1c4416e87010fce0d542138715084a2fd45ff86990cdd00b61ba800500de2e3401681fb176609cc5ff8523037e2fca5cfc53f0392014c0e58b030aae314c5c48bd9187a0dd432a87590f160b743f0800500de1c545cf802d18b207ec1398bc299b7072466d4cdf8a4217b42b44cdb97020db45be4cc9850a2bee35d868115f62c2436e8b0a998315742218674994315142a38bee99231a446194c6f986e309c1b48b80986714941b38ce49677151c2b6403d84ce00f23e2c3050982)) (q (ReplayFast.packedGroup 6 0x9bc038421f804a004c010821e84df0094009802100ee072c10fc30b099e32bc6308adb0222202a10dc24500e1083e038888b0dd2092442c41fb848e01c20e8c4cf0c5a04440ac41cb839624a4370892083971ba437d896c81472434374893a810301c4065807280ef01dc4b986f5125101de374808080e701cc442407186820d0c051807107ae137c03b407180e2143c28a85e90a0e0d0c1e980bf03a21e5409885c68147143c28a85e903f6083c467896300e2028c454821b016202fc3ef81cb0e820a046b987271706257a10dc0a306820d0c36683d70782137c04d81ca841f143c28a85e906820d0c10788710dca222a038c50f0a2a17a41a0834300e2083e26f820e80e301c428a850f0436137c43884890bd201bc28a85070fd6089c2e4421b8a1e14542f483430682083e10d83d684170be410740a38686133405183c083f70d041a184e701920f5a0e9cbf902bd074628a850706862b841e083c30996171a0e5c34300e2132c1408ae10781072615e87f4838f2e940a541bf93460f9c1f641bd86ea31d20d8c6110fad042608484ec835f353c06341a9848a01de03b8870834b16e43e441a3861216ec0a941a186121eb2065c4cb0195067e0a587b308250676185815881ab0bfc06a418b899610220c4c53503a904ee12782a90c9a087a098c6bb027a133c6ab40d584a20acc13c404d86460a6200dc0d5009a006a078c8b30f6e224a065c3430ff5006e0ff80d5007a0d0400d834300421224260893707ae014c2f1893b0dba24340bd81730195035609d80f10b12137c09d84f3098203c406a895f026225ca09dc03d0312209c4988687125a0fac26f85150a0e004c01084f30982130c49b85c5113a029c09d418989be1454287834106860f5c02980bf0bd1037e26086bb06860d1406f413b8b4a023c65241318db21b7c2c4896881e30d041c9803d10bd037e09f80de81ab03544ad86d912d9035637586d712c5020636d8924807b020401e834101aa0d941be837703a234da06ac081007a07441a080d51a460e0c68f40d586e20dac6934081807a03540e8808081d3137427940df89c2129206ac3411a4200f469a837903a234f2040c0811a4a0d9c69f408186da0d8c697407791161b9443c406f80de246c374896280df1bf403740738db6222a038c5150a1e141c28c807116ce33c44aa407180e21b9436d895e80e3258c378897280df1b94494403d807a0d040378c7719060d8c643406f868201bc1b7837b1a4101be1a08d2506d234d202ec4bf17c1014e26f892a807b00f41a0805280ab0e04681405380a631cc1b58c7480a70ddc1b28c80807b0dfc01e404f8092343a026c3410b0e0e4a025c0e107290126047879e808b0d041a184e7017a0f5a01ec341070a0dcc68f40358a02142c2e440319ada1f242608180805b13043b9402b8cc61112014cb410db62cfa002c6d914a500060de81c705c20b94002802d000200ac0e58bf7009200a414d8035186e0d040148c53050a1afc25086bd091e06346138031047a067c0fe81fb044a147462683c7172e15641d98ad9189e2c042eb8afe806300c40328c530ce61d6416e867700961af435d804517760f7401e806f18a2003c0d081a506fe191462284670261011607882730d5e10ec242403d87ba1134628825b0ff900d6016800103962fdc0158005039201240148c530ce61d6416e804b06a2309c63780448053309c01a81c90062013c0148699188a36ac3898d6b007a3134295804d081609cc5dd403d8d7e1aec0fe85cd04e60eac1a58bba805307240278031006a1afc25082db092e123c35d82e5031a00f462681fd005217f42e68c4f18820f043c0804102862e9c13c805d010203c4596404f86c20164637403d98a214b401a82db05ca0134027825b04f200f45cb80530e620d3a029c6770f261fdc3cc84070a5100f6018803c809f167c62884a1091e12740d3804300822eec2118b97078e099c20683b315e1013601881fb172e00f61d9834d0f2e18746d540358096072435e85010a7614f40d281a3189a31446138031007a30dc637854d006a1ef413f8675084a10f42978c44807b309c628867700961af402c844306c219d413f80350f7a13ec01e8bbb01e20e742398110806b1d4c6b58035069e2eec2038cc68093072c0158001005a001435f86bd031a013c613833900920d0428e851f0a7614f40cf8c4d18a20134221866a809b2fdc0c582e10d760b9414d8c530a960a14339867b0c0e157c5848abd0b42121a024c1cb0002013c5fb81c9186e31bc02686bd0cd619b4212827f0091013e026855d0aae2c0a026c00103962fdc01682e105ca0a6c6298285009a0914664404d8d021aec5838b0b0db22c22024c26f134900ae00081c903962e02000c02d000a07240158b7316ee151c292804916f20134000804f16de014c5c4868500aa15a40df83d1170d01562a387e31ad6072402a8559170e06fc5be81c900ee1b3c5b583ab008207ec06f8cc280ab0d0435f86bd031a147429d8b850e922df2029c34103921afc25086bd05d2125c247818d0886157402c81a90cd60d8429d86771ac22df41d78b84809b07240248b790a8e1af402687e10f1601cc3de8b8904fe3302026c1c900922de403285250a8e1a545bf843b009a2e2434284290ad20d840df871b170d013635e855d00b2) (q (ReplayFast.packedGroup 6 0xc040c980cd05220ccc17584a3021a13041e08420821b09143db80cd05220434282830f06ce107c28480110046146c44c891d12020e543218113122203fc30b8c9e872b0d9c06682910a0a243c3db841f061e130448e85110a360d841ca89270cd62424489864b07ca32aa086c3670326063418280af021a09d419b8854821b0044011810c861f0f4c18743dd87ba241c1538904884f25ac47c860f11a10d9e20f8366884b0fac6258c428847229c37c88aa8843145c28485d90472172220fc7c5009906b609f86bb0359102e1f483f3127d0ff605b8bf887db21ec155884e87bb0ab415588fe87a7023404788de87a32bcc39443c787f2067a181c2b5060507ae09b87830f0a084c39381eb16890ef61de896f0dde25aa1dec6e30dba2592174c11b05d10ece39986d4874b132c3bc439589ba119427940e988ca03a21bac6db12450dce37e86e912c10dc637a86e912dd0db6046814686d71b7c493419d899e06721b3c87b0dc6221a141c283109d0746008802303a10d962b2877c86c311bc0ff435391d6238c37888e6864f1bc443a41ad864e0c046ad418986c20d9c4b7412b915e229c36c88b48217248c48c86d9124d01be26181fe809b01bc1a1804c80df0624440404d809a0b1442a404d809a0d4c008802302f2042a026c35302e605e442581890a120064011851b066a0ccc0d68d5b00de19141b2812d009a04ac42743678dce2572026c18f032601321b2c47101d10d86379887481d312f40744355897a11c427943538312220442a83438dba221a0c4c18f0032008c0c984c10552114423583550312212c43483f902ee05c441e812d1082067c5528613109e059c15e834283130aa423a8011003201ec1aa851108d6038c23880230222212c42d836101fe20f423a8011003201ec2608511031e063418585cb02b20d4c352818886c30d841b28cd906f633521b2c36906de335a1b0cc5d18b60d8c62f4355855211c443243538022007c3db8c4701510d3e2498420861f2244048889e8523004400f80a505022caa095c34d0256212a134c29116d1082644386dd110104ae443812b10aa0c3c41e82f504d21b744408adb0e6a2192095c83d05ea093c134802300320d3c1868327064a04ac44382431082136c424818f102e2bbc05380c7016e1d1c65a8cad102a0824145868a869f06b46ad86bb1102221c008883d003e1b6443a823f049202944228817011a2e3a134c023069a06b400c826902560a0c1938d5b05061aec1a7428390960a9c42a4269804600441a6810b035a063c0c8819304d20a0c175884b054e0ccc42a428397660a0c5d6426984d20a9c41e885501fe21941d1834f848a0d1644388810db221d2134c34d109506b60088023027a0d34085834f1096008c00c813f068a04ac33b818f031a0d4c5f48bdd17922ed414582691836305c34b8699181a302c2a381ad18050d4e0c7818d06a6098c5e2828317b50d4e5d8828317550d3e427834585be04fc0c780190046064c1a2434d8022008c0c9818d04ee09d4319810c869704f435d830b1ab50d1614c847705350d0e169829886830a9c219430383661c1a174c4571a750b9635a84b306bd0b8626a80c685bb02346bf81f485b7133c3e485cb04be29f2154c4c103fd0a1e1828166833f12d407f819e81db03b43ad41338e0604ca12fc309160a097c6b685b300e501de2ab8d6d0b2201da142c5910ab201ca13fc5d10d8509f626a8ac509d9004e0098aac84e7004c181426f80262562081c0130205099e00983fc824b004c092426580261d5210fc0130f19086e00983a480ff004c03f420f80261772061c013018507ee0098b9883c3004c29841cb80261c920d4c01317c5066e0098bf08263004c5a14115802616ba082c013145d037e00981048197004c0f040a380260ef203bc013022901ce009851c804f004c01340718a86148c38c403f807e1e3a037c00100de2f7c5f38267175d01be3a7826504d22eda02ec03b02b1012e0798784808b0fec232841e807b2b2451e4025801e33aa010c021163e1bec5a740218dc21ba458d401b8e121e92009c013004221c40388077039601bc0c3830b0026311c10f401380e200844388013007a012c0514013804221c4039804500e2060400984c90616006c1a083d901ba037c0ac401380e2008443880770026008403880450301004e01280130616133c02e8caf0222056406e80ca80bb008402e88708097006c1a0804b07b103c633381c881bf10742e540cb80360d041ec40a782721adc190819a81032f941754071804206a202ec87f0dc2222a029c36d070e31ca010c05300370204438802102f2216400d86dd1115006e010808110e2006c44284ef0261008602e80710042032c442888b0dba216202ec08110e2008425f807100ba16f41a183c102f62b82010c071048a21640fd808110e2004c01080a701e2037c107894b1172023c41d40df81e220ec10d86ef01be25ca10dc94b010221c400d821b08ea25b210dc3e51275037e040887101be05f2078c0f110360204438801b10c60f9442f84750dc621fa078c0210026029c040887100e21b7410780f11052207c41b80930f6e208a078c08110e201c407888a3128e02343db88e081e302044388071011e0244078420f80362e4c5ca84f109de355a040c20f04361dfc10d820f0102) (ReplayFast.packedGroup 6 0x1a0c0af80d10299094e25d84b7114108664418889043207fc26d86b502720cfc19e84a7097e130c2308861107e1a0c687881902f6094a12cc6dd1111094e36e8856843708640ff411b823610b43e086890ba5086609c845108ea11a4237886b10fa219c26c8219110612cc10d421989b204e419f833b04a610ac3dd8219096212d4430883f0616222436f8c4710ed094e3258888843f1854259840e84370ce419f833d0d6a18543d3844084330cf419f82e51106130408e8339081e184c30b82871099084615f82110dea1bec3748b6484230afc1088b350dc22ce2108c6db0dda2cda107c3150d6e076417782688413023c1fe80c683f70cf419f835e83c316c401141cb80c21b420d4c4b90d89066e26f81ba832714e42c980228023004412c419180220a1203bc01100ed063e008825e831b004416d4149802209ba081c011020504c6008826680db004403641258022049208ac01104c9042e008821e820f004410d407f802201fa082c011041d030e00880c281bf00440fd40cf80220782051c011039501ce00881a880a300440cd404d802204c201bc011022900ce00881048063004406f40278022028a011c01100e5007e0088026803301446cb40118022091c0118011068a2ea400c8333066a0c3c3f54019802203ac0188019003d00c60c8818d019d007e3e480311232243c46e801f006e3562018c5170a22142428d814912ae1b9c5b3401980221f240b884df083e130401884f305a60c141848107045e013400c8032820f243c49f86f9128100ce02680330846152447386f911d1008e008823b002203ac00880e50a2e142401185c9048e0042056c093177a1b52011c5170a1235dc26586470bfa171a00cc18f0032008c0c982a507ba0a6c14c843d0259013648c889911ba082c47740379232245c1f3890e80670c4418988bc803f237444c8093121d004608380330bc6042c11a80370a220064056825300220f6413f83b0802300dc0198107046a042c12980ad009a0824493822b11ba20942f18211117e144400881910032007c05882190fbe1d043938729113209cc1388b0304ff11d423580e2841300dc1044211831e06441968d0682571374235842e821700dc4404107806e042c11680338066041c01b810a806708e40194107847a00ca056c30d12a500ce01b834b042200cc0bc824500ea0c9c4b786e512b900ce01b8211066e0cd418c83330696145c2888011003e02941a1812b0bd200cc6ad80ad11d625bc4ae808d0bae2e72056c3430696041c1938074806700dc28485170686171c008801f014a0d2c288851b027e00cc056827f020e0d4c03a85a70db625821a1c24504210c3e24784911ab5041e1088337066a0d2c0b9830f068623a4213810711550d0e36b8886863323ec47e86db0dae23cc18c88f884ff23ec47588af11aa023405b8b8a842300dc108820912450846125834b006e0c3412982110ef5094e1de891d0dae249a108c34d031e004400c818d0b0a013416181d50686237449381d9042205b444c807b0e5211d439c82530ec204d44874211863e076428b85110a12146c05688bf016e183c3a087450ebe1da409a821104fe243a1a6c8ef0dba23f210ac4bd04290d2e01b88350696209436e8838869700dc41a8337066a20e436d86d7105e20c418cc179061f0d340264037806e205a186c37106ea249a174c3fb08ce138c1ad802a858f12f40ff4291896a03fc2094259898e18b414485b50b5a059c35482d50ae60964039428389160d5c30586cd0d3a111a138ccbb03fd094e217821789c205f210ac46f09e5081637486db148502a624a80a883f30c64174405586f201520e8c4bd06c1070e2fd88ca808b12f4022414f85f2053a0ccc317033106b63c481c280ff138c03f418985c6094a0c1c1fd15d505fe10a8216826b0bec38b41338d7604d2085c189021504363098340819f0c241024037821a033435d80370612033c6ad82390305033e1998037061204340668191031a04cc2dd82050f920a42054c49b0796111201bc0cd0022007c01b80a506960ccc0668011003e00dc05480a502ae311c0868132806f043401b80cf0a0a04ce0a48074819f043406681ad06660d2c0bf4037819a1aec28b8509026600dc18081ad0666356c24887eb0b9208d457780ce806f00dc0868cd2806f04cc28b818f031a07e41a5830b033a0cac01b81d50b9609c40e882c683f3043465f414986e6249c3728918806f00dc3e44133821a01a409980fb03f221b408680cd09560fa418780d90e461814393878702920a0c0c3836b11210a0e08680cd099e0d2c1868333030a0cac1ca88550a4e0fb42048282861f0c3c048834b06660e5646e86e911d907e6086893d072a0c3c1a5833303f10e56086893d00d2145c28483c10b9224fc20580d90e461c9c1ca86f7099e0c2c4a0806316ae07421e0c10d127a09140fcc90f0dd22522099c1cd00d204340668133033a0c3c0fc80d907a624f41e0840a87a703341f483eb129e0f06122818683f30c3c08687230e4e0e540fc890311b607d444b4395927a227c46f84af168907e63918727021a07e44488cbf114a0dae0d6822d111a22541b3c4d508f907e617a81f88267064c0c68d40821b0d9c086411386ae04ca086c10d02f22152086c367021a044c20f891d06d62462089c1910d76))))) (q (q (q (ReplayFast.packedGroup 6 0x26245028179137a29641938d0f0e66353c3078a7884a7094c53c432782e6275a096c67102590c6623a86b281df12cc30c80ee861f12fc2de873e861b0f9464d413583b204d217ec6250c620412172cd4905610b6e5fc87de858f11d40ff42a9816e035c39087231a9e16743d480c684e70c44574426d8dd22d5212fcb250dca2c8a12cca770db629e210fc21f14f1066617d819884a71b64539421f843e29c20ccc1d90331087e36d8a768437167c05640498c26167c13680490ffd07ee26585c309f10796238842e829b11c4163401b8036086c44486e110f9006e00d821b11121b6c441401b829a1a0c444801b043612bc09b833f067a1adc2698460829b094c1d188671112086c37288770036086c257833d067e134c09b86b7071e1e840a5825306722d440a684eb10c20ed42cf82e7109905365a8801b043612bc19e833f09a604dc35b838f0f5e0ce420786130346218400d86d5108d00461448467002216d42d681258cc6197c01140d583ca0492031c5c100c503461ab83a119ed012604480fb0339006e00d886f107e012406880d51112220c18584cf029a210c0b5821e829b219c22e885d0952096426986b708a204e4190814d03f6045c3a087df09c60d5c058844704be2a9a12cc25910cd09c62c1839284bf01dc2254133812e027c00f40d581aa0344402888281ab034444480d50dc2259a06ac04904be222413884d30d6e0ce419f833d0266250c25586e909d61f2448f859f02d60ed446980d50f4109c6370888884bf21f422c886a84b3114c43540499112086c36d804880df2d440c240499112086c41f8253110605ac12c8049118e0e8c37088d280930cbc2698339067e12a42e58613081e04743ea84ed00de0fa4024425984b22d44372887684b3218409c84d30d6e0ce419f833d09560e3c37087af0fa6172c276861307d2103c0ba882b074620ca129c8890436087e3748856804f19a4013421b803621ba0e2c1c5089d0866267874a81ab04e41c740d18db62222037c8c5118205d45a8882107e62332027c6a502cd01260b581751041006e12f81790036013c41f401b8092101c00d821900de2172027c889009212d409b80d104be006c19c833f067a1adc230838f0d061ebc0a58411081e03ec309886b109a035402740d18036034426d84d91299034612f81730036232426b88d8809f1adc09b804f0ca62142024c0491111013e19f833b04e10126024885705ca097c068887d10ce0e8c238814502e605ec027868704a5013e12c81370d6e0cfc19e804f09ae118434188831a1e2062068c25f01a2218436b86df11062d4443b40d1826e12e410f80d1043604dc25c8173043d034610c80d108b6217210fc01b00920864485891508b6034210dc17b009d034635b833f06760cf426b864b0c4d013e35b801b043224bc46480d11059006e00d881902f6097a00dc27310c2013c232886705b6097c027846b08a2006c25882fd0f6a05e410f821b0551087e458821f11590bf616d825f06720cf430883b7011e0b960bc883e803712c412f804f08a20ce419f833d0bb200b42cf861300350b6e10c885d04e60f944304273809e1194139886684ff16f433c4273809e11ac139887d0dae2222139c04f08d621f413f82a911061ed4304825f009e114410c8b5106720cec42e887707e209ca154c4b504be013c2288339067e103c309802d110509fe13f883e843f0ce419f821e84ff05e412f42738ace0e2a12fc04910ad013e024804f10ad03461f284db0972097a027c25909ba08640bc804f09e605ec25384c102e609cc40c83e5118624d449c87d909b60c8417e80d084e709fc44d404f809e05ec40c404f84b213740b9804e84bf0ce419f833d026e023c12f404f87560a641298273116e013c4b842738756094c19c833f067a1adc41f8137011e0edc3d087ab071e1a0c26d82b111ad013e19c833d009d09be19b81d484a7094c45884b91289099e55d84a484b31a1c430411b89b2046a024c04910c2099c1678259110509562dc825484cf09cc43b426589be13d406486c30b9e179c58b868680df219c22a886a809301bc137832f043205b40b880491272085c26086dd1269012640c8049107d01be444826504de01ba132c5db019a210c26d8265026e1adc13982670dba220a13fc3e5103909be137888884e307ec3cd404987ca0122137c2db0dba1b8c138827f05ca11ac186826f02e20aa2186c6b7067e0cf409b84b90daa20643998171071e135c46442e584e6220c40c88770f6e05c445d427f85b609fc10c83e510b909fe024827e84e30864469893302e220cc1f2804904e10b6e35b84db0dc61b7416d886708e221f216dc13908a209cc19c833f067a12c41c787330f5e103c309887711061edc2e588470daa20fa15fc05b00f5006e1da801b081d0aa60bb888e84e71b9c444421984e6220c10c82a8853313042794217842e13ca10cc21908ea21f43718888850b185c0cf426f84de208213fc84302da20fa139c259043109c60b688ac84df05b440e42198432215a10dc4bb06720cfc207861510f908660b982191085012619c833d188612e402442198432130410d4269988e0c2c0be4267867e0cf4132887709721edc1c783b3108d099641f81771031097e20283b6829b04e419f833d08c21a240ae40d182720cfc19e84610d12) (ReplayFast.packedGroup 6 0x414026835b0ae606e41db402f805e264a060c6fd0dd202f40b4849901822a1c1b28087018b0c444e38a630a9227e2060c23d150d00c615f802793fa1aec272813f0062071410c830b0f92172c29c83170b5a0dcc19581290932030406287f3004e0c9c1508105009a04941ad85730372158a1b9c02f13010c5e01881c5049508663bf81c5806202f40b4849900ba07140088365146e29144f389b5144a28e450886b7063e07640d341c580860f741b9820b147d01761ec8a448063017418480bd093200c411e804308020c5c522403180ba090404a4027899e1aec1fd8031074e0714013821888032be43728afc87fb278c36a89b087db07cc1efcd6709d90f7654886e515250dce55f86e515810c5e05e86b7062e1b941028a3f02d22b6c11e89b51472279c0ec81a714220d9617381e7081216d40828646834f0be409b824f06c900be0d3802f06e60f663708a4086e7069c52240b989561c8c302859d0fae0eec24084ec805f069c1b98a450d6e1b6c05c84e914861a8c01743738732279a017ca37144a27f44da84ab0122076465787c91422167c01741a7834e0afe37d86e91515069e1cc86e90dea2a342748a6313f2024456e8a0f030e32bc3e480870b3e265a017c24f05e600ba021cb190dca2c7a01cc039057d01060d380430082067201cc03906e50f56666819087a71884315807e879f26441e0c6db13250ef61de86f70dca26aa1dec9a90dc2269a1d3c6bf074d0df61ab875b06f90ede331856286fb0d5c2718c3907361c0c1be43b3931a1b944c940298fda00a21d4caaf0dca2ad205ac0b507510dc637286e115050dae55886f7156901ae2c8854f00d5094e1b880b58db60daa059c0b50166094a1d8c3b10dee1b8454343b195161b9454143a9951a1bb4545439b86ae1b32015c48b091200aa1ccc23900b90e5625684ab14c1042626a810905c10e3e50786db14190e2e52a86db14a50df62cb85e886eb13a410841c7895e11740e3434b963a1b6c58f4345840a2912183c38906fa31d202ec23d00b9058e37a81598dd22a3202ec05d02b22674372899e82b31bf437489a8813b056404e405d80ba0a0404e805d0502056637e81278dd21bd45b1405d824e0254093805d068a0272093c6fb0dfa1ba45b086f50dd21bf402e834516c501761ba809500ba0dd42748d1b013b027436d86e51661027659986f1167101761018375037a1dfc02e8095812a1b843728b2e812b2ccc37b8b3680bb0f3c2718b330de22ce42678163031e0d6c02e8095013a113c24d840101be0f5a02ecb330de22ce4267818f06b6172c18381590016017423686a10cb6048c58a405d96661bc459c84cf031e2c841a5805d024d0dd637486fd150d0c6e245872a837704141ad81ba84bf097c17342978c762682141c5bb051109c623681e386ae09c20efc3cb0869032e0a085f080c70c24315806281330fa41f98a5c803f032c04c801e80bf017c4c341bd87e60fa458c4163899e198c0c740cb8196007a091c80900aa06f468f40b9863e0c6a04ac09506e9021e51982a7144501760b08087013a058c091812909ca0c1c09e835700ba0a5c05c81e305060e3c0ac838b0916123c01581de871f00ec1cc42838aee15fc011405d89ca0d5c141805d0735049e1ad86630895032e065872c810f049c09180cb010d0e2e272830707be33e41d4815906eb0274039411187de2b1a043c123060e01cc088809502b212340434373807606721a5cb1f06962c521b8ca8b08be29ba1b0c4a906c10dae3708a8886c312ac5a3435386a62ad43768ab686a71b6c3708ab28697117467f4343867e2a1c3788a8c867f1b6c3728a84867308e4003401794ea1b8453c400b802e002c08842b9800e0914003898902f201d4139ca730dca29e2003c21f067e13041a182b906a6001c0be401381fe0c32003c33f0686087c3db835314760ce4003823106c20d2c13989ef0a922a7c3718aa0800f0cfc1a18353043e28ec19c813f09be130427986bb060a02bc0b38d6d08f218dc314804d020a342406281650182001c00980790ae90d865a586e316910ce610f84df098213cc3db87c5029a11d419c873d06bf18ac31086a1020a180a19cc98914b20ce4006821f0b3e16d44c489ef021e087c1af86990c4204141188a7906d6329c3698caa86bf059c16982d706be03242f18b2904450d7e1af836106d70f9454a80ad15bd0d866548ca3081a326a1afca9b015a2b921a9ca3b06a629e43718a7486a7087c1a1880500a20cfc2e584c1131207fc16385df0d3229e452c8a651496040e1f283471a5a1b4c69440db8c5200cc08285751a120d6406d805707aa06741d48102869b16c405142cb855a13f44a8872705962da21a5ca75055a28621a2c30915b50d0e5398a3b0dce29e219fc33d14e1041e1d0867f020d0cf651d86e914f106c6255845d068e13b40d883b881e71d7c176831103b22d7c07941978b46065c0f8425f8b8216cc01141fb84be1bf43748b52814302840fd433b87d60aa2139c31504e50ce619c8091011e2a3a19ccac3011a2a62052c0a51ae50cde2cf873e843f29dc10f86dd14f10cd62c286aa864f1af465b401b8036118a147c01b0c35094e00d828e843f087c51d823504a5087e51d821f04a628144c4832702e6275c05b8179137a29e43ef87410e4e1ca418789ee864f)) (q (ReplayFast.packedGroup 6 0x1ec18484c10d76000c52e8a3f14120c4419c87c500c61efc3168a1d1ada063c3098a6905da167c2d9857909620a444e0813d02ee05b44c689db150e183c3a08d4f0b3a1e0c19882a5054e137c1638a2d149e028c0dc83e5068e1ac414f83b508d60e7c07a429182960d0439b8a2d0e12028c15e86b108a211ac14883f914e50ce60ce8a868007000c51b823b8dce298a0ceca3f00771b8c541400b9a4e34fc1bf8c88800701ec2608003066a0b1c184833515b613040c787c502ee35b42d9805f06720d2c1a3820103fa067400582250af2349c2f78d2909be156c03b84f3009e00ea10bc9cf0dce278202fc3e307d6260a001c33500f613041638309098235b40fe820104762b6c3e2810f042e013c19c834b07c60d1c0018cd71a2a328c131805f011e26ca1a5ca390dce29ba19cca350dce295219ac33514821b7c52243358dce0a5637c8a8a80771ac401d81d4841312c4154407b852a0c5c03d8335062e0824281807b069605ec4f98179034e1ce43b0898d026a0ce21a5c5a50db205ec0bc800d0676264c1f58ca486770cec048808f135d0cfe10589c2867725d40498978841301ec104833594ba1b64531420982f2082419a817b0412263403d89c11a1e1ccc6a78a870c1e0ce61168a08866b05cc4ed420980f605ec36c81791af2169425b82270412264c04789c68413283c19d899280f72a345428a6102f626440b989df00f608b4506407b87d6136c1048179138900ee01d847500f50c9e0b689d2862f0b745228a8706071bcc54642dd85ba1b643738a4285bb28fc36e8a8485430bf4301427d8492344a12fc2ef06220cc210cc0bd0c8d084e31782e7056e16d42d680a30669071e05186aa81ab0354168415f81120eb40af4011838e00440f5c1eb0dfa1b9452241eb950e1ba451f4011845a00420f1c9f30dca27e20e3c2310021071602e81c50df62a2a0e2c6e10dd22902094c20502c62912078c12901e106f64e786e913c106b64fa86d51385069e4f986d5138105060a0836a82bb057437086e5159505d60d386db0dc22b3a0afc7c70339025627480950ed61bec37e8b6082831b841d440319ad2010a008c011037a00ae50786e51411009e50586e1141d004601384a90956004401580310746295a018c027095600c43708a62806312ac52f402b872a009e0138a630056009c00881bd028200c41b38a87041635920aecacd0dee2b420a0c0270056264a018c39913f100ae0f18027002200ac0b789e0805700440e281eb02be009c0188caf0056271c65784d502b60e8c0a0815d09d905060f38451150e06b4105866304be27e2015c14108da0d5c015403183d6057c0e28027002205d418e84d507462a1c5378a2307ce071c0a58a550e6611b46a78391006107ae0af83b083c7009c53141c582be0d0a0dfc6d5012635fa0bac175138d069e56886ed15a5009e3728027037a29720b3c1370aca204a0afc2490021009e18f86e50d6e00440de802707320cfc0af816b06e20e8c0b3898d14d227cc4e081d915da0134058859f09320b9c51681a71439059e0df835708da16241c9415f837a009c1cc86e5131a276c1b389f2804f06f426986e5002207140f183a302be11b40b7817506ae00ac53489db1382287401387330295057e00881c503c60e8c0de831f09a61b940b384e302de05d45348a4f13b627041f0827d09da071c08b87d5143a1c9c0f384090daa122c4f9815f04bd078e0de833e838b0dc40dec245002106b631782c10d59063652a845d14dd059e2748c5482bb138c3ea87270fa6353c4f08a6f138e135418e86d5029605744fc8a23022e079c204825f0916057e1ad8663089d05061f083e71679049652a834714dd00861f383e91319004601080110dd2298a07cc14101f100461d5801082271f741ea411187320ce2070c3290605030617c81ea81530bbc0d6407f80a20632026c2f905b9010e25784ec802300441f080210dd2295402182710042004437483e7150d010e15f8020806330e41be8557022500be188831515c50086010834b002200bc01083e116261b6c58a402f805e11b40f18021013900be0108374804f0c8402140218062009c008804d005e04444cd875100fe0082017c03109d200bc0c2404d806213a40c2801107c2009c026802f162a02a403fc0510a1a14042ef80e500fd02a63708b10805f0134017805c809b00c43a8404386ae138c6a7881102be0574058811718721c0c2e88cdd089d00c651b8011004e0f841f4803080670c140198166806327f45228981146a1adc18f80bd02d212641cd89b5144a04dc0d089e703b21b5417c873304261b841278a4108122842013c0430022009c0de84e907c20f9c587899d012a0604017c46d06ae172c1c98c570d2e0384089402b85ce10240158ce1077d009e0de804309ca0f841f38b0f1666267405e835706fa30e41eb8557015211b43708b2e802300bc3748a0f004e00bc37486f5151a1ba44f086e9057e1bf4543801106c20c44537803108a211740f18a548063004453784d509da1f4c3ea8d4f0e4e057c05883651446052c01889c6805f009c01740318b9601442ef83d2805f0d14274805d148a1b9451f87510b9601440c285df01ca0f4a013c02702c60d14013c027005e1ba4507402f804e13a4374803101820e6401781870f92172c29c86210496) (q (ReplayFast.packedGroup 6 0x97c5148a5f04ba084c50a401380be27f44f18a0f12f6024436e8a0d0982014400686e314161f144fd89b1029a0b1c501810f002627fa028c5cb098625ec50781ff00c6282c40280510d320b1c50185df020627fa031c9fd0dc6283a02fc05f13ce29144c081d900c6290c17d85ab026a06fc3ae89b51a9e05b430789ce80c726044f384df01220c7c35b81d9098213cc2288063001a26d425c86d505f206fc02481670e6e167c3848d6d023e0c143098a1104c201ec10a841d061a28d203dc9b5097228e40878417075e326a031c9e709be02440ec81450f92172c349859f0b6a16b405b860f05b61d041f2875f146a07cc17980db1421017e02f8063017602ca031c4c30166021c2d586dd1326024409a8763029a0b1c3208a6f1862295202fc05f001a0cec03189f913ee25e44d784c10dc627d43e2814d058e27944f6810f002627a2031c05f0676003418881d900f6031454689c50d6e02b42a480630dc6167c1528a211512053407883190b060a82078ca6d14a60f941a38ca2818b130419d81ff018a0b1c0a680f10b3e0d7c08f40f1815a1ffc4db8cb31375031626081d90622031435b86e3138602b4031859f1ade287a062c9c71516031405682ad0b3e35bc511407b83b20c444c889751326130425c80ad0a921adc2cf814f1ada0c144be405f82da130c02f89f913ee27244bc860f0f921d042cf859d023a07fc22886e313ea2014163846b13da27a415c84b107ca30c41a383f902be0ed202fc4c301e2024402f807b13be1f24402859f13aa1ffc16387631822274203dc0b70122130c18881ff058e11ac15c8bd509b21d040e9875f07ca1ffc6a58a5280bf130c02f81ff012201ec5448a8b0f92183c2cf8cbc80f703f42cf87c900f503f605b80910ffe1b8c3ae87631a9e1c345ea80d7000e0f942348a5481e3130c4c8899312ee1f242e581390b6a16b426f84f30dc6263c3e2807f058e1a9434c86a112fa01042ef804512fe06e40ea80390ac502ee2d580ad0dba271a059c6dd13f1024e52086d71489021e37786dd15150206123800280f71b8c546405f93ba1b8c4f04035806a012e12280028093024c67686d4806b00d41188002806b281c01a8cce808f0c44153824f0096097a01ac74d147a296c001803500f628ac02f8a810d6e011c0ec82ef06220a9c127806304be26fc3c287c90b961d7c3b6804880f728f403d8c610482061a03dca810d6e0c4410989f11436076403189bf00a21f2440281690a1a14042b986650b3e299c4c5809116b61d8c0828641186229340dc8af680c712e4049814f0a91017e4f88cb118c20a0c0d18a1b137e04345334047943632bc173821b137d0116153824f041d00d600182470309000e00188f70006006e53d843f1479000e03d8003047217642cf801b14ba27cc1168a0903b205e44e082f9037d006e2ec802d0a7217242ca859106021aec00d87c5074608b40bc810f006a27ac5008a631372285452b81d90bae0c7c35b813705f2052c07f8733177e0ccc04040358f8a0e8c087817b001a0cec01a89e313f226bc4f289ed0bae03fc64e403586760e8c3e285d90b3e1304163805f006a082c4fd8a030eee27fa01ac3a30bb2167c4d889bb135a08244ba401b803608b40bc80350dbe283c4e3820b13f100d64fa833f1415006e53186df14bd000e03d8003003627cc51f8a5d150e1adc18a80450f8a287401a89c1034e31ac25c87330e721c9c3028785008e28240ec814f04bd011e4088d4f09721f1450e83150d6e1304117898d0a4e0a940a782a703ae076c0ee8a2d0366018c4ed80f114e6135c4ed8329040e0c5443982c70192293c11183e50ba206a406c868b008e192432786510176095c38e810b0a3e0a3a031c1b306522ae43ef8117016207242a0822305aa01da01ac7c5143a27cc52e84c10d7604f440285cb0f9229a430986210b3e00d40c9806302ee2632031c4b1062a0bbc04884df058e129452783f707ca0d1c1dc87a50f561c243878765082a018c19840458672006e00d804513ce28dc4fe820b136a0764522816d139e04640bb8980808b08ec02286e713f10116022801b0dce283c10589c6808b0cd400d84c102da20140bb82c70b52017c373834b042e283c4c984b101220aa200dc4c1010e28dc4f385a9024a26041f58091003626d425c86d50e661ce43dc86050c221c2c06c83b9077612042418a45066a1f141638a11146a1ddc1c0837f06d228e42fc862d0da6011421580068037021c4f38125130228dc04883eb0b52214c26086bb027a05b44e78a4505b6137c19a87c5100a172c1638a110f9228e4309862b0c4228d401a84b1068e17240c983b90b1a12943d287ab0b3a0fdc38486590eca1fbc207841501b207c40cb810101fa09841c480b30bf2175436984ff003504960438a3713ce16a426083350f8a28440bb89b509be0b1c51a84f307c61ddc2388a38810f08ec19a818f045e1b9c4fc82ef0b521b9c19d87c50982271c4c986d5153a06fc1f584250e7206540eb82cd01621814308854901b20ee4152808700d20ca40d982c7044607540928d710511063e19a87c509821aec09e816d100a172c3e486130c42167c01a819302ee1b9c10b834b13f2264c511831309620fac04884df058e129409283f707721e943d587090e1e1d9420a852700c7098c0f84003844a) (ReplayFast.packedGroup 6 0x2d6a0a7c1d9023e0bcc0a08127048a051c40281a50f922b540088a370b3e0b2456483e901220fb20a3c24502510506122813580621dfa093c2450389049600a83c8823f091408ec03113021ba44c9411985c202dc18e80b2821b0bb447840fd94d21b9453740939506024c5344031848600c2079c453078d004e1fc801281b7332c4ed4031848e07aa00bc01700622732063c2f504d500860108002816b114406d401784b6005a056c2f1059502563b781130e05017626586990ece0d3408f402984b6005c0148229009300a404a8239040500a605a80290022025412d801700ba08d40948caf042606f419e80490dd2298c4fc8a33015a271a04cc11914f100a605a80290316096c04c8016816b0d0c1d8809504b6005c27481eb0466344a04ec2f91afe2d1204cc2350251010e07e8042812b096c00b8095046e05bc0f5409580ba096c00b8095195e05ac094409589d208b40c3405d84b6005c1d882bf046a0172014c3b1197202d2010c0210132261200bc031002e0914014834309d2090c6894029848a0ec200bc029002e1bec37a86e9151603cc54640178052005c018809514820d14024ccb9196232bc1098a3713ce26d45938048812b1b845224029813a00c42748029030101264e785d3144900a626784090129005e0638029009200c412c84e904fa005a063c273005301240928029049204d2014c049026a00445a880270052049c05a4029802200a41e08b51132100a60088b51005212b42548a6c805313540638d4f0fa61d143b48399005209c41c5811d021a063436d8a6c805302dc008831d02ea094c671811d0ba203440144135868600440c583b0804706ac01141258062049409a86db13c104d6008818b13bd04960248031028200445a8803106a501260138049028e053c51d812502b226f409a83050c5e32c40a9821b13dd05666578134824b04940a38a3b0dd22d2a0a7c147029e1bec53a414f9476051e0928010826b1bd41364125809232e40b18124824f0e8427181e707f6119c26282e9052e00dc01181050d35049609286db1489049665c8a42823b0fbc0844049812a012453980110316049c51f404983f600440c586fd0091043622e8146807b0f840d8402793f600c42748027007a0434504827d071d04363728a0e807b009c4fe86fd0dd21bd450480f3141900c601e8031005503f66b481f4807b03f40b7803c81fb00c401e89fb01fa0044500897b141e12ac1f484d302d61b6c50680af021a13b411f87d50e4e0ff207ecb51071d00f601880fd13f900c6018816f007a03f45084031806200f406fca1f0dc2288a018c03d006202f651186e5143900c607e803d142208fc07e803d142202f41d18b51002228540b58a97143225f44f289b3142e0fa4268881308a600c205ec03d011f288436d8a2280931bc4521403d807a01240b589c70dca09144e0404981fa00f44da8a45040a32bc02e403f89ca037a01ec0fd09d200fc02480af02de017420484cb002207ac1648a3b007a291451c83f90426289432980bd04321b342e883510e0a1e42024c16f040a05bc522403f81fa00fc024899313021b94122898c80930124047811d09a61b840928cb105ce167c122804d13cd04960578011095e05145208a6b14be0fa427687d50e4e08e40d6411d815e00442578a6314f229141f484d1023213b43ea87270daa08e44fc408f815e00442578099076207ac31782e70582167c026812509a61b9452e8a7313e604740474125802212bc5318a7913f2134408c808f83fa13b413d87d501f61c9c56b40498022087c26883cf016a0d0c00884af024a1adc18f86db040a298417f823f05820fa404789f7168a0be40ec81670e4e012412687d5032a010c13b8633155104965318a45151a08fc4fc85ab009900fe09286e10dca00fc18284cb050207dc62384091596167c02683bc807f049436d8991024a0d0c05a86db063e1adc257813503d20be40ec81f5011a01340b387390b3e09343b081ed032a00fc521414787de13b201fc2ff058209dc13a82fd1a8e00fc1e141358db6081411f89f6824b049418284cb050207dc62384090b3e0ef4026815c824b29141228342823b114c3728a688233114c537410d9406114c5024103854a097a07ec0fd057d01360ec804c8203198431140fd8dea0cbc0f586e902b2288c079ccaf1962062c1738a0f13f2271c10d8a6281bf037c0798d7b0b9e16dc0c840f3899a13941d080df09f20f5c1ae8132818b036c06240f185aa187a06dc0db060e002a06dc37707060e1463c40c5969a321a00dc247003501160228022803723dc00d40bb8e4e2d140a3847f01e502ce3e88ce280830c2c26787cf008102b655186d481270fe422b8284810f1b6436f8a8881030cd40ce407b83960f6a031ca310ca629da025cd9b018d000e025800280bf05cc4e540518126290a022c32903660af40518256802718640cf4003800608f4009403582da271a009c0030462004a017c02f0dc61b74544402f95161bbc5464013806a000c0408013146e298c02f801313d6261451b8a0114c600bc02889b9011a04dc00686b703b21b8c52f87c5029a285452b810f008a12d407f8a29029e0af464c405180a2017e36e8a6080a326143e4859f064e1adc4f582ef03b204e405b860f014e1d046a787470ebe1e0c05486e30526)))) (q (q (ReplayFast.packedGroup 6 0x172c23a86a50071030e00180510502008c1254051800617640b9817902f608b4140802301b500be0178050816b030c01880b50335049e0bd8010824735ec2fe8678804b009400a812c8107070404183c4823f11a41ab873a823311d4217403d8b7a00f2089c59f0c02033c3a18348800b0e04002411187e20012086c37b0009042e1bc800481eb11540024033870e001200dc01b01e90026004803281bf037c07a40b98f8a03d2039c6df00e502d6201810a808713c402140af8aa6025602180e280ff15842aa80528017002c1ce8004807f0254085876e801300fc260800880a70e5c02980058222001451a405f85f2023440987cd08f606bc3ae4005815e284c52a80b5130604644db805f02962924001807f000a293c5a88a5305621ca404489e90dae16f452887c306a9001600283a3021902be05a80af00be02e408c89b7000629244c1828109fa27a205cc0af14a6295408c89b700be29244c184fd13d21b6411f8a4e815f04644db805f017203ec68680af14a502e603f84bd015e044c3198471069d017e52a807f0172130402f840914a21b7c0018b51149d017e02f8a128227047c52940b98e66353c03f817313a202d44c18a550c1e27fc11a811280bf017c05c8113949e294c36c8a54817302e43998d4f00fe05cc4e88a550fbe02c403f83010006045436185590dfd02e602f8a55021a293a02fc05f017201fc52a86d7022502d60bd807e80bf02e403f805f023226dc0018a491496186405a83c70b3e11445ae405f80fe017c05c811f94a21b5c52a40b98172294a08cc07f02f228d4088c11114a9044e0a68a5082231b9c527811100461b8c52841118dba294a086c6df14a104163f486fe8047000c08285b90046180a078cb5104d1005e0788016804715cc2bd8105074a311c31082d70045042615e812e820b04141d28002820b1884315810481f31f245ac873d021102ee35a8198816b052c40680ee8123026403a808f000602d40d28090816b000c5a880b4807300e40ea4097826e0bb404680ba80e71bac546403f89820042018c4bf074200c201bc003023a044c08884e5027e0e84266803f094a00dc1ff810d1abd00fe08884cd0742047408c84e5093a1af45238097013e01cc07c803e806f04742ef8111099a0e84272813f094a0ffc01b831a823b008403a4119822205440aa8d770005044e00183a1022205ac03a802104aa0842088c07500420914084410d8b6e06ec01b4109997e01d207ec0a30dba026a03ac01100e903d60088009801201d2079c6df1319031e2df81e080ab290c50886191471014e063812300aa014a063c123018e0dec1b18c84818f31e41b78d2281830a9c12780c7096a030408640df89820a1a02fc12b0005009e23a8298801b08b41228243004e08b402f822d001a28342ec815b048608e4122822d000605e406dc0c501a333146b940c58742137c37f811307b500360bc822d048a08e4121817309be1b0400685031ae6140c1d080c519c2073a006c0d1017e0032068c679000503162808598817f12fc39f40b3863a02dc0598bd4817b1a1c00140b996a2000a05ac145197d006e35d830505a20cac270813f0f8a130412885130a1616542cd866b161a265407a82b505390046008801a814f00444ec40a3802228f204dc011150102660088a7a812300444df408f802229fa03fc011149901d6008898a809b0be41b64049817e05f2001c0110005010e1e68434807b026c33c400b818a02d401e800b06f634ba01ec38715e900c626f84a4801300440044029862220045ea4027802201d44cc4021802201d200bc04f053d004601480110dd2008451140118042284401880490022008405e40118052009c0268b51004201fc1d1803d139a004450a8017142e051c50c83e9045605ac22989e5008626ca03fc02101bd009e014804d16a2008401e80111446285450c86e107d212ac50f83a3142e114c0848235004d01360148021011d00f6010803112f9008601e802103d500ae15e81c6804301fc02680a3014e03f4088828102d60084113802a80ff029c02680fd02d608b4015807f004312a401e80310022008406d814104e501fe0538091014608b4015804d02d60b1407e84a90f92172c29c83a3007a16c403f83f30dca278408c81090ba20634068809880ff2a1c4ed860f0fa201fa026c0a3060208b411c80a7007a02e407e8111005601342cf8b5903ee184c00880f304e500ae01e802a822300f40f140fd8122028c1d1803d01f902e601e89c10dca271a053c03d00620eca051c03d0685024601e83b080ff02dc18f82f303b2029c126824f145a083419180a31af900f6088811f007a08ac093403d823e04a40888031026a06943e480110b3e16b408e81c5028e01fc40285e1029e1ba45318a6f01320fa4048803d0172295447a80d6829f17842748a371472024401e8a3505ee342209ac11f0269051e26884d314f104a6094811f846a0446018811f0222053c3748147034616ec0d086130f92131c4e380f314dd053e018811f022209140a381a30b76068430987c9098e26d40798a388283114c084411f82821ba408f8a0e821b0a9c0864141823e09144fe411f848a047c093c9e70dd227e208fc141024e091408f803103b2053c3748147100a06943e483610022298c2cf800701320fa404884d107be) (ReplayFast.packedGroup 6 0x12fc37f80c50262200c2ac8a6914e6030404980451459005e00185bf01320e8426f8009097e005c00d801f0dfe03140c8867f027e04f4117817c803f006c363800305021aec04c868700120214012801f006100960048a3f000e026424f84190c1a0bac07b80ab08d600ea00dc0030d76026434383a109be002425f8d7b0336007c018867f0086031c1ac85530ac2006a00fc13f027a2db200dca730132000c0cd84df1af60a0434383a1097e10640558479001e35cc05c801b051a037401c89c0802f000c2df828113e61aec04c868708a2001c1d084df097e0b7c018867f08360fdc10e80c7007e02c40b289db0fbe1d143b4801f03360d44218835900ce29cc23c811b002e28b200fc0b1001228fc00383150ba208846718a08803702e450e86130c5a29a407a83c6801302640018687013213bc2288007003e276c190800914e6135c04c81791382000c0bd898d002627cc00d81d1023229a40498a8303f20fe425a8a1d0c9628b41fa804b04a20acc08b8a0902fe334200dc01f13b60264001817b131a05e400989f3000e0c840048a73138202fc2cf801b150a0f44394800d14121ccc3418471064a353c4078a690f962ae42e980ef0162045c5168a1d0dfe0aec0338d00803702640bc801f000605ec009800913b602fc1d08a730d76014401683010b622a0c23c841b029218e46b982e305be287400a8025024a04ec076807f145a15741514009800e02640bc89c1000605ec00f801b131a004c4ed80fb13e601343998d4f0c1e1f7c50480b10dfe1b0c343835b0bca03a4235810f0012003200dc01b14d2001c04c8179138212d400184bf02f6263400f89db0026136c19089f30096204c50487331a9e20443ef80b10dfe1b0c08f868706b617942e8846b0d162a0c006867d0d7600b400481df0a6a287407f8bb8803f05cc04c401b81d20262009c00700060a0411c82dc801b001c043879d0dae2a12003c041003e006c058803d1326026c00389e109c2000c0068a8d02da009c14089c7057a00d44fc86c5096a29bc2388101051218b43568665018d00360068a230082026c00389e109c2000c095842f03ca05b453c845114de004c4e3400d8082001c4f0801f0656006c04d800d148a000c05c82b7151a1bcc54381610eea033c05f4041801a2a2c017801b000e278402080c9141d01060068a45007a264c00389e1013605b44e380030df20a0454389f9197202d4511825f012e1e1201ac03d1326000c088809e803f006c00389e1019228cc00d80b1007a264c0068a45141e007c01a8a87022201044e3805913f2003452280030de60a045464059826e023436280d708fe1c340544041800e27840b6809a806b001c4f0809b006a010454686b5141e28cc00d80b1007a264c0068a45026e08f44fc87291a9a02a2020c2cf0005007e0068a45007a264c04d800713c21384001801f02322a2c04487b7197206944fc82151446271c0568a6e803f0274543401b801a291402c8a870606026c001804100e60a9400389e109c2003452286bb004e2a2c15582ad1466288c195849904a20c140db807d024201e400d80a1003d01e612880e10366035457380790aa2354a00dc00713c2003452280730082000c04d84e1004e2a2c1558a3306561aec1568a2304a204fc18282eb0932016425f801b018a020a020c0590136001c4f0800304ca010202cc073007a264c04d800713c213840068a45000612fc05a8a8d02da271c02c807d065a283c11e89f9066e2f0202cc09b000e27842708003016610bc0458073054a04fc25f80b7071a016408386aa816f000c37f809a8167022c039809b00060a9400389e109c200345228a8b05560ab45198a2306561264128810500f9022e03980b50136000c00389e109c20464044c00d005d01ce04d800713c205b44e38073150e003452282f1007a264c00389e10136000c1678c29151a283c18883310f0a1c9c39482b113f2022413f40738006026c25f800713c2022c0068a4500e60992045c5eb0136000c020c4bf018a1cfa01ec00713c205c404d40078006001c4fc8281151a000c04d800d02b6001c4fc803d150e1bcc522403d807a2aac0be402989be03ac0728122800f00345228041151a001c3798a86800f001c020800d005e053404d4007800e08c45074007801a091c001809b00822a34522899314de1bbc545812b000e161425982ef0272076405b80b300522f5405d85d1054a1d0451986030ebe201c2cf811303de1a3c04582ae816b00345228003004632e454582ad144501060018041013f0b3c5434041813e283c020822f132501060068a450136056c06680410529027e0068a450136000c103809f059e2a1c0618294813f026c001809f0b7202fa04fc0030136081c02f409d8006026c0068a45097e01ce163829480bf039407580c50cf1012e0258812801b017c103800c80bf017c1228a8680bf283c08a89930006026c02f89f90502027c4f080b7016a026c0bc89c7151a0b94039811080bf04544c9809b02f2271c17c808d013a2a342ec81730b3e27843e688e500bd02760ec84bb0b4e027208ac17b013502d60448d7280e7000c04d84bf00e60b1c545409f82e6026a020c05100061d9c14084cb0172008c35d80c30d0e05f409e85cb06161f2402080310c421a8408a8d77007e06d404f80b50073)) (q (ReplayFast.packedGroup 5 0x10c025805300ce000c016804503aa00040c1803b007e009c1d08021001e00540698266807700f4021804b00a6019c0ea80110075016e36e8062807700ec001802d00d2010c022803f004e0e8401081430312055c6d680b904f201cc17e8231039d012e001807500b6015c0254075807a039c013800280d3010c009401b80d2006c002803319cd01ce009831680df0084001406d8a9e007a01cc03f007101a66338c63021631a200bcc95002e31f2030c0610129017e3d185cd0b261ae2010c0bf0041003e007802080bb1cbc01040318062008202cc0c5004101461328020809b066c010404b8dfe0082024c6870041011e3df8020808b11c4010404388d60082020c469004100fe26f8020807b11d4010403b82da008201cc4f3004100de2788020806b1304010402d897e0082015c0bd004100a6014802b191e042c64b402b800a04346a240299a6631fc0198d2c804f35cc010401f803e162a010c0750056029c0148027004100ae010809b0056023c36e8245014500ae0ad8003004203340374029806e004a013c5eb01fa0242012c06100a5007e2be811d0a6602fc001401b99e604346744011824e0044001801b003b02040034011803a08bc011801100be000a00ec007024e000c16e801b8052004200bc10b000a3232009c245023a000c25f817900360b1c0bd801302e6005c06886ff0d861c6c00a8d72802f08d4004801b000e014400184df02f6087c26b8179002612fc16380bf02e60d5436c801713be27144fb8a6d02220c8404684fd03a61ce405886050dfe1b0c06c8067038635d4034826e8037007c00e817b002608b400d8a0a803b000c0bd8179002602fc0b9801d003e03c406d401f848a003200ec235000e1b7c004401b82e605e400180f101a2006a009c003061e004a007c01d001e029200dc207000603142ec4017802e263c00380510db2264200bc6df000d002604c8003097e007c00b873f00120c2c2e58077003500260018099003e005c25f86870e7e009c14089f3000e1adc0048a3f138204dc01286e314122a0c05c805d143a011c51640278b7e16c41d084df097e1bfc361806d05b201da00fc00700120b7200bc003013212fc39f8003050227cc35d80990d0e001c35b84df001228fc25f85b10b7e005c2e5877101be270416c8a1d026e007c6bd819b004a018450480470dc628b454182c7015e00aa00fc0170b96270409b80df143a02643b882d905a60b5400185b1050227cc3438009147e001c18a86b70ba2007c05880251412156c0238ce3145a1da414d8787020500960648048803f000c2df85b10d76002451f8007062a1adc04c83a109be) (q (ReplayFast.packedGroup 4 0x4440034019807e032a003c0070022003c4c7801101e6002e007824500060b3c017400580a6002c0028c41187e10d2002c019086a2dec0028c2080332df40028c22802f015c01240018002007200ac553003d003e001804900030004352869f0d4e00f40218677001e17ac0188067039a00a401080370076005400d80170066001400c8d0a802f005c011828b008e011464540478216011463d40158062019400a40458da6181c2a186570b1e1f94038403b801e00c41e585fd00ba000a01bc5250a46005c0198d2a8033150c2b48a270031008e638810b18d9008601e80010d3e1a9c00781cd0052008c3528037004234c200ac043007a00c40718501001e0004353871b0c06008c00a8161047a351c02f4037807a00ec086803d00021a9c00781cd006e1a7c0148003000e1b4c64985fd0e7d00ee00086a7007a003c0e6869f0052008c35280211a8500c600086a7039a014a010c00100860114009800705860af402d8054802b00040218108801f010c0398003005a0044021801300021a9401e80450d76013c02380f90b960b640be800f0062014405580590a1a1f74030804c8003000c034803d008600043508021002a00ec2e5806b002201440be403b8002000c0108043007a00540138201038500561d0803f00f60132000c011007a) (ReplayFast.packedGroup 2 0x30026001401a80010071001600d800380560104007806f0006001400a801d0099001600686bb0b860e840168041004e002c0088005000e0022005c027074200b400c813d0266005c40140018016000200ac00b00290076005806c8037002c039400980160022006c00b001900460088124800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20540 : (runProg 6 (evenMask 217) (s20540,get4 s20540 0) p20540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h88 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1137 88),(R (R Z4970 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z2122 109),Z6444,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z221 65),(R (R Z4114 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,(R (R (R Z5050 u12 12) u76 76) u127 127),Z1362,Z1362⟩,⟨(R u45 Z2303 45),(R Z6848 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u64 Z3059 64)⟩,⟨⟨Z479,Z4426,Z479,Z479⟩,⟨(R u93 Z1530 93),(R Z5679 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z7540 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3320⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4740 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,(R u84 Z2669 84),Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3983,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1194,(R (R Z4989 u12 12) u76 76),Z1194,Z1194⟩,⟨Z2185,(R (R Z6538 u98 98) u104 104),Z2185,Z2185⟩,Z2973⟩,⟨⟨Z292,Z4155,Z292,Z292⟩,⟨Z1411,(R Z5182 u127 127),Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R Z6951 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3092⟩,⟨⟨Z550,Z4544,Z550,Z550⟩,⟨(R u29 Z1569 29),(R Z5737 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2523 49),(R Z7734 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3392⟩,⟨⟨(R u84 Z923 84),Z4859,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6120,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2743,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4054 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1243 88),(R (R Z5009 u12 12) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2233,(R Z6608 u104 104),Z2233,Z2233⟩,Z2995⟩,⟨⟨(R u103 Z341 103),Z4211,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1452,(R Z5463 u127 127),Z1452,Z1452⟩,⟨(R u109 Z2358 109),(R Z7137 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4610,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5787 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7801 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z4917 u12 12) u76 76),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z6224,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z2778,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4087 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,(R (R Z5027 u12 12) u76 76),Z1315,Z1315⟩,⟨(R Z2266 u12 12),Z6766,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3029⟩,⟨⟨(R u80 Z384 80),Z4336,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1492 93),Z5554,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2412 109),(R Z7324 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u80 Z755 80),(R Z4718 u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1818,(R Z5870 u127 127),Z1818,Z1818⟩,(R u113 Z2617 113),Z3531⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4936 u12 12) u76 76) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2041,(R Z6370 u104 104),Z2041,Z2041⟩,Z2820,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1161,(R (R Z4975 u12 12) u76 76),Z1161,Z1161⟩,⟨Z2150,(R Z6504 u104 104),Z2150,Z2150⟩,Z2916⟩,⟨⟨Z247,(R (R (R Z4119 u12 12) u76 76) u127 127),Z247,Z247⟩,⟨Z1375,(R (R Z5054 u12 12) u76 76),Z1375,Z1375⟩,⟨(R u109 Z2313 109),(R Z6857 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3063 64)⟩,⟨⟨Z503,Z4514,Z503,Z503⟩,⟨(R u93 Z1535 93),Z5705,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),(R Z7544 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4745 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1838,Z6024,Z1838,Z1838⟩,(R u84 Z2674 84),Z3618⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,⟨(R u88 Z1230 88),(R (R Z4993 u12 12) u76 76),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2199,(R Z6550 u98 98),Z2199,Z2199⟩,Z2979⟩,⟨⟨Z296,Z4176,Z296,Z296⟩,⟨Z1417,Z5293,Z1417,Z1417⟩,⟨(R u45 Z2330 45),(R Z7013 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z557,(R Z4552 u127 127),Z557,Z557⟩,⟨(R u93 Z1590 93),Z5744,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R (R Z7744 u98 98) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3399⟩,⟨⟨Z936,(R Z4900 u127 127),Z936,Z936⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6150,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2750,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4066 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1247 88),(R (R Z5014 u12 12) u76 76),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2238,Z6648,Z2238,Z2238⟩,Z2999⟩,⟨⟨(R u103 Z346 103),Z4231,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1470 29),(R Z5502 u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),(R Z7145 u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z693 u16 16),(R Z4618 u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1729,Z5804,Z1729,Z1729⟩,(R u49 Z2588 49),Z3467⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z4922 u12 12) u76 76),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z6250,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z2783,Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4098 u12 12) u76 76),Z141,Z141⟩,⟨Z1327,(R (R Z5038 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2273,Z6773,Z2273,Z2273⟩,Z3045⟩,⟨⟨(R u88 Z391 88),Z4358,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1498 93),(R Z5576 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,(R Z7356 u98 98),Z2435,Z2435⟩,(R u64 Z3274 64)⟩,⟨⟨(R u80 Z805 80),Z4724,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,(R Z2650 u20 20),Z3540⟩,⟨⟨Z1095,(R (R Z4956 u12 12) u76 76),Z1095,Z1095⟩,⟨Z2045,Z6406,Z2045,Z2045⟩,(R Z2835 u127 127),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1172 u24 24),(R (R Z4980 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2158,Z6514,Z2158,Z2158⟩,Z2942⟩,⟨⟨Z263,Z4130,Z263,Z263⟩,⟨Z1396,Z5144,Z1396,Z1396⟩,⟨(R u109 Z2317 109),Z6863,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u64 Z3070 64)⟩,⟨⟨(R Z509 u76 76),Z4526,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1555 29),Z5714,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),(R Z7608 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4749 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1854,Z6068,Z1854,Z1854⟩,(R u113 Z2708 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4038,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z5000 u12 12) u76 76),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2217,(R Z6570 u104 104),Z2217,Z2217⟩,Z2987⟩,⟨⟨Z300,Z4183,Z300,Z300⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5309 u127 127),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2334 45),Z7086,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z562 u76 76),Z4576,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5748,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2532 49),(R Z7756 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3430⟩,⟨⟨(R Z960 u20 20),(R (R Z4907 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,Z2768,Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4075 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R (R Z5018 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,Z3016⟩,⟨⟨Z357,Z4242,Z357,Z357⟩,⟨(R u29 Z1483 29),(R Z5507 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),(R Z7150 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3209⟩,⟨⟨(R u80 Z708 80),Z4696,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1765,(R Z5846 u127 127),Z1765,Z1765⟩,(R u113 Z2603 113),Z3498⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4927 u12 12) u76 76),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u103 Z2022 103),Z6268,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2787,Z3756⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4104 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1349,(R (R Z5042 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2280,(R Z6810 u104 104),Z2280,Z2280⟩,Z3049⟩,⟨⟨(R u65 Z434 65),Z4401,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1503 29),Z5618,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2474 80),Z7368,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 Z812 80),(R Z4731 u127 127),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1826,Z5968,Z1826,Z1826⟩,(R Z2654 u20 20),Z3575⟩,⟨⟨(R Z1118 u24 24),(R (R Z4961 u12 12) u76 76),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2049,(R Z6418 u104 104),Z2049,Z2049⟩,Z2846,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3975 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1182 88),(R (R Z4985 u12 12) u76 76),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2165,Z6524,Z2165,Z2165⟩,Z2965⟩,⟨⟨Z283,Z4146,Z283,Z283⟩,⟨Z1407,Z5159,Z1407,Z1407⟩,⟨(R u109 Z2321 109),Z6906,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3081⟩,⟨⟨Z524,Z4538,Z524,Z524⟩,⟨(R u29 Z1565 29),Z5721,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),(R Z7705 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3359⟩,⟨⟨(R Z906 u20 20),Z4821,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1868 u98 98),Z6082,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u113 Z2720 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4046 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R Z5005 u12 12) u76 76),(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2223,Z6582,Z2223,Z2223⟩,Z2991⟩,⟨⟨(R Z323 u39 39),(R Z4188 u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1444 84),Z5426,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2338 45),(R Z7099 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4587 u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5752 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7772 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩,⟨⟨(R u84 Z971 84),(R (R Z4912 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1947,Z6210,Z1947,Z1947⟩,Z2774,Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4080 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,(R (R Z5023 u12 12) u76 76),Z1304,Z1304⟩,⟨Z2248,Z6704,Z2248,Z2248⟩,Z3022⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4251 u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1487 93),Z5523,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),(R Z7257 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3266 64)⟩,⟨⟨Z722,(R Z4708 u127 127),Z722,Z722⟩,⟨(R u103 Z1797 103),(R Z5865 u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2613 113),Z3505⟩,⟨⟨(R u29 Z1044 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6288,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R Z2808 u39 39),Z3763⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4108 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1356,(R (R (R Z5046 u12 12) u76 76) u127 127),Z1356,Z1356⟩,⟨(R Z2292 u76 76),(R Z6842 u98 98),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3054⟩,⟨⟨Z455,Z4410,Z455,Z455⟩,⟨(R u29 Z1508 29),Z5659,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),(R Z7514 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u80 Z819 80),(R (R Z4736 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,(R u84 Z2663 84),Z3589⟩,⟨⟨(R u88 Z1125 88),(R (R (R Z4965 u12 12) u76 76) u127 127),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2084 45),Z6430,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2863 u24 24),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1140,(R (R Z4972 u12 12) u76 76),Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R Z6494 u98 98),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨(R u65 Z226 65),(R (R Z4115 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,(R (R Z5051 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u45 Z2306 45),Z6849,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3060⟩,⟨⟨Z491,Z4450,Z491,Z491⟩,⟨(R u93 Z1532 93),Z5698,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2507 113),(R Z7541 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3325⟩,⟨⟨(R u80 Z827 80),(R (R Z4741 u12 12) u76 76),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1835,Z6010,Z1835,Z1835⟩,Z2671,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1200,Z1200⟩,⟨(R Z2187 u98 98),(R (R Z6540 u98 98) u104 104),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z2975⟩,⟨⟨Z293,Z4156,Z293,Z293⟩,⟨Z1412,Z5217,Z1412,Z1412⟩,⟨(R u109 Z2326 109),(R (R Z6993 u98 98) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3093⟩,⟨⟨Z551,Z4546,Z551,Z551⟩,⟨(R u93 Z1580 93),Z5739,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),(R Z7735 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3393⟩,⟨⟨(R u84 Z924 84),Z4864,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u109 Z1905 109),Z6128,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2747,Z3672⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4055 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1244 84) 88),(R (R Z5010 u12 12) u76 76),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2235,(R Z6610 u104 104),Z2235,Z2235⟩,Z2996⟩,⟨⟨(R u103 Z342 103),Z4215,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u84 Z1454 84),Z5475,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2359 109),Z7139,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4611,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5788 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7805 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3463⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4918 u12 12) u76 76),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R (R Z1973 u98 98) u104 104),Z6228,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,Z2780,Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4088 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1321,(R (R (R Z5028 u12 12) u76 76) u127 127),Z1321,Z1321⟩,⟨(R Z2267 u12 12),(R Z6769 u98 98),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3033⟩,⟨⟨(R u88 Z385 88),Z4350,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u93 Z1494 93),(R Z5558 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7344,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u80 Z756 80),(R Z4720 u127 127),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1819,(R Z5871 u127 127),Z1819,Z1819⟩,Z2626,Z3533⟩,⟨⟨(R u93 Z1077 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2042,(R Z6372 u104 104),Z2042,Z2042⟩,(R u103 Z2823 103),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z4976 u12 12) u76 76),Z1167,Z1167⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,(R u113 Z2921 113)⟩,⟨⟨Z259,(R (R (R Z4120 u12 12) u76 76) u127 127),Z259,Z259⟩,⟨Z1380,(R (R (R Z5055 u12 12) u76 76) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z6859 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3066⟩,⟨⟨(R Z506 u76 76),Z4515,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1536 93),(R Z5706 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),(R (R Z7589 u98 98) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4746 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1839,Z6030,Z1839,Z1839⟩,Z2675,Z3619⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4023,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1231 88),(R (R Z4997 u12 12) u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2210,(R Z6552 u98 98),Z2210,Z2210⟩,Z2983⟩,⟨⟨Z297,Z4178,Z297,Z297⟩,⟨Z1420,Z5303,Z1420,Z1420⟩,⟨(R u45 Z2331 45),(R Z7014 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z559 u76 76),Z4554,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1591 93),Z5745,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R (R Z7745 u98 98) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3401⟩,⟨⟨(R Z957 u20 20),(R Z4902 u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1924,Z6170,Z1924,Z1924⟩,Z2754,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4070 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1251 88),(R (R Z5015 u12 12) u76 76),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2239,Z6654,Z2239,Z2239⟩,Z3005⟩,⟨⟨Z347,Z4236,Z347,Z347⟩,⟨(R u29 Z1473 29),Z5503,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R Z7146 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z694 u16 16),(R Z4620 u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1734,(R Z5806 u127 127),Z1734,Z1734⟩,(R u49 Z2590 49),Z3488⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z4923 u12 12) u76 76),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u103 Z2015 103),Z6252,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2784,Z3737⟩⟩,⟨⟨⟨Z148,(R (R Z4099 u12 12) u76 76),Z148,Z148⟩,⟨Z1328,(R (R Z5039 u12 12) u76 76),Z1328,Z1328⟩,⟨Z2274,(R Z6798 u104 104),Z2274,Z2274⟩,(R Z3046 u127 127)⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4362,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1499 93),Z5577,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u64 Z2452 64),(R Z7362 u104 104),(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u80 Z806 80),(R Z4726 u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1823,Z5956,Z1823,Z1823⟩,(R Z2651 u20 20),Z3542⟩,⟨⟨Z1101,(R (R Z4957 u12 12) u76 76),Z1101,Z1101⟩,⟨Z2046,Z6408,Z2046,Z2046⟩,Z2840,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1177 88),(R (R Z4981 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2159,Z6516,Z2159,Z2159⟩,Z2946⟩,⟨⟨Z267,Z4132,Z267,Z267⟩,⟨Z1400,(R Z5147 u127 127),Z1400,Z1400⟩,⟨(R u109 Z2318 109),Z6870,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 Z3071 64)⟩,⟨⟨Z510,Z4530,Z510,Z510⟩,⟨(R u29 Z1556 29),Z5715,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R Z7610 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z6070 u104 104),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,(R u113 Z2713 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4039,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1235 88),(R (R (R Z5001 u12 12) u76 76) u127 127),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2219,(R Z6572 u104 104),Z2219,Z2219⟩,Z2988⟩,⟨⟨Z302,Z4184,Z302,Z302⟩,⟨Z1440,Z5310,Z1440,Z1440⟩,⟨(R u45 Z2335 45),(R Z7087 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z563 u76 76),Z4579,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5749 u127 127),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2549 113),(R Z7757 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3451⟩,⟨⟨(R u84 Z967 84),(R (R Z4908 u12 12) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,Z2769,Z3710⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4077 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2243,Z6668,Z2243,Z2243⟩,Z3018⟩,⟨⟨Z360,Z4243,Z360,Z360⟩,⟨(R u93 Z1484 93),(R Z5508 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),(R Z7207 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u80 Z709 80),Z4702,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1788 u39 39),(R Z5859 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2604 113),Z3500⟩,⟨⟨(R u84 Z1035 84),(R (R Z4928 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z2023 103),Z6272,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2791,Z3758⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4105 u12 12) u76 76),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1353,(R (R Z5043 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2282,(R Z6839 u98 98),Z2282,Z2282⟩,(R Z3050 u127 127)⟩,⟨⟨(R u65 Z446 65),Z4402,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z5620,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7371 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u80 Z813 80),(R Z4732 u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,Z2659,Z3581⟩,⟨⟨(R Z1119 u24 24),(R (R Z4962 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2050,(R Z6420 u104 104),Z2050,Z2050⟩,(R u64 Z2851 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3976 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1184 88),(R (R Z4986 u12 12) u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2174,Z6526,Z2174,Z2174⟩,Z2967⟩,⟨⟨Z289,Z4151,Z289,Z289⟩,⟨Z1408,Z5172,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z6909 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3082⟩,⟨⟨Z531,Z4540,Z531,Z531⟩,⟨(R u29 Z1566 29),Z5722,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2519 113),(R Z7706 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3382⟩,⟨⟨(R Z907 u20 20),Z4850,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1869 u104 104),Z6084,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u113 Z2726 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4048 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R (R Z5006 u12 12) u76 76),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨Z2224,Z6584,Z2224,Z2224⟩,Z2992⟩,⟨⟨(R Z326 u39 39),Z4195,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1446,Z5438,Z1446,Z1446⟩,⟨(R u45 Z2339 45),Z7119,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4588 u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5757,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2555 113),(R Z7774 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3456⟩,⟨⟨Z988,(R (R Z4914 u12 12) u76 76),Z988,Z988⟩,⟨Z1948,Z6212,Z1948,Z1948⟩,Z2775,Z3718⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4082 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,(R (R Z5024 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2250,(R Z6754 u98 98),Z2250,Z2250⟩,Z3023⟩,⟨⟨Z380,Z4318,Z380,Z380⟩,⟨(R u93 Z1488 93),Z5527,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2398 45),Z7311,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 Z3267 64)⟩,⟨⟨Z724,Z4712,Z724,Z724⟩,⟨(R u103 Z1808 103),Z5866,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2614 113),Z3506⟩,⟨⟨(R u29 Z1050 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6350,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2810 u39 39),Z3767⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4110 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1357,(R (R Z5047 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z6844 u98 98),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3056⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u29 Z1509 29),Z5660,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),(R (R Z7523 u98 98) u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u80 Z823 80),(R (R Z4737 u12 12) u76 76),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1831,(R Z5998 u104 104),Z1831,Z1831⟩,Z2665,Z3591⟩,⟨⟨(R u88 Z1133 88),(R (R Z4966 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2867,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1146,(R (R Z4973 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2133,(R Z6496 u98 98),Z2133,Z2133⟩,Z2893⟩,⟨⟨(R u65 Z232 65),(R (R Z4116 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1369,(R (R Z5052 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u45 Z2310 45),Z6850,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3061⟩,⟨⟨Z492,Z4458,Z492,Z492⟩,⟨(R u93 Z1533 93),(R Z5701 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z7542 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3326⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4742 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1836,Z6012,Z1836,Z1836⟩,(R u84 Z2672 84),Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R (R Z4991 u12 12) u76 76),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2189,(R Z6544 u98 98),Z2189,Z2189⟩,Z2976⟩,⟨⟨Z294,Z4170,Z294,Z294⟩,⟨Z1413,Z5242,Z1413,Z1413⟩,⟨(R u109 Z2328 109),(R Z7011 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3094⟩,⟨⟨Z555,Z4548,Z555,Z555⟩,⟨(R u93 Z1581 93),(R Z5742 u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R (R Z7741 u98 98) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3395⟩,⟨⟨(R u84 Z925 84),Z4872,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u109 Z1906 109),(R Z6138 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2748,Z3674⟩⟩,⟨⟨⟨Z88,(R (R Z4062 u12 12) u76 76),Z88,Z88⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (R (R Z5011 u12 12) u76 76) u127 127),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2236,Z6632,Z2236,Z2236⟩,Z2997⟩,⟨⟨(R u103 Z344 103),Z4219,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u84 Z1457 84),Z5476,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2360 109),Z7141,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3183⟩,⟨⟨Z671,Z4615,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5797,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7806 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3464⟩,⟨⟨(R u84 Z1024 84),(R (R Z4919 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1974 u104 104),Z6238,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2781,Z3732⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4094 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1322,(R (R Z5036 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2269,Z6770,Z2269,Z2269⟩,Z3034⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4352,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1495 93),Z5566,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),(R Z7345 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u80 Z758 80),Z4722,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1820,(R Z5872 u127 127),Z1820,Z1820⟩,Z2628,Z3534⟩,⟨⟨(R u93 Z1082 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2043,Z6382,Z2043,Z2043⟩,(R u103 Z2829 103),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1169 u24 24),(R (R Z4977 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2156,Z6510,Z2156,Z2156⟩,(R u113 Z2927 113)⟩,⟨⟨Z261,Z4122,Z261,Z261⟩,⟨Z1383,(R (R (R Z5056 u12 12) u76 76) u127 127),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R Z6860 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3067⟩,⟨⟨(R Z507 u76 76),Z4516,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,Z5708,Z1553,Z1553⟩,⟨(R u113 Z2512 113),(R Z7597 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4747 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1852,Z6052,Z1852,Z1852⟩,Z2681,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4027,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R (R Z4998 u12 12) u76 76),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2211,(R Z6556 u98 98),Z2211,Z2211⟩,Z2984⟩,⟨⟨Z298,Z4179,Z298,Z298⟩,⟨Z1426,(R Z5306 u127 127),Z1426,Z1426⟩,⟨(R u45 Z2332 45),Z7057,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z560 u76 76),Z4556,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1593 93),(R Z5746 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R (R Z7746 u98 98) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3422⟩,⟨⟨(R Z958 u20 20),(R (R Z4904 u12 12) u76 76),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1931,Z6172,Z1931,Z1931⟩,Z2762,Z3691⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4071 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,(R (R Z5016 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2240,Z6656,Z2240,Z2240⟩,Z3009⟩,⟨⟨Z353,Z4239,Z353,Z353⟩,⟨(R u29 Z1474 29),(R Z5505 u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R Z7148 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z695 u16 16),(R Z4691 u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1735,(R Z5810 u127 127),Z1735,Z1735⟩,(R u49 Z2591 49),Z3489⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),(R (R Z4924 u12 12) u76 76),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u103 Z2016 103),(R Z6256 u98 98),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2785,Z3738⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4102 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1330,(R (R Z5040 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2276,(R Z6808 u98 98),Z2276,Z2276⟩,(R Z3047 u127 127)⟩,⟨⟨(R u1 Z408 1),(R Z4366 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1501 29),(R Z5580 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2457 u16 16),Z7364,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u80 Z807 80),(R Z4728 u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1824,Z5958,Z1824,Z1824⟩,(R Z2652 u20 20),Z3564⟩,⟨⟨(R Z1116 u24 24),(R (R Z4959 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2047,(R Z6412 u98 98),Z2047,Z2047⟩,Z2841,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1180 88),(R (R Z4982 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2161,Z6520,Z2161,Z2161⟩,Z2958⟩,⟨⟨Z281,Z4134,Z281,Z281⟩,⟨Z1403,Z5151,Z1403,Z1403⟩,⟨(R u109 Z2319 109),Z6871,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3072⟩,⟨⟨(R Z511 u76 76),Z4531,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1557 29),(R Z5716 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),(R (R Z7689 u98 98) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3355⟩,⟨⟨Z883,Z4758,Z883,Z883⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z6072 u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,(R u113 Z2714 113),Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1236 88),(R (R Z5002 u12 12) u76 76),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2220,Z6576,Z2220,Z2220⟩,Z2989⟩,⟨⟨Z305,(R Z4186 u127 127),Z305,Z305⟩,⟨(R u84 Z1441 84),(R Z5311 u127 127),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2336 45),Z7096,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z618,Z4583,Z618,Z618⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5750,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2550 113),(R Z7769 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3452⟩,⟨⟨(R u84 Z969 84),(R (R Z4910 u12 12) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1945,Z6190,Z1945,Z1945⟩,Z2771,Z3712⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4078 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R (R (R Z5020 u12 12) u76 76) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2244,Z6674,Z2244,Z2244⟩,Z3020⟩,⟨⟨Z366,Z4246,Z366,Z366⟩,⟨(R u93 Z1485 93),Z5516,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),(R Z7248 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3237⟩,⟨⟨(R u80 Z710 80),Z4704,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1789,(R Z5862 u127 127),Z1789,Z1789⟩,(R u113 Z2605 113),Z3501⟩,⟨⟨(R u84 Z1039 84),(R (R Z4930 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6274,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2792,Z3759⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4106 u12 12) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1354,(R (R Z5044 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2285,(R (R Z6840 u98 98) u104 104),Z2285,Z2285⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z447 65),Z4403,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1506 29),Z5643,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z7373 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 Z817 80),(R (R Z4733 u12 12) u76 76),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,Z2660,Z3582⟩,⟨⟨(R Z1121 u24 24),(R (R Z4963 u12 12) u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z2053 u39 39),Z6424,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2852,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3979,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1186,(R (R Z4987 u12 12) u76 76),Z1186,Z1186⟩,⟨Z2178,Z6528,Z2178,Z2178⟩,Z2970⟩,⟨⟨Z290,Z4152,Z290,Z290⟩,⟨Z1409,Z5173,Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z6913,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3086⟩,⟨⟨(R Z534 u12 12),Z4542,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1567 29),Z5723,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),(R Z7710 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3384⟩,⟨⟨(R u84 Z920 84),Z4855,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1870 u98 98) u104 104),Z6088,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,Z2731,Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4050 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R Z5007 u12 12) u76 76),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2225,Z6596,Z2225,Z2225⟩,Z2993⟩,⟨⟨(R u103 Z335 103),Z4198,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u84 Z1448 84),Z5451,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2356 109),(R Z7120 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4602,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5785 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z7776,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4915 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1950,Z6214,Z1950,Z1950⟩,Z2776,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4083 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1309,(R (R Z5025 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2253,Z6755,Z2253,Z2253⟩,Z3024⟩,⟨⟨(R u80 Z381 80),Z4326,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1489 93),(R Z5531 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),(R Z7312 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z747 u16 16),Z4714,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1809 103),(R Z5867 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2615 113),Z3527⟩,⟨⟨(R u29 Z1051 29),(R (R Z4934 u12 12) u76 76),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6358,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u103 Z2816 103),Z3773⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4111 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R (R Z5048 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u45 Z2299 45),(R Z6845 u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3057 64)⟩,⟨⟨Z469,(R Z4418 u127 127),Z469,Z469⟩,⟨(R u29 Z1510 29),(R Z5662 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),(R Z7531 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z4738 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1832,(R Z6000 u104 104),Z1832,Z1832⟩,(R u84 Z2667 84),Z3594⟩,⟨⟨(R u88 Z1134 88),(R (R Z4968 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2115 109),Z6436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u88 Z2870 88),Z3855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1148,(R (R Z4974 u12 12) u76 76),Z1148,Z1148⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,(R u49 Z2895 49)⟩,⟨⟨Z244,(R (R (R Z4118 u12 12) u76 76) u127 127),Z244,Z244⟩,⟨Z1370,(R (R (R Z5053 u12 12) u76 76) u127 127),Z1370,Z1370⟩,⟨(R u45 Z2312 45),(R Z6856 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3062⟩,⟨⟨Z502,Z4502,Z502,Z502⟩,⟨(R u93 Z1534 93),Z5702,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2509 113),(R Z7543 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4744 u12 12) u76 76),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨Z1837,Z6016,Z1837,Z1837⟩,(R u84 Z2673 84),Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1229 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2198,(R Z6548 u98 98),Z2198,Z2198⟩,Z2978⟩,⟨⟨Z295,Z4174,Z295,Z295⟩,⟨Z1414,Z5280,Z1414,Z1414⟩,⟨Z2329,(R Z7012 u104 104),Z2329,Z2329⟩,Z3098⟩,⟨⟨Z556,(R Z4550 u127 127),Z556,Z556⟩,⟨(R u93 Z1582 93),Z5743,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R (R Z7742 u98 98) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3397⟩,⟨⟨Z934,Z4898,Z934,Z934⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6148,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2749,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4063 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R (R Z5012 u12 12) u76 76),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2237,Z6634,Z2237,Z2237⟩,Z2998⟩,⟨⟨(R u103 Z345 103),Z4227,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1462 u76 76),Z5499,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2361 109),Z7143,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3202⟩,⟨⟨(R Z692 u16 16),Z4616,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1723,(R Z5801 u127 127),Z1723,Z1723⟩,(R u49 Z2579 49),Z3465⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R Z1975 u98 98),Z6244,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2782,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4095 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1323,(R (R Z5037 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2271,(R Z6771 u104 104),Z2271,Z2271⟩,Z3035⟩,⟨⟨(R u80 Z390 80),Z4354,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1496 93),Z5567,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7354 u98 98) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u64 Z3273 64)⟩,⟨⟨Z776,Z4723,Z776,Z776⟩,⟨Z1821,Z5935,Z1821,Z1821⟩,Z2645,Z3536⟩,⟨⟨Z1091,(R (R Z4955 u12 12) u76 76),Z1091,Z1091⟩,⟨Z2044,Z6392,Z2044,Z2044⟩,(R u103 Z2832 103),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z4978 u12 12) u76 76) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2157,Z6512,Z2157,Z2157⟩,(R u113 Z2933 113)⟩,⟨⟨Z262,Z4123,Z262,Z262⟩,⟨Z1394,Z5096,Z1394,Z1394⟩,⟨(R u109 Z2316 109),(R Z6861 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u64 Z3069 64)⟩,⟨⟨(R Z508 u76 76),Z4518,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1554 29),Z5713,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z7605 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4748 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,Z6060,Z1853,Z1853⟩,(R u49 Z2682 49),Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1233 84) 88),(R (R Z4999 u12 12) u76 76),(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2212,(R Z6564 u98 98),Z2212,Z2212⟩,Z2985⟩,⟨⟨Z299,Z4182,Z299,Z299⟩,⟨(R (R Z1437 u12 12) u20 20),Z5307,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2333 45),(R Z7060 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3102⟩,⟨⟨(R Z561 u76 76),Z4567,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1606,Z5747,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z7748 u98 98),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3427⟩,⟨⟨(R Z959 u20 20),(R (R Z4906 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1936,Z6180,Z1936,Z1936⟩,Z2763,Z3707⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4074 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2241,Z6660,Z2241,Z2241⟩,Z3011⟩,⟨⟨Z354,Z4240,Z354,Z354⟩,⟨(R u29 Z1477 29),Z5506,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),(R Z7149 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z696,Z4694,Z696,Z696⟩,⟨Z1736,(R Z5815 u127 127),Z1736,Z1736⟩,(R u113 Z2602 113),Z3496⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4926 u12 12) u76 76),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u103 Z2021 103),Z6260,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2786,Z3741⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4103 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1336,(R (R (R Z5041 u12 12) u76 76) u127 127),Z1336,Z1336⟩,⟨Z2279,Z6809,Z2279,Z2279⟩,(R Z3048 u127 127)⟩,⟨⟨Z429,Z4378,Z429,Z429⟩,⟨(R u29 Z1502 29),Z5593,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2468 80),Z7366,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u80 Z811 80),(R Z4730 u127 127),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1825,Z5960,Z1825,Z1825⟩,(R Z2653 u20 20),Z3566⟩,⟨⟨(R Z1117 u24 24),(R (R Z4960 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2048,Z6416,Z2048,Z2048⟩,(R u64 Z2845 64),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3974 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1181 88),(R (R Z4984 u12 12) u76 76),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2162,Z6522,Z2162,Z2162⟩,Z2962⟩,⟨⟨Z282,Z4138,Z282,Z282⟩,⟨Z1406,Z5158,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z6872,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3080⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u29 Z1564 29),Z5718,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),(R Z7697 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩,⟨⟨Z901,Z4803,Z901,Z901⟩,⟨(R (R Z1867 u98 98) u104 104),Z6080,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u113 Z2719 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1237 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,Z2990⟩,⟨⟨Z308,(R Z4187 u127 127),Z308,Z308⟩,⟨Z1443,(R Z5312 u127 127),Z1443,Z1443⟩,⟨(R u45 Z2337 45),Z7098,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4584,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z5751 u127 127),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2552 113),(R Z7770 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩,⟨⟨(R u84 Z970 84),(R (R Z4911 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1946,Z6192,Z1946,Z1946⟩,Z2772,Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4079 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2245,Z6678,Z2245,Z2245⟩,Z3021⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4247,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1486 93),Z5521,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2394 45),(R (R Z7249 u98 98) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u80 Z711 80),(R Z4706 u127 127),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u103 Z1796 103),Z5863,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2612 113),Z3503⟩,⟨⟨Z1042,(R (R Z4931 u12 12) u76 76),Z1042,Z1042⟩,⟨(R (R u103 Z2025 103) u104 104),Z6284,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2796,Z3761⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4107 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1355,(R (R Z5045 u12 12) u76 76),Z1355,Z1355⟩,⟨(R Z2290 u76 76),(R Z6841 u98 98),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3052⟩,⟨⟨(R u65 Z452 65),Z4404,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1507 29),(R Z5646 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R Z7493 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u80 Z818 80),(R (R Z4734 u12 12) u76 76),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1829,(R Z5992 u98 98),Z1829,Z1829⟩,Z2662,Z3586⟩,⟨⟨(R u88 Z1124 88),(R (R Z4964 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,(R u64 Z2857 64),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3980,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,(R (R Z4988 u12 12) u76 76),Z1190,Z1190⟩,⟨(R Z2183 u98 98),(R Z6536 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z2972⟩,⟨⟨Z291,Z4154,Z291,Z291⟩,⟨Z1410,Z5180,Z1410,Z1410⟩,⟨(R u109 Z2324 109),Z6914,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3088⟩,⟨⟨(R Z536 u12 12),Z4543,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),(R Z5724 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2522,(R (R Z7733 u98 98) u104 104),Z2522,Z2522⟩,Z3385⟩,⟨⟨(R u84 Z922 84),(R Z4858 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1871,Z6096,Z1871,Z1871⟩,Z2734,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4051 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1242 88),(R (R Z5008 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2230,(R Z6606 u104 104),Z2230,Z2230⟩,Z2994⟩,⟨⟨(R u103 Z336 103),Z4210,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u84 Z1450 84),Z5460,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),(R (R Z7129 u98 98) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4606,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5786,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z7797 u104 104),Z2575,Z2575⟩,Z3460⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z4916 u12 12) u76 76),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R (R Z1971 u98 98) u104 104),Z6218,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z2777,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4084 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1310,(R (R Z5026 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2254,(R Z6756 u104 104),Z2254,Z2254⟩,Z3028⟩,⟨⟨(R u88 Z382 88),Z4334,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u93 Z1491 93),Z5545,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7323,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u64 Z3269 64)⟩,⟨⟨(R Z748 u16 16),Z4716,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1815,(R Z5868 u127 127),Z1815,Z1815⟩,(R u113 Z2616 113),Z3528⟩,⟨⟨(R u93 Z1070 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2029 103),Z6360,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u103 Z2819 103),Z3774⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4112 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1360,(R (R Z5049 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u45 Z2300 45),(R Z6846 u98 98),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3058 64)⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨(R u93 Z1527 93),Z5676,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z7539 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4739 u12 12) u76 76),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,Z2668,Z3595⟩,⟨⟨(R u88 Z1135 88),(R (R Z4969 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z2121 109),Z6440,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u88 Z2873 88),Z3857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20540 ok20540)
