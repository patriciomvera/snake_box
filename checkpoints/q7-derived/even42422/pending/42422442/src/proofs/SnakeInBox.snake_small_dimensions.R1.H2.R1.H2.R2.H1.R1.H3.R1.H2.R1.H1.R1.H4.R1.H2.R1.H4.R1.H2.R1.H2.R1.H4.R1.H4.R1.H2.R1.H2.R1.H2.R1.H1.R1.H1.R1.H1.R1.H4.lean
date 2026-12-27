import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050111280365782) (lf 8560027923010472411158) (lf 57349)) (node (lf 101715094462601) (lf 13423108168) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 117659421818926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 2056272) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 1122313) (lf 3326231) (lf 9076545771971115532324) (lf 1122313)) (node (lf 99517145063557) (lf 7379517363785671557136) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466523) (lf 12885917760) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 882806692436803640) (lf 1843423) (lf 1843423))) (node (node (lf 25839664226311) (lf 3342661) (lf 25839664226311) (lf 25839664226311)) (node (lf 1044928033423917192) (lf 10201563160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15369576645) (lf 137997836746760) (lf 15369576645) (lf 15369576645)) (node (lf 7047274567) (lf 1130538761970434152) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108525670547) (lf 878297594512916496) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416622121) (lf 7896026211044618059816) (lf 35737416622121) (lf 35737416622121)) (node (lf 129757137633420) (lf 698140415546802196) (lf 129757137633420) (lf 129757137633420)) (node (lf 140203907735787) (lf 1098955282677366796) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1597575) (lf 8523800687) (lf 108862657576996) (lf 1597575)) (node (lf 221203) (lf 17046986878) (lf 221203) (lf 221203)) (node (lf 9076653869361651925158) (lf 864790092823658548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 882795697320525860) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 110511187370119) (lf 3195173) (lf 7969885242734605287460) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 131951059927056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559221) (lf 1144024264971616328) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 1130512371275055172) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11745222795) (lf 3277145) (lf 11745222795) (lf 11745222795)) (node (lf 26941055082509) (lf 7896026204447548293148) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 10403020812) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309060) (lf 756694358065217564) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 91882494649641645491159056) (lf 117659019165736) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 16309199059) (lf 137998642053140) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 7231862345302922264590) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 9463472261) (lf 7584096321) (lf 14496235568) (lf 9463472261)) (node (lf 8117414155484147122316) (lf 6198817656675055681552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11511025036863824265240) (lf 864791192335286326) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1007711) (lf 137999850012710) (lf 1007711) (lf 1007711))) (node (node (lf 7379454317793767399556) (lf 3359023) (lf 9002983976757023670310) (lf 7379454317793767399556)) (node (lf 22542605918217) (lf 6641602569237720039448) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341855) (lf 1080987064193646688) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 972886381565771846) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3244397) (lf 44533509398537) (lf 44533509398537)) (node (lf 1062952877763674276) (lf 10469998620) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729796874309) (lf 1071941932861472780) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 9002758780282980319240) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118209782161559) (lf 13087604776) (lf 118209782161559) (lf 118209782161559)) (node (lf 64325255864341) (lf 105564659515436) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307415701) (lf 1130504671606538262) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990184) (lf 9932767252) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 135253218738246) (lf 1543626759)) (node (lf 319523) (lf 92368640737296) (lf 319523) (lf 319523)) (node (lf 864792845361676440) (lf 139650191573046) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389369941) (lf 108862053597232) (lf 8389369941) (lf 8389369941))) (node (node (lf 95118293049483) (lf 3391803) (lf 1098997064119550032) (lf 95118293049483)) (node (lf 57727649128457) (lf 7822320290746845429784) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115624304824) (lf 698140414741495816) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 138004682096720) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 96218744414351) (lf 1008893186271871006) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502109321) (lf 882790748645785614) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788193594314408036) (lf 675616915288408076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 31337759301653) (lf 1080959579020197934) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702322458773) (lf 139649520484396) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130538756467507222) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706416615636) (lf 8707836061681529323540) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 155655) (lf 1144050110474928310) (lf 747680004737122326) (lf 155655)) (node (lf 119307280490633) (lf 14362632278) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957927) (lf 9371954891426951331886) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106603545) (lf 16846225512) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 40134926016521) (lf 3375389) (lf 972867685371478052) (lf 40134926016521)) (node (lf 6641602578041397330052) (lf 7822320286348798918672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2056347) (lf 116561655005256) (lf 2056347) (lf 2056347)) (node (lf 17114587351) (lf 101165472284728) (lf 17114587351) (lf 17114587351))) (node (node (lf 9961448981879765196806) (lf 3260743) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 8412670170696942895236) (lf 1130531058946473992) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1130537662861443182) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108525703317) (lf 13087408144) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446959) (lf 8855301938875533361192) (lf 62126769446959) (lf 62126769446959)) (node (lf 15973728454) (lf 738675560972320788) (lf 15973728454) (lf 15973728454)) (node (lf 16175194343) (lf 6051207674188580175886) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443547838) (lf 129753378816036) (lf 7158066364012550996100)) (node (lf 1269899) (lf 6198790635077291409424) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 8265096207105371308084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 1044925283906158628) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 92919001325701) (lf 3326245) (lf 8560262117887677497380) (lf 92919001325701)) (node (lf 100616656707719) (lf 139647641436176) (lf 100616656707719) (lf 100616656707719)) (node (lf 12685058205) (lf 123159530176596) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 1130522266879852612) (lf 843877) (lf 843877))) (node (node (lf 11745353871) (lf 3375457) (lf 11745353871) (lf 11745353871)) (node (lf 90671650296583557193433100) (lf 105563585773596) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1646665) (lf 85221546786828) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 107761266884616) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 47830836387863) (lf 10940022812) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282405043) (lf 131952670539816) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 1130533258775068692) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 8781388847497343172622) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 16509747248) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 7379409277394614468624) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 101717107974313) (lf 109963377180726) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810643) (lf 1130531060959739942) (lf 1810643) (lf 1810643))) (node (node (lf 9597722763) (lf 3211569) (lf 891820483057057840) (lf 9597722763)) (node (lf 57727649128487) (lf 774702707113295896) (lf 57727649128487) (lf 57727649128487)) (node (lf 17114341567) (lf 1144037459111149664) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1130533262130511942) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605750792) (lf 3285391) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1062952877763625100) (lf 8264916051025648255006) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57729259970569) (lf 1107970729880502284) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461608) (lf 972852292208689160) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 100615985488007) (lf 810742501865848876) (lf 100615985488007) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 8265042159511796252716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 1130512368188047382) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 130851816718356) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4764917767) (lf 3211535) (lf 134154915053656) (lf 4764917767)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 8265096213702441074752) (lf 417835) (lf 417835)) (node (lf 1843421) (lf 16844980272) (lf 1843421) (lf 1843421))) (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716168335525) (lf 7896161310237346398232) (lf 101716168335525) (lf 101716168335525)) (node (lf 565315) (lf 738675560167014408) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 138005219033168) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 131404458746023) (lf 139648580960286) (lf 131404458746023) (lf 131404458746023)) (node (lf 972888033719779464) (lf 85221681266702) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726061) (lf 101164465455116) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846103) (lf 12080930868) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002839869819446395028) (lf 7822239238048180518958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 11141341222) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705476960436) (lf 91269531746326) (lf 134705476960436) (lf 134705476960436))))) (node (node (node (node (lf 1106053) (lf 1007731) (lf 1098960780235505686) (lf 1106053)) (node (lf 972861642219094152) (lf 15033983072) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 7379517383576880857140) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332425) (lf 16846323828) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760605864921497911300) (lf 3490077) (lf 1107975676205858852) (lf 79791760605864921497911300)) (node (lf 8412526040113556504708) (lf 109960827043856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362575901) (lf 123158724870216) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 1044936279022436408) (lf 17114587295) (lf 17114587295))) (node (node (lf 87420906365063) (lf 3211601) (lf 87420906365063) (lf 87420906365063)) (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 1098963530357309448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040927463) (lf 76974940848136) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 774708756306296856) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695672361) (lf 8855337967672552390696) (lf 62125695672361) (lf 62125695672361)) (node (lf 130856783495310) (lf 137998641790996) (lf 130856783495310) (lf 130856783495310)) (node (lf 16175194287) (lf 9529851918) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2483101701) (lf 8523849825) (lf 11140464678) (lf 2483101701)) (node (lf 10478164998020038606860) (lf 7379382255796850196496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 31339772813337) (lf 1008905280899776564) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638600) (lf 91269867372582) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110511187435657) (lf 3260711) (lf 9003056033251550101540) (lf 110511187435657)) (node (lf 6715398561535624495238) (lf 85772107743256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362592303) (lf 14228095060) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 1071964473856475204) (lf 876647) (lf 876647))) (node (node (lf 26939175854093) (lf 3309923) (lf 26939175854093) (lf 26939175854093)) (node (lf 90673421238057828838834188) (lf 109961632350236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 882790748511567884) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040680) (lf 127552476479496) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 84023517546404981246148614) (lf 774711505823563816) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16308953267) (lf 8264925065921484406828) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610133) (lf 1130538756333289492) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722499121) (lf 882783597659455502) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 134152767569976) (lf 13221666949)) (node (lf 105014031999119) (lf 6420223621556246741008) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107875993) (lf 963870384137617462) (lf 101717107875993) (lf 101717107875993)) (node (lf 2056415) (lf 1098969578946330662) (lf 2056415) (lf 2056415))) (node (node (lf 24740957888523) (lf 3359031) (lf 972886377069330480) (lf 24740957888523)) (node (lf 31339370061861) (lf 8264925054926368129048) (lf 31339370061861) (lf 31339370061861)) (node (lf 12819226783) (lf 17046683772) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 1107994370387132486) (lf 1876069) (lf 1876069))) (node (node (lf 79724123619464) (lf 3195253) (lf 79724123619464) (lf 79724123619464)) (node (lf 61026184060967) (lf 8264961087021922041886) (lf 61026184060967) (lf 61026184060967)) (node (lf 57730333745161) (lf 10403037198) (lf 57730333745161) (lf 57730333745161)) (node (lf 1080992018976014504) (lf 972852292208951304) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 6715326495144419672198) (lf 963877534184423468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322573477) (lf 8855446056262632734764) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 1130522263792844822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 738671705970737172) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 11208302727) (lf 3408145) (lf 135255903092846) (lf 11208302727)) (node (lf 55528894341157) (lf 7084333429808762830864) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548459) (lf 117660629778496) (lf 1548459) (lf 1548459)) (node (lf 1810589) (lf 138004279394352) (lf 1810589) (lf 1810589))) (node (node (lf 11611021453) (lf 3473729) (lf 11611021453) (lf 11611021453)) (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728707) (lf 137997836484616) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1071975468972752984) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004465157) (lf 3359103) (lf 29139004465157) (lf 29139004465157)) (node (lf 1071961176664260774) (lf 7084333443002902364200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15906611397) (lf 1044920335231418382) (lf 15906611397) (lf 15906611397)) (node (lf 15906676909) (lf 134149814779916) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846089) (lf 900827140072210486) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339772796967) (lf 8265006131814288850990) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 2056240) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 10066984982) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597573) (lf 2056427) (lf 91270471270436) (lf 1597573)) (node (lf 972878684850651272) (lf 131954482577520) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438565960) (lf 16846340214) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 84122371432583) (lf 3440927) (lf 9076626836764408348708) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 117657408552976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8389107765) (lf 1080973870054113352) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 1130534360702631992) (lf 6510288977) (lf 6510288977))) (node (node (lf 10671497359) (lf 3359063) (lf 10671497359) (lf 10671497359)) (node (lf 26941055131685) (lf 95667980976156) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 698136016963354636) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 666607514862911496) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 1080953530968047640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 116559507521576) (lf 62126769446953) (lf 62126769446953)) (node (lf 1513271052884049936) (lf 1130511268542185492) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 17114718383) (lf 135249460641806) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 4630618117) (lf 8523620417) (lf 134151559610406) (lf 4630618117)) (node (lf 846763051944411276) (lf 83572547584016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35737953542185) (lf 12080611380) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627771322520) (lf 1130511269750145062) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7379382255801213173892) (lf 3457321) (lf 972868784883105830) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 7379454317788934766616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309023) (lf 131955757547606) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 1107993270875504708) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398543) (lf 3260777) (lf 44533509398543) (lf 44533509398543)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745223) (lf 85221547048972) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960214593576) (lf 9002749773083725561864) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 87421443301511) (lf 819747502097350696) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638579221) (lf 8855247897879028072492) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319301) (lf 747682760361295894) (lf 134704470319301) (lf 134704470319301)) (node (lf 7583965233) (lf 91269397528596) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 134153572876356) (lf 1006706695)) (node (lf 999903581552459926) (lf 7379454313390888255504) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288604825) (lf 1008906380411404342) (lf 106115288604825) (lf 106115288604825)) (node (lf 1126021967398977690) (lf 101165472088112) (lf 1126021967398977690) (lf 1126021967398977690))) (node (node (lf 9887652990688889487364) (lf 3178809) (lf 1044953867785797680) (lf 9887652990688889487364)) (node (lf 57728185999397) (lf 8264961083723387158552) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362543153) (lf 698136016694919176) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 127553751547984) (lf 7047258149) (lf 7047258149))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 61026049777679) (lf 7896107270340352737310) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 1130494775464869902) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040943787) (lf 78074720927756) (lf 16040943787) (lf 16040943787))) (node (node (lf 7896026205551489900678) (lf 1144008874291871788) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 131952938975276) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587159) (lf 1071941933532561430) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727329169461) (lf 9002758786880050085908) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 13355835527) (lf 3195157) (lf 7305658340891777351716) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 8264925050528321617936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564843) (lf 123158187999296) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 134150821412912) (lf 8523604055) (lf 8523604055))) (node (node (lf 11611119757) (lf 3195205) (lf 11611119757) (lf 11611119757)) (node (lf 128104447385737) (lf 9371954879332323426328) (lf 128104447385737) (lf 128104447385737)) (node (lf 11953940559313576148996) (lf 1130511267736879112) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1071984265065775208) (lf 15369543845) (lf 15369543845))) (node (node (lf 86321931657363) (lf 878294295977984016) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365801) (lf 7379508369780556333096) (lf 26941189365801) (lf 26941189365801)) (node (lf 15839494340) (lf 1098963530759962638) (lf 15839494340) (lf 15839494340)) (node (lf 13503584177088541573222) (lf 7969732107153134878732) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10330573028832560971784) (lf 1008911880586788928) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 65424767508503) (lf 8265042160611307880494) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 16845930564) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310323415) (lf 738672805482364950) (lf 140204310323415) (lf 140204310323415)))))) (node (node (node (node (node (lf 90117) (lf 1144050111280365750) (lf 8781388851895389683734) (lf 90117)) (node (lf 119307280507017) (lf 13423370312) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 8855446057362144362542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 14496784472) (lf 1777753) (lf 1777753))) (node (node (lf 40133315338247) (lf 3375385) (lf 828752495148138532) (lf 40133315338247)) (node (lf 125906229469349) (lf 8265006115321614434320) (lf 125906229469349) (lf 125906229469349)) (node (lf 2056371) (lf 139650862661696) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1130511270958104632) (lf 17114603743) (lf 17114603743))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 1044936279962468488) (lf 139648178307096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490495621) (lf 972862740790706184) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 1130534364192292972) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283283) (lf 1080953530431176720) (lf 117110136283283) (lf 117110136283283)) (node (lf 26941189333009) (lf 8264961092519480180776) (lf 26941189333009) (lf 26941189333009)) (node (lf 16040845511) (lf 1130485979774369812) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 81373390077966) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1204363) (lf 115457101795695841518534718) (lf 11006509092) (lf 1204363)) (node (lf 1286299) (lf 17046683715) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925142) (lf 7822320306140008218676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 891802896575283236) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110512261111943) (lf 3227941) (lf 8560181053094384680996) (lf 110512261111943)) (node (lf 100617059377319) (lf 1080943083728535568) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559213) (lf 8265105231896812109908) (lf 12953559213) (lf 12953559213)) (node (lf 15101313244) (lf 107762542051396) (lf 15101313244) (lf 15101313244))) (node (node (lf 96217938911367) (lf 3342681) (lf 96217938911367) (lf 96217938911367)) (node (lf 59926672416805) (lf 8264961085922410414108) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 738675560435449868) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 91268592222216) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645356941328) (lf 8855446054063609479208) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14295916691) (lf 972862741596012564) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 7305649321597894688782) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 10000343173) (lf 3162371) (lf 15570108464) (lf 10000343173)) (node (lf 1302559) (lf 6346391609265000529936) (lf 1302559) (lf 1302559)) (node (lf 11511056563710617518104) (lf 7896107283534492270646) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1007699) (lf 972868789379727398) (lf 1007699) (lf 1007699))) (node (node (lf 1138699) (lf 3457327) (lf 972878680487821360) (lf 1138699)) (node (lf 57727112241189) (lf 7379472332187444281368) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575607) (lf 9372026976508780085344) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130522267014070342) (lf 1990887) (lf 1990887))) (node (node (lf 10035244958226898321416) (lf 3309933) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1062944631225090188) (lf 139648446742556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535120437257) (lf 1130534357749841932) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 882780298319101960) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 100615985488019) (lf 92369916493864) (lf 100615985488019) (lf 100615985488019)) (node (lf 64324987297813) (lf 864785694777147436) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771093) (lf 882790749182656534) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175186156) (lf 118757188632596) (lf 16175186156) (lf 16175186156)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 14496235600) (lf 2617368583)) (node (lf 1351843) (lf 6420241635954756255760) (lf 1351843) (lf 1351843)) (node (lf 499763) (lf 7896107289032050409536) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 138001997414448) (lf 6241820701) (lf 6241820701))) (node (node (lf 10537246859) (lf 3440955) (lf 1099005860212703312) (lf 10537246859)) (node (lf 57728185999369) (lf 7896107267041817853976) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953567420) (lf 1130485978969063432) (lf 12953567420) (lf 12953567420)) (node (lf 7852564517) (lf 134150821412944) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 131403384971431) (lf 9371954882630858309662) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595131529) (lf 1130511268139532302) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144620) (lf 90169349013516) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 48929945346069) (lf 11678277678) (lf 48929945346069) (lf 48929945346069)) (node (lf 6936804533563976614036) (lf 1144008871808827436) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151174) (lf 11006148635) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706416615604) (lf 9002983966861419020308) (lf 134706416615604) (lf 134706416615604))))) (node (node (node (node (lf 548871) (lf 9372058511608756486326) (lf 7305658333195195957270) (lf 548871)) (node (lf 119309428007061) (lf 1144031966183538774) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 131953073193006) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348809) (lf 15838961772) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40134926082057) (lf 3391773) (lf 1044925280483147812) (lf 40134926082057)) (node (lf 8412526040113757855906) (lf 7896107262643771342864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9224227824150015983770) (lf 8265105225299742343240) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14967038111) (lf 138001057972280) (lf 14967038111) (lf 14967038111))) (node (node (lf 87420906365067) (lf 3293511) (lf 87420906365067) (lf 87420906365067)) (node (lf 11745468587) (lf 711654511353249820) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 1130533257969762312) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1108016360619688046) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190661) (lf 1143993478645309456) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688721) (lf 105564391079976) (lf 62125695688721) (lf 62125695688721)) (node (lf 14899789966) (lf 747682760227078164) (lf 14899789966) (lf 14899789966)) (node (lf 132507192058031) (lf 675618014800035854) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1089541) (lf 1148555359906676926) (lf 130852890460196) (lf 1089541)) (node (lf 1286173) (lf 6420151563962208682000) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 116560312827956) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 1130531060825522212) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 110511187370117) (lf 3162407) (lf 9002983975657512042532) (lf 110511187370117)) (node (lf 127005875314855) (lf 1143993478646038544) (lf 127005875314855) (lf 127005875314855)) (node (lf 12684992669) (lf 1008922873085821012) (lf 12684992669) (lf 12684992669)) (node (lf 876645) (lf 1044942876092203076) (lf 876645) (lf 876645))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 90673421238059478307651620) (lf 864776898684125212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 137998104920076) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 108860778528776) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 47832447000599) (lf 89620667662364) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170899) (lf 9372026945722454507560) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1071941933398343700) (lf 1744981) (lf 1744981)) (node (lf 62129856716849) (lf 9002749776382260445198) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11074117765) (lf 3293443) (lf 12348686392) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 7895918111459421437968) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101717107974297) (lf 8265105215404137693238) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1130533259983028262) (lf 2056413) (lf 2056413))) (node (node (lf 11476787339) (lf 3244337) (lf 107757508788272) (lf 11476787339)) (node (lf 31338833174537) (lf 9371720692151699734552) (lf 31338833174537) (lf 31338833174537)) (node (lf 12819292335) (lf 16107143280) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 1071965573368102982) (lf 1925283) (lf 1925283))) (node (node (lf 79724190736521) (lf 3309935) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433647) (lf 8264925058224903012382) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 1130538755796418572) (lf 57730333810761) (lf 57730333810761)) (node (lf 8855486620552901755048) (lf 1044909887320358920) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 118208171532423) (lf 819749701120606252) (lf 118208171532423) (lf 118208171532423)) (node (lf 93091568025198314593222676) (lf 109962706092076) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 85222218137622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4765048839) (lf 3244303) (lf 135254426697816) (lf 4765048839)) (node (lf 1351717) (lf 94567664025616) (lf 1351717) (lf 1351717)) (node (lf 94905178124558540946620442) (lf 116561118134336) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 118757658394672) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731940485) (lf 3375425) (lf 9731940485) (lf 9731940485)) (node (lf 92919941079177) (lf 8265096191712208519192) (lf 92919941079177) (lf 92919941079177)) (node (lf 581699) (lf 747682759421771784) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1044953871208480856) (lf 15638241477) (lf 15638241477))) (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 6420241649148895789096) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044945627757707400) (lf 137998239399950) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177957) (lf 107761535320076) (lf 16175177957) (lf 16175177957))) (node (node (lf 31337759285257) (lf 98966986260532) (lf 31337759285257) (lf 31337759285257)) (node (lf 9002857884217955877012) (lf 7896026214343152943150) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 10066722838) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138821) (lf 1007723) (lf 1107967979624464406) (lf 1138821)) (node (lf 972878684850667668) (lf 16107462768) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669463) (lf 7896026217641687826484) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332377) (lf 16509747227) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 79791760605869319544422404) (lf 3522845) (lf 7305739405685070168100) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 9371846788543219826704) (lf 1368103) (lf 1368103)) (node (lf 8389140541) (lf 1008916276016054344) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 1130531062167699512) (lf 1843297) (lf 1843297))) (node (node (lf 96216999387271) (lf 3244369) (lf 96216999387271) (lf 96216999387271)) (node (lf 15772016811) (lf 94568469331996) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1130537656016338952) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 9076428662987640897544) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670533) (lf 900809545872900120) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416605713) (lf 109962437656616) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 828747553519894548) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 9530114062) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4630585349) (lf 8523849793) (lf 101166210285606) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 7822104113566684741648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558569) (lf 9371954894725486215220) (lf 35737953558569) (lf 35737953558569)) (node (lf 1008925627905638552) (lf 137999849750566) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110512261177481) (lf 3309863) (lf 9076843009546522525732) (lf 110512261177481)) (node (lf 8486322024707362447522) (lf 7379409281792660979736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362592287) (lf 139652204838996) (lf 4362592287) (lf 4362592287)) (node (lf 942183) (lf 1130534361507938372) (lf 942183) (lf 942183))) (node (node (lf 44531361898509) (lf 3178857) (lf 44531361898509) (lf 44531361898509)) (node (lf 90673421238059478307602444) (lf 8265096193911231774748) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933703852103) (lf 1130511268005314572) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 134149546344456) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87421443301523) (lf 878296496611885096) (lf 87421443301523) (lf 87421443301523)) (node (lf 16308920467) (lf 95669054717996) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 10403102742) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 972855590743834638) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 135252279214136) (lf 13221798021)) (node (lf 122606218043535) (lf 6641584550441164013584) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703145) (lf 9371909859828724056118) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971))) (node (node (lf 24740957921293) (lf 3408183) (lf 1098987168514752560) (lf 24740957921293)) (node (lf 26940786647049) (lf 7379508360984463310872) (lf 26940786647049) (lf 26940786647049)) (node (lf 17114325167) (lf 10402881584) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 1130538759688732742) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731948684) (lf 3277173) (lf 9731948684) (lf 9731948684)) (node (lf 61026184060943) (lf 100066161770526) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125765) (lf 16845488142) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 1098953083654373384) (lf 1925227) (lf 1925227))) (node (node (lf 7895918115861830975622) (lf 1080958479508570156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 123156845821996) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834291348) (lf 1044920335768289302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 7305649324896429572116) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 135256305746036) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 7379481334988652527632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548443) (lf 963875881695756352) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 138004547862576) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3506497) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402121) (lf 8855446045267516456984) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 828747552714588168) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1130534362850115672) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071952929991475342) (lf 7379481348182792060968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14832672909) (lf 1130531059349127182) (lf 14832672909) (lf 14832672909)) (node (lf 1080994218402152620) (lf 135249326424076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10330428896601853558792) (lf 1080971125167358006) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930791) (lf 8855301942174068244526) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116164807) (lf 12349300792) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 118757322850326) (lf 140204310421719) (lf 140204310421719))))) (node (node (node (node (lf 1138823) (lf 8389566573) (lf 11006246948) (lf 1138823)) (node (lf 1269787) (lf 1335420) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 8265006135112823734324) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691760790363645214744) (lf 747687708499165220) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 92918464454791) (lf 3473695) (lf 7305793448880598712356) (lf 92918464454791)) (node (lf 88859811120685952419553314) (lf 8855446040869469945872) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4094009373) (lf 9372026963314640552008) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1130537659237564472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745239183) (lf 3424599) (lf 11745239183) (lf 11745239183)) (node (lf 26941055131661) (lf 7379508363183486566428) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 698139315498287116) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 82472499068936) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 10939990040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695639569) (lf 9371900844932887904296) (lf 62125695639569) (lf 62125695639569)) (node (lf 12396716473473078722576) (lf 891797948303196180) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9372026984762366017710) (lf 6125057700878335901710) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 2483200005) (lf 8389533793) (lf 135251071254566) (lf 2483200005)) (node (lf 990878240020267148) (lf 6198808649475800924176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 139650057355316) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 891803996086911014) (lf 778333) (lf 778333))) (node (node (lf 7379454313395251101828) (lf 3375405) (lf 1044926379994775590) (lf 7379454313395251101828)) (node (lf 1384489) (lf 7895963151853741735960) (lf 1384489) (lf 1384489)) (node (lf 8523341879) (lf 14362312790) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1130538759554515012) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3309929) (lf 26939175837705) (lf 26939175837705)) (node (lf 130304812884133) (lf 1008892086760243228) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166964745) (lf 972862741059141644) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789404873) (lf 747672308155727880) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 100615985504407) (lf 900812295390167080) (lf 100615985504407) (lf 100615985504407)) (node (lf 64324987412517) (lf 8264961094718503436332) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 1130494776001740822) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 9932505108) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 135253084520516) (lf 1543577607)) (node (lf 999903581552459918) (lf 7822176171160722800656) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992488) (lf 9371954895824997842998) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 138001057775664) (lf 6510321749) (lf 6510321749))) (node (node (lf 86321394720907) (lf 3211577) (lf 1099005860212703280) (lf 86321394720907)) (node (lf 57727112224777) (lf 100065759117336) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806208975238779568176) (lf 1130481580922486792) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 138004279394384) (lf 7852630117) (lf 7852630117))) (node (node (lf 1543675923) (lf 3277175) (lf 1543675923) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 8265105202209998159902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125705) (lf 85221681004558) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764565946538) (lf 81373255860236) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 7896026205551422750854) (lf 819750800632234030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 1080958476891324460) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 1130534358420930582) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 81369229557780) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 11208417415) (lf 3277077) (lf 7969741127546529169444) (lf 11208417415)) (node (lf 99517413531813) (lf 95667175669776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564827) (lf 1008911877969543232) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 138005084799024) (lf 6376054815) (lf 6376054815))) (node (node (lf 6346382602072256233604) (lf 3227973) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128105521160329) (lf 131951596797976) (lf 128105521160329) (lf 128105521160329)) (node (lf 97926681115941660810297348) (lf 891797947497889800) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1130534363923857512) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 774708755769425936) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 8264952085320225423400) (lf 35737416622125) (lf 35737416622125)) (node (lf 14765555852) (lf 1130537656418992142) (lf 14765555852) (lf 14765555852)) (node (lf 13503521126143666995246) (lf 8560027917512914272268) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84122774184073) (lf 12886237248) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 13288824902) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310323383) (lf 6789140491931134230550) (lf 140204310323383) (lf 140204310323383)))))) (node (node (node (node (node (lf 286725) (lf 1144050111280234678) (lf 9002749780780306956310) (lf 286725)) (node (lf 119309428007063) (lf 1144024269602144328) (lf 119309428007063) (lf 119309428007063)) (node (lf 93696104703966975552176150) (lf 123156980039726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287348821) (lf 16846094424) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 22541666230281) (lf 3408153) (lf 882795691481890852) (lf 22541666230281)) (node (lf 99517413499013) (lf 8855301925681393827856) (lf 99517413499013) (lf 99517413499013)) (node (lf 1400987) (lf 7896161336625625464904) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375))) (node (node (lf 81604190059559036492267526) (lf 3211591) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1044936279962452104) (lf 1143997876692549656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15369674949) (lf 1130522262853320712) (lf 15369674949) (lf 15369674949)) (node (lf 7986864231) (lf 1130537662727225452) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321931657349) (lf 1080971122617221136) (lf 86321931657349) (lf 86321931657349)) (node (lf 62125695688745) (lf 100066832859176) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966907023) (lf 10403086356) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 6051198666989325418510) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1335435) (lf 1148555360443678942) (lf 118758262374436) (lf 1335435)) (node (lf 1302683) (lf 17047249022) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 7896107282434980642868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764505) (lf 1130512369127571492) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 84122371432581) (lf 3260709) (lf 8707755005684329529380) (lf 84122371432581)) (node (lf 96218610196615) (lf 9372026932528314974224) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559197) (lf 8855401042256591503444) (lf 12953559197) (lf 12953559197)) (node (lf 15101313240) (lf 138001863278660) (lf 15101313240) (lf 15101313240))) (node (node (lf 10671480967) (lf 3359067) (lf 10671480967) (lf 10671480967)) (node (lf 59926672416781) (lf 100066027552796) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023044231) (lf 747682759690207244) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 9127198728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17044108140563) (lf 783715955829489692) (lf 17044108140563) (lf 17044108140563)) (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 1044920335634071572) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 7969732108252646506510) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 15972810800) (lf 11074084997)) (node (lf 10551816850382935736334) (lf 6420178585559972954128) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11511056563710483300376) (lf 8265042165009354391606) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 104576584825608356753915930) (lf 1130522264866586662) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1006739467) (lf 3506479) (lf 1044936275599491120) (lf 1006739467)) (node (lf 31339370061863) (lf 8264916047727113371672) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575599) (lf 15033401440) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1044943975603830854) (lf 1892547) (lf 1892547))) (node (node (lf 10035389073414974177288) (lf 3162479) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1062952877763674252) (lf 7379454321087469649950) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57730333745221) (lf 1098963530625744908) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789159081) (lf 891787497708060680) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 118208171532435) (lf 118208171532435)) (node (lf 93089501971846011145191444) (lf 7822320301741961707564) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 1130511268676403222) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175186152) (lf 127553281785876) (lf 16175186152) (lf 16175186152)))) (node (node (node (lf 4764852231) (lf 3244301) (lf 16375513168) (lf 4764852231)) (node (lf 1368227) (lf 6641602564839673528336) (lf 1368227) (lf 1368227)) (node (lf 499755) (lf 8265042170506912530496) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 10402529328) (lf 8389369885) (lf 8389369885))) (node (node (lf 11610988683) (lf 3473723) (lf 9003056061838852423768) (lf 11610988683)) (node (lf 89462576903014139050622984) (lf 8265042148516679974936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 12953567416) (lf 10402988040) (lf 12953567416) (lf 12953567416)) (node (lf 6778560549) (lf 138005084799056) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403384971407) (lf 131951999451166) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107668906121) (lf 891797947900542990) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177963) (lf 91268860657676) (lf 16175177963) (lf 16175177963))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 9002857885867424759972) (lf 8264952088618760306734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 11007123492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416484532) (lf 9003056024455457079316) (lf 134706416484532) (lf 134706416484532))))) (node (node (node (node (lf 155659) (lf 1024123) (lf 9076545764274534137878) (lf 155659)) (node (lf 119309428007049) (lf 15033720928) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091735) (lf 11677958190) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348761) (lf 15973179502) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79790579942186610048679940) (lf 3440925) (lf 1062939679261065252) (lf 79790579942186610048679940)) (node (lf 8412490009117514285188) (lf 8265042144118633463824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362575925) (lf 8855401035659521736776) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 972878684984377400) (lf 2089183) (lf 2089183))) (node (node (lf 96216999387275) (lf 3342663) (lf 96216999387275) (lf 96216999387275)) (node (lf 11611234443) (lf 8264898035527627112476) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504451858498) (lf 1071941932593037320) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798631) (lf 1130538762373087342) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235077) (lf 1143993478645571600) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416605737) (lf 7896107275837910876200) (lf 35737416605737) (lf 35737416605737)) (node (lf 15973531790) (lf 1130494775867523092) (lf 15973531790) (lf 15973531790)) (node (lf 17114734831) (lf 90169483231246) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 872488965) (lf 9408965512754617893054) (lf 134151425392676) (lf 872488965)) (node (lf 10478020865789331144716) (lf 6641512492847125954576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 8855446060660679245876) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 1071946881670430756) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110512261111941) (lf 3211559) (lf 9076770951952484466724) (lf 110512261111941)) (node (lf 100617059360903) (lf 7379400274593406222360) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564735) (lf 9371954912317672259668) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1130531062973005892) (lf 942181) (lf 942181))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 90673421184014633310388236) (lf 7822320292945868685340) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964805) (lf 828747552983023628) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129453998121) (lf 9127460872) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 30238650327059) (lf 900809546275553310) (lf 30238650327059) (lf 30238650327059)) (node (lf 16308936883) (lf 11275305000) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610181) (lf 1130534358286712852) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722695761) (lf 9076536752677232869390) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13221601413) (lf 3326211) (lf 118759604551736) (lf 13221601413)) (node (lf 10551960982613777367054) (lf 9371657637358869921808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115288719529) (lf 8855401025763917086774) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 1071947981182058534) (lf 1810587) (lf 1810587))) (node (node (lf 765696608578928779) (lf 3391797) (lf 972885277557686320) (lf 765696608578928779)) (node (lf 57728185999399) (lf 6715398552731947221016) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819292319) (lf 139654083887216) (lf 12819292319) (lf 12819292319)) (node (lf 1990819) (lf 1130534361642156102) (lf 1990819) (lf 1990819))) (node (node (lf 79724123619464) (lf 3342703) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941189349415) (lf 8264952079822667284510) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933703852041) (lf 698140415144149006) (lf 48933703852041) (lf 48933703852041)) (node (lf 1049465172316979368) (lf 1098953083654111240) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973740197) (lf 9371846803936382615596) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 137998776270870) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880275) (lf 135249863294996) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 135255500439656) (lf 9597689991)) (node (lf 29140078370853) (lf 6641611572038928285712) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 954868682440998976) (lf 1564861) (lf 1564861)) (node (lf 1810645) (lf 138003205521456) (lf 1810645) (lf 1810645))) (node (node (lf 95118293082253) (lf 3408193) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 1130494775062216712) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 1130531064315183192) (lf 15638241445) (lf 15638241445))) (node (node (lf 46731190542357) (lf 3506557) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 8264916056523206393896) (lf 131404458745999) (lf 131404458745999)) (node (lf 1044953874296258696) (lf 972862741193359374) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 9395896332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48929945329673) (lf 878307492667850806) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857885867424645268) (lf 8264961095818015064110) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1269808) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 101165136543766) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1204357) (lf 2089211) (lf 7969822184643240591382) (lf 1204357)) (node (lf 7969822186296669536392) (lf 16107044931) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 100617327796375) (lf 8264961099116549947444) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972287513) (lf 16510050422) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760605869320014209030) (lf 3359007) (lf 7969822192339821985828) (lf 79791760605869320014209030)) (node (lf 30239724216359) (lf 8855391997673941401616) (lf 30239724216359) (lf 30239724216359)) (node (lf 4094074925) (lf 9371954905720602493000) (lf 4094074925) (lf 4094074925)) (node (lf 53332690018385) (lf 1130533261190987832) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731956871) (lf 3391829) (lf 9731956871) (lf 9731956871)) (node (lf 8633859947400709554314) (lf 774704906136551452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 1107970729612066824) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257863) (lf 78074452492296) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 954852741401444376) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672337) (lf 8265096200508301541416) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750363153) (lf 1130504671472320532) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 130851414065166) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1409392645) (lf 8523751521) (lf 127554489745446) (lf 1409392645)) (node (lf 103914386137229) (lf 7895891089861657165840) (lf 103914386137229) (lf 103914386137229)) (node (lf 35737953558553) (lf 131953475846196) (lf 35737953558553) (lf 35737953558553)) (node (lf 977398781112287384) (lf 1130504672680280102) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 110512261243017) (lf 3326247) (lf 828753594659766310) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 8264852997332330070040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523358271) (lf 8855446079352376918102) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 1098986071620747332) (lf 843843) (lf 843843))) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 95119232770189) (lf 954848891231698972) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 891797947766325260) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282128667113555558440) (lf 135249057988616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 100615582834835) (lf 783718705078321192) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 7379508371979579588652) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 16845553686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161841) (lf 6051207677487115059220) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 108864805060676) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 6715371526736136437776) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703129) (lf 8855446061760190873654) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056403) (lf 1107976778201088038) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 3424567) (lf 118753162035248) (lf 80999653353768227677749252)) (node (lf 57727649128485) (lf 8264952076524132401176) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325151) (lf 698134917183275016) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 118757658394704) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731948680) (lf 3342709) (lf 9731948680) (lf 9731948680)) (node (lf 25841409253391) (lf 8265006123018195828766) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147973) (lf 738675560569667598) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 9002983960264349253640) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900690) (lf 11544059948) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 1008900882853265452) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130531059885998102) (lf 1761367) (lf 1761367)) (node (lf 68727329415253) (lf 7969732111551181389844) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 10134610055) (lf 3358995) (lf 747687701318516772) (lf 10134610055)) (node (lf 88255274414894044227608610) (lf 7822203192758487072784) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 2056381) (lf 9371909865326282195008) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 130852286480432) (lf 8523620447) (lf 8523620447))) (node (node (lf 10537246853) (lf 3547567) (lf 10537246853) (lf 10537246853)) (node (lf 101716168319113) (lf 123155503644696) (lf 101716168319113) (lf 101716168319113)) (node (lf 11953940565910847266882) (lf 1130504670667014152) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16443547845) (lf 1130538760896692312) (lf 16443547845) (lf 16443547845))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176664260750) (lf 8264925063722461151272) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906414733) (lf 1071941932995690510) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 738667307924226060) (lf 1957999) (lf 1957999))) (node (node (lf 10330573028832560988180) (lf 12215148598) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339772698647) (lf 105564793733166) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 16845832248) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 135249997512726) (lf 140204310421687) (lf 140204310421687))))) (node (node (node (node (lf 1204359) (lf 114852565098911132447113276) (lf 101166076067876) (lf 1204359)) (node (lf 237595) (lf 1015875) (lf 237595) (lf 237595)) (node (lf 135801968320663) (lf 8855301945472603127860) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438467608) (lf 90170355744804) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 110510650499207) (lf 3490079) (lf 7969876235535350530084) (lf 110510650499207)) (node (lf 88859811084653856798556166) (lf 123154966773776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389107757) (lf 13422788680) (lf 8389107757) (lf 8389107757)) (node (lf 123709958095064) (lf 1130538758749208632) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 96217938911371) (lf 3178841) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926672416811) (lf 8264952078723155656732) (lf 59926672416811) (lf 59926672416811)) (node (lf 127008023060679) (lf 1130484879725854732) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 6124994647185017716744) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 13087473688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446929) (lf 8265105207707556298792) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167571) (lf 1130512368053829652) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 738668407435853838) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4630683653) (lf 8389533761) (lf 12348489776) (lf 4630683653)) (node (lf 990895282651873428) (lf 7379400270195359711248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 31339638497305) (lf 8265006136212335362102) (lf 31339638497305) (lf 31339638497305)) (node (lf 761939) (lf 1130512369261789222) (lf 761939) (lf 761939))) (node (node (lf 7379454317793297612932) (lf 3391789) (lf 1098969576328527910) (lf 7379454317793297612932)) (node (lf 26940786663461) (lf 8264898033328603856920) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228243487) (lf 139652339056726) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 108862053679174) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3342697) (lf 44531361882121) (lf 44531361882121)) (node (lf 130303739076749) (lf 9371954881531346681884) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 1044920335097200652) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 7305658325498614562824) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 118208171548823) (lf 1080956280485314600) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510599237829) (lf 85222217875478) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507124990184) (lf 101165002326036) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 127556637229126) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 7895963147455695224848) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 131953610063926) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 107762541953072) (lf 8389402717) (lf 8389402717))) (node (node (lf 95117487743115) (lf 3277113) (lf 1108013059601662000) (lf 95117487743115)) (node (lf 31339370061833) (lf 8265006119719660945432) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115624304824) (lf 698139315229851656) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 138004547862608) (lf 7315693637) (lf 7315693637))) (node (node (lf 82814444134824463330082835) (lf 3342711) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91277957943850287122169894) (lf 8855446048566051340318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147913) (lf 137998239137806) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7969660049559096819724) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 900815593925050414) (lf 1253401) (lf 1253401)) (node (lf 134702859460773) (lf 9372026947921477763116) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 1098963531296833558) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 972858889278455828) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 13355901063) (lf 3162391) (lf 8560036937906308562980) (lf 13355901063)) (node (lf 95119098552453) (lf 7379508356586416799760) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056383) (lf 9371954901322555981888) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 135250333057072) (lf 8523603999) (lf 8523603999))) (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 828755251310133384) (lf 1080947481775046680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 11953940565910645915652) (lf 1130512367248523272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 1099005862830047336) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235091) (lf 774698305241579536) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941189365777) (lf 98967321215016) (lf 26941189365777) (lf 26941189365777)) (node (lf 15839297676) (lf 1107970730014720014) (lf 15839297676) (lf 15839297676)) (node (lf 13503584177088541573166) (lf 9002749775282748817420) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 101715094462613) (lf 12885450816) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 8265096203806836424750) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 16845946950) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 7231862349700968775702) (lf 140204310192311) (lf 140204310192311)))))) (node (node (node (node (node (lf 90119) (lf 1112522164304265398) (lf 9076536757075279380502) (lf 90119)) (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 1008901982364893230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 15570526312) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 40133852274697) (lf 3424537) (lf 891802890870849572) (lf 40133852274697)) (node (lf 125906229502117) (lf 105562780467216) (lf 125906229502117) (lf 125906229502117)) (node (lf 2056363) (lf 8265096218100487585864) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 1130512370469748792) (lf 1827031) (lf 1827031))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1400875) (lf 8264852999531353325596) (lf 1400875) (lf 1400875)) (node (lf 14295801989) (lf 1044920334828765192) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 1099009161364930670) (lf 7449927751) (lf 7449927751))) (node (node (lf 99516339658901) (lf 10939924496) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622097) (lf 8265006128515753967656) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040648847) (lf 16845537300) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 9002677718788222386190) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 127554355527716) (lf 1335443)) (node (lf 1269907) (lf 5829855753602429288464) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 109963242962996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 972867689868099620) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 92918464454789) (lf 3309861) (lf 9076689887159191650340) (lf 92918464454789)) (node (lf 127005338443943) (lf 9664692240) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058221) (lf 117661971955796) (lf 12685058221) (lf 12685058221)) (node (lf 15101296856) (lf 972885282054144068) (lf 15101296856) (lf 15101296856))) (node (node (lf 11745222791) (lf 3318163) (lf 11745222791) (lf 11745222791)) (node (lf 59926403915789) (lf 8265006121918684200988) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 1130494775330652172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 101164197019656) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 1080953531236483100) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 1008898683830009896) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130531059751780372) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 8560027918612425900046) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13221568645) (lf 3195139) (lf 16375513136) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 6715326490739862650896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719541) (lf 8855337975369133785142) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827037) (lf 1044926383417786406) (lf 1827037) (lf 1827037))) (node (node (lf 5033287691) (lf 3178801) (lf 1098979471933243440) (lf 5033287691)) (node (lf 26940786663433) (lf 94568200896536) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575583) (lf 139653010145376) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 1130531063107223622) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750796) (lf 3244399) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8707709974640019669132) (lf 8264898036627138740254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 1130537656284774412) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 74772159791112) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 118209782145171) (lf 878297596391964716) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 7896107278036934131756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 891797948437413910) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175169768) (lf 129752305074196) (lf 16175169768) (lf 16175169768)))) (node (node (node (lf 2617434119) (lf 3162383) (lf 16509747280) (lf 2617434119)) (node (lf 1400995) (lf 7379472327789397770256) (lf 1400995) (lf 1400995)) (node (lf 516147) (lf 109964048269376) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 8255045680) (lf 15101305045) (lf 15101305045))) (node (node (lf 86321394720901) (lf 3506491) (lf 86321394720901) (lf 86321394720901)) (node (lf 89464347826474012186542088) (lf 109961363914776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12953551032) (lf 16845438984) (lf 12953551032) (lf 12953551032)) (node (lf 15906709733) (lf 135250333057104) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 105015105872015) (lf 10604216350) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296258756) (lf 1130512367651176462) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873069) (lf 9395634188) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 48929945346057) (lf 1080962877555081268) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759956) (lf 7379517380278345973806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215052822) (lf 11006861348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1103514964915290292) (lf 90170020102166) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1040507) (lf 972859988790083606) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 15033172035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 139649654702126) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106505241) (lf 16846274670) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 79791760533807327459983364) (lf 3473693) (lf 1098968476816900132) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 8855337954478412857360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362575917) (lf 117661166649416) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1130522266074546232) (lf 1826975) (lf 1826975))) (node (node (lf 9731956875) (lf 3178833) (lf 9731956875) (lf 9731956875)) (node (lf 15772000427) (lf 7379472334386467536924) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 1130534357481406472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6912794663) (lf 1130538762775740532) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136316053) (lf 756694357796782104) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941055115281) (lf 8265042157312772997160) (lf 26941055115281) (lf 26941055115281)) (node (lf 15973728398) (lf 85222083657748) (lf 15973728398) (lf 15973728398)) (node (lf 140203907735727) (lf 91268994875406) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1409359877) (lf 8523849841) (lf 135250937036836) (lf 1409359877)) (node (lf 10478164998020038606868) (lf 6715299469142098378768) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813353) (lf 123157382692916) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307448473) (lf 1107975678689460260) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 92919001391241) (lf 3227943) (lf 8781695104366632828964) (lf 92919001391241)) (node (lf 127005875364007) (lf 8264843990133075312664) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592311) (lf 131955623329876) (lf 4362592311) (lf 4362592311)) (node (lf 827427) (lf 1130533261996294212) (lf 827427) (lf 827427))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 90673421238059478307651596) (lf 8265042150715703230492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 1130504670935449612) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 118756383326216) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 47832447049751) (lf 10940039198) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 139649252048936) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 1130537656821645332) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129722695729) (lf 747675606690611214) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 127555697705016) (lf 11074183301)) (node (lf 86441664369572064459407374) (lf 6346436645261274316816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288719513) (lf 117659958689846) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 1130534359494672422) (lf 1827027) (lf 1827027))) (node (node (lf 1155085) (lf 3424565) (lf 1098986069003108400) (lf 1155085)) (node (lf 57727112241161) (lf 7379481339386699038744) (lf 57727112241161) (lf 57727112241161)) (node (lf 17114325175) (lf 1144046255204171888) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 1130537660177088582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79724123619464) (lf 3482023) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941189316623) (lf 7379517371482252951582) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874249) (lf 1130485979371716622) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992019110232232) (lf 882780299124572168) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 118209782145159) (lf 900814494413422636) (lf 118209782145159) (lf 118209782145159)) (node (lf 99517816152213) (lf 116559775957036) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 972862741730230294) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 135255768875116) (lf 10134560903)) (node (lf 29140078338053) (lf 6715398548333900709904) (lf 29140078338053) (lf 29140078338053)) (node (lf 1548467) (lf 8265105220901695832128) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 127553751547952) (lf 14832803997) (lf 14832803997))) (node (node (lf 10537279629) (lf 3440961) (lf 10537279629) (lf 10537279629)) (node (lf 101716168335497) (lf 8265105198911463276568) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 85221278351368) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1130533263338471512) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780147877691534) (lf 6715398561528040243240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1044953874296242312) (lf 1130522263255973902) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177901) (lf 127552744914956) (lf 16175177901) (lf 16175177901))) (node (node (lf 48932092846101) (lf 900819991971561526) (lf 48932092846101) (lf 48932092846101)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1007664) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086116386390102) (lf 108861718052886) (lf 13798732086116386390102) (lf 13798732086116386390102))))) (node (node (node (node (lf 1335429) (lf 2056435) (lf 9076770944255903072278) (lf 1335429)) (node (lf 972878684850667656) (lf 16107724912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 135801968418983) (lf 8855256909476329340980) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287234073) (lf 16509788278) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 79791760605869320014209028) (lf 3408159) (lf 8560118002699601379364) (lf 79791760605869320014209028)) (node (lf 56628540203047) (lf 116557896908816) (lf 56628540203047) (lf 56628540203047)) (node (lf 4094074909) (lf 131954818023496) (lf 4094074909) (lf 4094074909)) (node (lf 6510321745) (lf 1071957876786708536) (lf 6510321745) (lf 6510321745))) (node (node (lf 96217938927759) (lf 3539285) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 14430052551) (lf 1130538755527983112) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 81372987424776) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 954870333587488792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416572945) (lf 8855392010868080934952) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192721) (lf 882790749048438804) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911023) (lf 134149948997646) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483134469) (lf 8523751489) (lf 130853024677926) (lf 2483134469)) (node (lf 121506572181645) (lf 8855121781696298680336) (lf 121506572181645) (lf 121506572181645)) (node (lf 31339772715033) (lf 1080962874937835572) (lf 31339772715033) (lf 31339772715033)) (node (lf 1008925627905540248) (lf 882796796832153638) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 6198790635083801870468) (lf 3424553) (lf 91264834207782) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 86871619387416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228309039) (lf 123159664394326) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 1130537660042870852) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898505) (lf 3228009) (lf 44531361898505) (lf 44531361898505)) (node (lf 130303739125925) (lf 8855446047466539712540) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 1130512367516958732) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282160193960348811304) (lf 738665108900970504) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 118207768879251) (lf 810740302842593320) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339638579237) (lf 8264952087519248678956) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 738675561106538518) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129454063665) (lf 90169885884436) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1105927) (lf 3178761) (lf 127556503011396) (lf 1105927)) (node (lf 999886538786652302) (lf 7084306408210998558736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101716973658265) (lf 123157516910646) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728667) (lf 1130538757541249062) (lf 1728667) (lf 1728667))) (node (node (lf 9887580933094851559428) (lf 3506487) (lf 134148203872304) (lf 9887580933094851559428)) (node (lf 31338833158153) (lf 98966247473176) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581121) (lf 1130480481410842632) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 138003205521488) (lf 7047258181) (lf 7047258181))) (node (node (lf 9731932296) (lf 3211639) (lf 9731932296) (lf 9731932296)) (node (lf 34637770711055) (lf 105563719991326) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514274869385) (lf 747682759824424974) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 9003056017858387312648) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026202252887867526) (lf 94568939749420) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 9371954890327439704108) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 1130533258909286422) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329415221) (lf 8560027921910960783380) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11208351879) (lf 3490067) (lf 6789149506826970382372) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 7895990169053459496976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564851) (lf 8855446067257749012544) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 138004682096688) (lf 6510338079) (lf 6510338079))) (node (node (lf 11610988677) (lf 3178821) (lf 11610988677) (lf 11610988677)) (node (lf 128105521160357) (lf 1008889887736987672) (lf 128105521160357) (lf 128105521160357)) (node (lf 11953868501719538221060) (lf 882790748243132424) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1071961176664227982) (lf 8855220874082240544808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15906611341) (lf 1130534357884059662) (lf 15906611341) (lf 15906611341)) (node (lf 69826572574767) (lf 738667310071709708) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573028832560988168) (lf 13087719478) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 65424767508519) (lf 7896107279136445759534) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 13154607172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 6125057705276382412822) (lf 135805995245751) (lf 135805995245751))))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 107763145932836) (lf 1335431)) (node (lf 253979) (lf 1597564) (lf 253979) (lf 253979)) (node (lf 7010591510958326464662) (lf 105565196386356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 828752501791981604) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 92919001325703) (lf 3178789) (lf 8560172045895129923620) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 9371954874934276915216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8389107741) (lf 139651399532616) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095064) (lf 891820488761327684) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 10671480971) (lf 3211609) (lf 10671480971) (lf 10671480971)) (node (lf 24741897609229) (lf 98966515908636) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503909063) (lf 698140415009931276) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 89620399226904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91882494582086001678942224) (lf 8855401018067335692328) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430150867) (lf 85222083919892) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 6789140487533087719438) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630814725) (lf 8389402689) (lf 655408) (lf 4630814725)) (node (lf 990895282651873420) (lf 9371648630159615164432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35737953443865) (lf 105565330604086) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 91269867634726) (lf 1007709) (lf 1007709))) (node (node (lf 7379454317793767399558) (lf 3457325) (lf 8560118003799113007142) (lf 7379454317793767399558)) (node (lf 31338833174565) (lf 92369177608216) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341871) (lf 131956428636256) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 138001997496390) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3195245) (lf 44533509398541) (lf 44533509398541)) (node (lf 846771849111306380) (lf 131951865233436) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933703852101) (lf 1130531059214909452) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108608430249) (lf 747672310303211528) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 118207768879239) (lf 11275624488) (lf 118207768879239) (lf 118207768879239)) (node (lf 64325255864357) (lf 8265006130714777223212) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 137998776008726) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507124990184) (lf 107762072190996) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 134153707094086) (lf 4764803079)) (node (lf 303139) (lf 8855193839290336739344) (lf 303139) (lf 303139)) (node (lf 833265998702641304) (lf 12214829110) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510321693) (lf 138001863180336) (lf 6510321693) (lf 6510321693))) (node (node (lf 9731940491) (lf 3359035) (lf 1108019656671526960) (lf 9731940491)) (node (lf 57728186064937) (lf 105563317338136) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115624304824) (lf 1130484879457419272) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693605) (lf 130852286480464) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 91277957943850287122169870) (lf 123155906297886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906181) (lf 1130504671069667342) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930605) (lf 6051207673089068548108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702859460757) (lf 11543740460) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 1130537656955863062) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 1098959680723877908) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13356032135) (lf 3277079) (lf 9002758795676143108132) (lf 13356032135)) (node (lf 125905692598437) (lf 98965710602256) (lf 125905692598437) (lf 125905692598437)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 138005219033136) (lf 15101321431) (lf 15101321431))) (node (node (lf 25839664226315) (lf 3293509) (lf 25839664226315) (lf 25839664226315)) (node (lf 1044936279962468516) (lf 9372026936926361485336) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14295834821) (lf 85221278613512) (lf 14295834821) (lf 14295834821)) (node (lf 7986815079) (lf 1130537662458789992) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516339626131) (lf 783715955024183312) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688749) (lf 7379517376979811090472) (lf 62125695688749) (lf 62125695688749)) (node (lf 15839494284) (lf 1130538755930636302) (lf 15839494284) (lf 15839494284)) (node (lf 13503584177088541540398) (lf 747674507178983436) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 119307280507029) (lf 963880284506996808) (lf 119307280507029) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 8855392014166615818286) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 1269840) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 7305649325995941199894) (lf 135805189939383) (lf 135805189939383)))))))
set_option maxRecDepth 524288 in
private def p33307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc40168f76a47721fc48452398e1617842895237a42e017c49d92358126217e493885ea467080c03780bc884f1c7c0398526884b109423b8426a4631ba43a6519d84be4672911c261244548be0eb81d5002a046405c522d84c20fdc166829f23961cda915c8af10d7256443552298bde149a913c01500220742912c26105960a748ef8092a4471c0c033829ea44309840ad81e107ea0a7c0d888b110ff252443f43ed85f6159405f43e987da11bc1f4521f8d0e145c2fb513b80fe44ea90ec1890cde173a4abc6810d451fbe35b87ef125e258c4ab514b8d1a1e34412504f89a6452a0ecc1d91f7a07b482641d983d607c47e141d583b200740ea4f219e42487481382d7209d487616d82e320393c867988f2705b23c8290dcf171e660f0c790521984c6012c14447e982be065a3f2c7e90d761f92882c02301c6441245fc94f117d485e3808734a42b0c241af52138df20a42908c5bb0cb1483e06480faa41b1f2c3f1520b8f961bd43f15209823e00a2903c7750b110ae626684d105714816265841ea407057c0e9493d91d224f2900c70300d61cd48ffc845126547f60af819ca3ef032409548098d0e1962402c8050d862022888c225222219620c0c18123ed47ee1328721057147e6262914e8d4f191c2c442598d1e0962352c6a70c8e1a9246ac95f11a947de33790e884b7134412d423f844608fa8fac4c50f3547ce2d087d0a3e324144a8c96312a147be133830d0051470e02f91c2a1e343c422c8196a3db0fdc14f51eb898a13728f4c857108b21144818510a3cf1c3c288c4eb0a214796275806b0a25254e4a48952a3c7099438e86cea3c30a7c8efd0fd10ad47762b18746a3b71a042c551d985de1c7403882b49e2704fc0a08f12a3af16dc8dc51d58122228645091d392c621628e8c9371197256446551cf8e66473614e91cba1fa24ca8e4c961118d471e09f8f70a38b46bc48751c389d614448e0c091237f240c4b08856a37b153c29a8cfca37701b42c551b989da15848dbc0470a1146d636788170f9b1f3432c51b38e221d228d8c4e909f11436275850ca35f258448151ada35a46bc81a82bd204d46be16a82c9203146b680d9043058640c28d5c64d0af546a600380d884ef097c13b51a780de02e251ac06d145f01cc2c54a27946a28bc0d78a26a34b1c443a351a389d21b5c2a084f8a3432194451519f8d021a7a8cec3bd0db200ec13c519b8dae151439a5199888222ac4b088d8a32f0c2c065812a9eb33d6409f81311f253d667ac81391ed946560af8198a3271a4426a882aa203133488051918cda13fc2bd518f902a1a243fe8828a31b087c25c81a70491462e1128258a3132054264882a8bcb1794428889898fb32fc424c82f198d139e2738c7d18ee20bc63d44e789ce330c4198cc089cf20dc41e8cc8834320643468793105611e43ad419b833600540d044e584c6011437b83d705ea0a3a060c4e708da139205fc0c1002202fa423c859001e2124423488792be221a8c3c4d310594616132840f05e20ada8c1c7a70dfa1cda8c0c6d904ed45fe09d917d827a40fa8bdc4cf104d45e62f685268b8b16e42e286589243032c1b0812a8017002c0008920a2ef0ec424551758cda15fa8b9d16511b545c64b08932a2df057c0eb482d902a20b246ec94911b945b6276826300a600a28b5c59f0cb145a63368658a2cf459c39a513180120004898487992c621e24a2c961128935d66bb8d750cb1459e8b2893491ff249c47f513182ee44c430d516592c622828b1c7cb100d45861da845ca2bf057c454c04f07c20672427c84f1151033611480cc92431b5c39a912b09f5246e4a48920912b246c44a4bdb906a20c45ed5153a2a622528aec81505721c74390882ca2b71c8415b515984ca0ae28abc15f03a145560948374a2a725cc494419383260604014515182fa0634014514f86160dd211ec66f0479453633685cc84b71a3c112812904b544de1119136a297205434687991055452613287230571451e25284e2a28b1dbc2be514391f621964ac8864a2832c0c22c8bae90f7252443d494192b2250289fc7cb0fc144c68988878a27b258c47c513b8e460ada48cc973123144e6445892a917b25a445e491b92e62592428c851123544de33884a5047d44d647f8927114d44ce2518852a263258c48f50eb8ce243aa897c8cf12be2232413c815104d44b600580010dae13e439a912b91f2258c49a51298eae1dca4b5c8cf12be25aa893c30b06e14496185877104fe0d023a8c6b910051d3e3a786b90ea125b642a896ca2471c644015121810a3c9288fc4a309b9447622c84dca2371154877446388c6100a88cc0f5047d445e13382690915214e1858344828f214c4398146a22b23b4445c9691115444e13d84a7067d44460b18258919b25a446644f189e21962887c59d0bc944363af832ea2170ea418584a70915442610e8665045d441e254818721d1441611f823b09520672881c2952061440611281bb04b143fe37a8508a1fb258445548c3929e230a460c973118143ee0af8028a1f3089412d496792d2259a87bc8eb21eb25cc44a50f392ee2276496889c92e325cc4b850f188a643be25084dca1db129c1a050eb844603e4255823e90ab21544484871843a034c1188147111625a4438423d8446062411e50e9844608f2873c0b50431) (ReplayFast.packedGroup 6 0x203c411451589d61452474c5452489224e47a8892908724b4421484d91d22132430c8e910c1212e493884a91cf249c485486d924e21b245cc94f117121ce4a78872919f257c46748b792be22da43ac96910e919164b9864482bb25cc0ae48d192e62342472c94912b5238e4ac891290c7258c431400f92c2003a35bc9310d6d1916492864488d7239c23548e191c611aa43bc8e508d521d6470846a82bb21d40ae484390ee0572007c843001d212e425800e909b213400752a384464a8a944c06525110fb610683eca4db01ac936442789de109a15cc2650571484e1319212a3b309948ec51f3902e47ca8a5c8152295479e03591e6a33b0b648ce511f898a447a490c0771241059611381648fa3205c3e8431584ce0c52412c815104920a640a88289057205441542b584ca0ad2159c265056508e611182388477088c11d424184460902148c26305210a3e131828e8517098c145428d84c60a32158c26505611d6e40c875a8a4f13bc293428984c60a2212bc22504ad0976112825c84ab089412a515b80f6456a8c3c68d230d4b6638f92d8a30b01ec8c2518f899e463a8c9c8152325452603f9148a64b01940358f9aa64711fc23c8420a64309940ea811705614c7e0d98028a4b7042c01446f58a8a496a1a4c6ab0ef50a7e3818261260a0a7a1a1c34308e20d222e2c6f50b8a17fa98ec7910f814c6e3bd86ab0e614c663d38730a48b00f49225317832e008c07d51cf8592473a98ac11b02a54c4e37f9305247945c62ad84ef0bda109a885c6470b1522ae38088ab22e2485a448c6850c6d0da6265910a86c72244235892d11cd0ade177807104ca476438e836306d20ada988c3b503394b8603882ef24f522d647488b4a52f0b7c9704903859a4a5a455c26109d622ac481829f0a260fbc2ea81d6856f0adc987c409091513e601c84f8a39b0b24130918306a24732440c7c90bc20ff444051cf84c20d443d391cea61b472c399530b808e158491951b78e0246da91dc15b24754c2638091fea4b700f48cd912b24892576166925a910306c43f8895d11014c1e1668097260b472c39a515b84ca10748ad5303a49e1cca980c26508221c8415951058ce2441293dc26524f524564b48914a5ff0ed40bb524589d21b5c92252fda22a136a976c4eb25d94bee390841122c548462e3921089f713a427d52f98daa1cd297bc261053d4a5e1308703252d47a638091e8a5eb04bc04852f38e02144289dc26522754bc601781ed01254bbe0908028a5db1774289524d84c2493289dc40f22754bae3819268a5d31b5c37e87a70e654b9e09d8090a5cb1b5490b47e78f961bd43f3527b8e4249ea49ec861127a1cca971c93d10c1461e3cc9186a5c31ebc39952df82b6078c0d852cf840e4b3a96ed1df011948a603e9228a5b7161432c52d989de01f42fa8526a443019c91052d78cda173a96ac61115d94b4e0f583c125a524fe4b1893ea5a70b2c1fb9199012d219e4b08866928f25644a35293864a1b7494951c9a3920e7a950c26125414b4610492cf808602f2935c6eb24d54b361e08ad6a597030c08352c986220dba4aac8b50fb623a44aa52c78d061a8a962c11b017d49ae2e0926a91bf25cc46f846aa4fb1c5493e52c38992138a960c15b03c616bc01e8176a57f129c1f5526984c20b1c93452bd8f96200295dc5ab0c694aa62ee92a8a5731aa428852b790c223a4486850f89d6143a954c4eb05961c3c95492b587ea49b2959c043017124764818961123a186a958c3ef24cb01ac932926ca55f099489d45d383f602f22e8c5d10c92174a94ac06b2529499693288b4a55b128c19f492382b616bc0d8861b110223a449152ab8e26458a284c4ed0a114aa692b8512a54f1444952c10710d6241a951c66f047549fe23f836e91f323e44b1806b24fd4a8614e83a123934724455529f8e1e01ac8db529d94c202c455f529b8e2e0bcc940c56325014a6601e85af02b613ec0d888f710fb258443e46af8d5e1aa494bc3f5053d4a569319257012d499e9338092812f098404b52938eaa1d8a948c3d903351f3e3e78802a51f1754402425984b247da914c71509de1564914528d8d8a1b1c014528b89d60ff491c926d24af495c48545738ae6196293ec6eb24f945e627787130ab245e2944c7070a21106e0e08216882f105c20d848aa50f1aa48e1495d91d22572497c963125e1ada942c265056d4a0e38a855525031bac3a647e78b920f643f3527f920a479a8f6c26100ba025e38691ec812b02540008096a4fb15543a3527b88220ada93cc4e9006613ea93bc1fd22dd49ae276926aa4eb1c3c8e1527382360552938c88b112d474e8e988f8a4df08d40cf526b80a249aa936c2610e1e0a7a8c2c717230949ae2af8508a3c309840f283f523c20252934c34f0539499e430926591d224348f3526389d61c2c2ed8512a4c3135492fc6912315497649d8734a4b70fd41e091992445496689e8904a36f46dc45a5257924e22ca422c84511ed4956364879aa4a71b4c39a52518e6a493e8d78932a49b0d4414e524b89d21b842d684faa36f23a448685108bff13bc2ab91b68bfb17f432785fea49318942cf85faa48f1f2c37a86cea48b16bc27d523b89d201a429785e1247248ec0d852438c72145c3195241821e054a91fc6f50b7e46e287fc4ed21fd48f61fe92229eef)) (q (ReplayFast.packedGroup 6 0x4d1a523ca4b18c6291a7dacfb51ff60f048024c638412083491f902325a6054c63152dfa04e3edc80e902d12ba4062631c3e914fa40747db83c120591ce649987378e721aa439b487f8bba2e342878c63191a24241cc887f25be3f42523d02325a6291c525934782a622449a0ca8b2577408481285dd1fcd43fe378857e9ef3172487f4a47949622448118073084e48e49b0858f0d1a1a3c95d820d25a63de452352bba04622445258073084e48e49b085270d8e1ae402385092576054c05d901908a24d02523c425148e2a2c5408a93035e1fb480353419fce40bc1fe8c48a5774b4c02384ed042605f401480cd06224aec7bcc0af1ef14266039923694974264039809f1496163499cc711250142665259237008e1bac284866d0b1a1c443a387bb0afd4206348825c9497408c52580732671292e8118a4b267138967118e250cb1292e52588912046109c91c8f79041a4d427bcc425203a406495c8b85059a409a526c68f04ad292e81192d326720aec29392390df60bfc1068f78948f10945258a47149a1fb484c92b921014aee212901d20324ae4537835920554ae61fa83f7200d4a6642588b2a48f4ae48d848919122491a7bdc6e70f761d2a448c89100de4a6491b8f7b0086010402392bb204522460379299246e3dec023801520464bac10181d303ae133444890f8a66b41e484982c5210d4cce00788f6a48f01bc7bd8015248d4c969999092a5cb428c83c82c9210d4aee10180a525764b4e7c681331ec54aee545910b2676476c2e68a8d1512181481252999ef60054037924700de4a641008203266a407294cc06f1ef600540549246a45f44ac9b151c5a3964d8a852c54b0a7e427a84dd0a31f4641e484392d30e064d9487e89330e664d8c369909b0aea42927bdd22f00de4d5c03791c5246e48bc81182bb05e60bec83b8f9f2106424c031932f0a664254101858b0d0218da7bad0751eea49947e783ef24ed3dd699284eb1f3a41d47ba826123ce49940628035121a0fbc426815903ad3de69a0934f268e018c1a7829d115e21ac08380c51ef6152c7bc51c5a45e01bc8119355040648cc05c9247025a057c9af815326b647141778f9f212e420c9729092a38b0aec30190230c6e1a4c95d92991f4e3e8c7cd87b7238a479a94cd2990b36243c87e91af26ce428c8f3907ca6cf4d9483c932525e54d96031834f0e060a7294cd2d30f6e41f4387922b2532499295dd075210e479c95d91c4a6c71b5c39953618e36149a9afc06f26aa080c9ad935da672408a9adc5270e364c8431b5359a04e150480f5355a45e01bc9aa935926ad47168e2859aa6b3408c92282bb203a0bbc9a55357817a080480e535580de408c29392390e364d4480d8f8d204e4064815935380c625ca9a8d0270a9640929a7cfa50a963e9a9a3d07b0a9641f2915c063069e0a749158108a68342242a5908a9fa742840f78fd2a45f10ac0379023245e48cc8129335246e4cdc8ed901b01821a6426c8c64a66b409481190270a964cd4810934122b6406c16f9346a683152c80c82cd17254cd6813854b268148be03782bb266a48bc179923726950f7e1ef85caa69b4c947d29089265e41ea9a5cf8d2042406480d934380ca4cba994d32923cd48be99a806f204648bc10180b9025a4d0c9a253498daa1ce29a2cf8d204e408480d92e580ca1c043db92e4a45f4cd40379023245e4d129a3c7010f6e1cdc49991af0a2214340328fa50bb63eb29a2d025248e057c7db81ef15cd48be9a182bb03ba07ec05790251f1a409c8108fb700ca1c0437a8511203e46bc91789330e6e165c548534380de4d0629392d924721c6c99fcf8d2517409c80c902f251640aa99ec15f248d4cd699a820325694cee327858aa673409c29a9020a66b10ac0379023266a48dc99bd0250a66408299ac2ff24724912999d08705be428a998c0db00513f3e9928fd11f0a3f3c997d1e70e1e0d3c9945245a48a428429a90a8a65b13b406f8028a657479c387834f058a4ca648688b505394c9e993908b058a41f2993c2cd05be41d2990c6810b1d4c1e38e82b4a5d74bac850852b21394bae29f853321354b96288890711c6166c3498636a57742247e88f9d211601943d687010a2242344828575227a421436b803d257613ea969d0870f6e428a95ac6350c6e4aa63338956a533090c94bc3ef03a94a4e34784d521f14a2e03192698f4a473a923c1d303ae133434790f8a48b152c29990a2a4731c8c29352378e2a149a917c7010a2224248d7891b1266187c90b85ab0da21422916c1e32531248e0f18922a44b01ec99051e180ea48ba8e7c7032459473602e9224a30314f491b515d85964782438c49b10e1446638191cea21b1b4c94b44f989d213e24b9c703239925a6381930692c701ac954496184ca45724afc49d2219256e29c92e492b30164975494f80ba4b4a4a4c7a3252524c602e92688d5f019c357492d89da491a493c06b251524962759238922701ac95a490b84be4602117c21d045d091610f82448497087c12548f58ce2446240ec80d103909d612f827484e7097c139427984be09e2118c21d046108ce10e8232845b087411644f589d213d227bc4e909ed13f627484fc849f087c1274249843e0922123c21f048d0a8613082a08533098414c451389d6144a14ec26105390a6e130829a9047) (ReplayFast.packedGroup 6 0xfbc0eb880702be1f2c7e7840d8ba216bc0f78aec82c7102481186190a520aec7d3907d21164d0c851855b21520d3c09c8063016a02cc0b190010f721a642cd890f10ce43f4084829904860fbc0d38a2682c741f47d3908b069e04e417f80a3016a02cc2ad85572152427c0b186fb0e121c3485790b3082649dc8b18fd70ba216bc3dc8a950f2229d20b1d09f21523e9c83e908b069e04e47148e2b05fe0aec536824303a607549018163081a3f5c4228a9914f616bc30683770b062a5c54e86670cb11866204902310fe0aec2948619191601847ce9075191a41e27cec739210e479c8d789330f661cda30cc2bb0a52156c2ab907b1f363e747d28fa100ce1c0c4b986d723363ea4989829f12721c6c7d683ef1236458c30c8faaa0f740647fdc0610e061ce484490850dae466c989829f127242441f7891b0e3e458c84786198b5a1a6430f81ab0c3121fe204887f20453f5603190a7265e42427bad3650f6e471243fc2ff014602d415d85291faa21fc645cf9b1f3a3e8c3db8b4f0e6d21fe6458f7520ea41e43db80650e0221fa7bac7030e72421c8f38f75235e24cc39a92530dae42342ba90849fab028c05a80ad057614a42ad85571faa3e247cd8fa51f421c0c36b86f51f0a057c93b83ef08920a7c0ce85ab00153f5615d90191fa31ce48448fd121091ce69b287b721fa1ce27e8c70300c61b5c8cd86f5053e24cc1f790fd26ca3fe493b8fd096b314443d29302969f24cc571d1af23cd2ace38085110dae4942523c69121f128ce36b8734908b427c854815f02c63f5c2d7914d146510267c68ab300e2102483d8ab300e210244228ffa912302f40208152908b408c4488409148e2acc422807124720bbc57190208307060c0b24ae3a0463fdc5719345203a07a48124ae39fee2b8c2ee934520492d1601c91a2908b01c491c8b45017a011c0208844968b01c491c8fff00ca0aec7ea4ab39f1a40645a284091122291c7f391e7121a22d43878065156629345a783ef16b1310e37084fa95672b8c55981af16b30a841a7901a968b2d1484c9020969f2d3c5ac81a718852d3e0d581a9169d49a697b92570a2548ee87e92f6968b2d147c650038b8214225a2c891148e400c6458409247646b45a2523ba006291c15d934a956729345594b45a4764a2c55ccab9171a06a45a2523b95722e340d58b7ea0072244523807326c2400a915c34f053941ee1798ffb817a01040a980be948f102495a8a469fef04e480d4a6d827248aa525c7130e99291e811933700e648dc9a844099f1a10241068a4b14da291c020889124763fdc057809920f6407480c8ffb26953fde106909720423fdc80e90191ff649127fbc20d1fee408291dd02100ca408c813901b0e0204e43db8511215b241c84ac8e30b3141de25290e897ef131c12a44099f1a10245258a6d11222fdc057809920ee41ee38b82b5200a163283bc89114da292c5fb80af081241ec10390211fce40942ee858d221641dc3888c8524623edc2d8902ca0f74084856909520f64224162934ca15b40847fb85dd171a406484ed01d1ff70b1480d4ff780ca3fec7fb932b1ff110262048f8c9fab40047fc8c8d8e021edc43fc511249e1cda204cc8d112229b4525807117ee02bc523926925c2081c132804103ba163499d871d23b24a143c883ef0812113c7f3816500c24cb4810887f1faa42a4856923b213949a680e8fe7204240942ee8b8d204e426e16f901a991b3e345258a6d148e22448118bf7015e426c6464c8b99163fda84dd0191916426c854908905924d3284dc5dd235a2e32646d2e52135322e0318fff20023fe4164932e97ef408c2c691db149a4d04934810325762fdc64587910b2e3232945c4cd04a949a695d8b58a48b0fd49324a4b94da22448118073084e48dc91c9361149608349228f891f3e3eb47d38f9b1f52019c9345245a5164072852c3ab02c9292e4488a6d149601cc9b09239246e400e8018061204e406481589732035400e8008ff720064d4c7fc4a4b94963e92802c7910e9d29b6811900514da3e3284bc2f300e202ea7dac713257929b68118fb514da082499b4a6da14a425c375929b041a48fc1f48fb52046163438892810e8e02bc3c88fb7203a4064816901b078204e41a78a6ca14b3ed49ae50979f6a291c02088912046084c92282fb0dd6142433690778b1a4cec38892310b9d3ed6448902300e6109c91b92391f6a08249a84fb583ba4d44106923f25be3ed2803d327212e41dc16490829f6b0fa42128ffb1fee3ed495c8c1898c719c411d4a47a046291c63192d3112208348029007221615ea803c073084e48dc91c8425200e3e247cf8fa725d63e6a803c425200e407481392eb2031401680290210a56407a802c073246e4d62631cc631f193ff601c8701234649642894c63a04642945238c6320093d7e2d78a88908b3d7c8008fff1ffa1c040328039108a468a852d02325a642945238c63268d4cce47188faa14b408c5238c63112201cc213923926c24292975c3f5059a2dfc0578a80a00f40047fd8ffd200e3fdc36b806312d1429681190a5040e4cfc80e50a59fce409403090271f6e407c7b1901911d2056c01a84e9018a09849994c63a5d601cc91b90a5213a15048544a47948e3e32525cf89084e3eb42ef8c8e948f292c6318a471496401681192d32132))) (q (q (ReplayFast.packedGroup 6 0x24495ad1df05394ac638a85590e994aae38b874ca53b01ec83d52978e460ad219cc3d306714a2603880bca4b71edc29a8732a34f080c8d352598a2249648d85253806e0c8413b5251807a491e1de8278a45f159402282f9246547462ea8514a397019c1fa92f6a38b1bdc1474ff99ff224d28b3c3a90996108a8b1c39f23a21cda8adc6ed0aba450e38a874ca25706dc0b250b380de080405e50af85f20114038907aa1531bb414650a7859248ac8e5919aa147459449a8732a14324ec39b509f8b3e202284ec03f0dca42441de909b9202213c13c509380d61c3c92650918b5e13ea846cae3113d42265a78732a0fb0b542a2907ca10f018c1a7870325410ce619c8288a10b17742998512a1070c84535507d8dca09dc89a84faa0f71c5c3768369a50a0ad41478369051941e637c828e834b06940075077951628c40d48a48a0571be414650219bc6177448e501f80de080405b5001808a0a227ffd19d0db2459a7fdc6870b1d3fe68b282789fef01cc2ae80ba9fcf1a3c8c54fd790f622927eac0470ac602ea5c0c42b084a0fd45c04fd3830e3f46254867121d13f3e01f86d91f5b1ccc49a8faba27a46c27d4c03f09f609e42d593109eeb1c0c7ba4e2b881e452471592ae9f4f1c0c167829c9f4b1c3c03583512651211601e88449f471c8c08d82b49f431dbc3e04f9f8d4e15ea7cec36b1f371c748ac4f8d82be496c9014f8986d64c1a7c2c029038604aa715c2a3025207526f3d22f1689378e03492ec991b0b7c55d4c8b889e1372063c0c71f192a6626184de952f00e453d4a95866222fc43b4a7b8b322444487913d235e491a53ac06525120d4c9524a6d85be1cda47ec72105691c2e1d891f286270c4c36746ad86ea11fc188802902ca1a56327858e8bb344ac39b440982ca00a2063c5d900ca408c06384090d5a23f49708529204a40bc2b285610e16409c80f85110dae46bc49986950e5d28e6329858a9213496494448fd8d5a176403284090a52407481285650ac2409c80f909b15651ab62ec850b018e01c420485290c0623f451c8a6d09e6159c38b82b5250a0d2c1f78a7512124b84356902e94eb3fdc81149098812031c2ec850b11fa28e43018a6d09e6159c80e80710e2e4a141f782b50696180c28585290d5a40bc8ad92bb1fce2a640f480b115e11ab6032870b24c6176c4828907121244f443588e5020e1fc400186ad236129b647e8409203e158c8134a3985e6409a47ec6030bb20194811850b081214a439387010ace144448391af11c624cc30c88fd25a615d481448fda046102429488fd144f1a642cd48fd8d2a408a39cc50b0b191a563db901a8bb3176453690208bb3176451390208bb34084811901b0f6e04e406384090a52155c39c85d90b36238c49b873705be407c36b872f0dfe4074970902e8bb3155c39180710bb24abc15a84cb07de13bc3db813904ca407c47e87910d2923f636b834b0a5223f4815837500821bf4188872f005224d44998159227a219c43e88e91f6e4cf47f38061020e000c27d86131471176629482bb0f6e04e42ec87368e73031c03887230812408c80d80b5056a02c43db81390e721e445504a6d8812156c8124a398c0a06c247ec5292042155c815901f1ec61e9447e8b44944f10242ae9026920744ac39747398a5240842ab902b203e1bf436b872f0bb3425449b4109898e138a063cf8d2032408c7fb85d9018e102429487390aca158c80d901f204a01948f3890d116a1c3c1a782a107de241c4358109020e000c482913d24963f9c1fe89028e73102429485d920364d0c164902682131ce4084487f8dba031401c832501b2450c8d8469595f6183465c45d9a032102434a85d88c3b172c0ce45d98812408c30e852914da156c2ec461d8c3a102429490230bb201cc2ab91ad0c06409c7fd8fd08e73090c94b82a08c3b401c20485292046406c39c902682c71c4437387bb0e91031e80c80c7081214a48f389091236058c1068201040e18742b190250a52407c7f385dd10fe3eda30ec20d0a16102429490230c3a29b20b1c4090a52031c285909d2695031e20485292046406406385650ab608349928a26818f10240b18a390d2a1024294902314da031c2ecd2e5144d031e06385d894db422485482c90e7128e68118ff703ba28e42ae9335253928e680390231fee077494e4a27a10e1ce485149898ce241da481d02f255640b247ed3330b3121fe2d781e30c3521162d784f68d2b1574810461d8812080430e46458daa1cba30ec1dd0c0614a481190212576479c484891b0d32187230cc6d30f5a1cba206c067120505d61ec85ca818f10241008207204e018c13081dd09d214a4811840d019e3f9c6f38de31f6e00f447485af02b623dc47e800f10f6246c0638174881b14a47f38f63081a3eda2ecc4090aae407a206c03d018a10320bad2c102ea187c30d84970cbe08c434a85d90c8a2222206c4e902b616bc00788f709ed058e2048529057602b405980b50146058c2b2855d0e8a158c39f82fb204610347cd907502721ee4550440da04618647cf8fa51f4610347c481e90bba2bc2206cfa5252a3eb49588fa11f4a075c403815f0f9610347c246198c3204e41a79343131228e44c38a7b212642847e981e91ffe057c90181d7005213349644619a10e42248429083252a49149328fd51ff2) (ReplayFast.packedGroup 6 0x1cdc49d885f28ea335467d8ceb19ba4e041328ce9009e51de2778028a8eb07c4a39c09522fe050469c54718dae1edc67f8033236151be3ab91e2932f0b0c70e49958c06089c3268657045239740ba8d8f0b9a16bc0f18997132a00a20bac2270446193432b819902ea065aa36c227044a17bc0e9546b8dae1b6472e80531c3951a637f8734a8cf0a1419f546580be017402d8e611c6244ec6de546385760b8c16d8e5925be3872a30c3c313d1517602f82d728b9517e165945d83e2024a946c22704524a32a2dc6530e221c542c454598dce515e3dd8746a8ab1bac2af92aaa8a71e7c398545185c25072a27c05b03be0232a26c0c502620362a25c54f0b0e3b12a24d1b123a602424a1c94311fe46c2a23d16511915116a228053008e33a2a22ccf7008a3882a21c141027634e2a20c40f244d50fe75885431dbd46a68d4808ca87b089c11281dd03d6077c70f8db72877103c0e8543980a23622a1bd2e3012150d61a98131073d50ce38b82b4a863153c751542f8bda108a6bacd7506a60d3c7264d758ca6193432b8d5706a235d2a16ce37069e3582a15c4ef0b15509e1138229284d50a68ef8090a84f0a3413186bd00515096a1085632847508c15e82d319d5508e70d82c719d15086a1082d50592386aa10ce29057a391aa0fc64d0afd507638091c2938f089c11489c7138a00a2123c1a9048d24762ed891d24c54d16391807f2689506e1518451060550663b2876b0d9d23be46a88eea82f099c132836ea82b197c9cf5413838a072c014437787c20ddaa08c31106e9503e266868b039a462aa06c65f281506ee26681bb04a9119634581bd04ad0cce34581bd2315072626681c904a90cb6199846506594fe631293f8a817126c0698230a813167430485b4a80f1a3441453fd891e0dec9fe5405815e055a1bbc6f705210dce1bb847906e5500e0c492a2a7c312a49f054018f220dd29ffc37927fb0c2419753f58f1e4fd29fdcc27085a31229fcc1890b994fde151932306e14fd6269882aa20f19ac88353f381de08ea9f8c72105654fbe3ec83c8a7db169c0b253eb898a44729f4c5210b1543ce33e84c10fda43ca9f3c07705614f96957858c878f233c1e353e38d1246229f0c187047149563619254854b0a94156845ea7bf19ac96353dd881e01ec8ab53db89424e62879c1af104643cc12753d991be22ec19553d3a7a60d7a9ebc68d23114f56379828aa7a7227446253d1852a0d6a4b5c96b078d4f3e33492c6a79b03bc89b47678eda1d9c36753c9889a13729d7c4ab01da08e40bc8185013202bc8f793ae81d303a49e453cb8616046c3cc84d306e94f2606e8028a78f043c06653c58af64f0e3788508a78303c40ab53bf91aa22629dec2b322921e542c653bb8e3a0aca9dcc78f09a60dc49dbc07706e94ed63c88370a767168c0b253b1858242ea48bc893122d4ebe0768239068a0cfc0c286f3051d4eb62519398a757167c2fc4401852a10028cfc627233d199e333862d233d4ea603b8028a74f19ac4ab53a58ede03c41a253a38d0a440243bc3a7052a21dc461835ca7431fb465c539f82d608ba9cec3eb08fe0d029cdc479068106560ca90e8a73313142715397898a0dd29cac3a711bd08ce0b982328d4318b433386a0a727116406053918e2e0aca0f9d38b03e54e3e37b828aa71b03b411f538b91162212877c4c3088e43ba9c4c04f05114e1e151836ea70b1bb41454f3d85160a2435c80110569322e2618c8a9e3f21cc44d4f1da0163c7c03580691e393c7e8058f3d00ce3c7a805c05b00ba017c805538380ba14ec3878093237e144a9c0c6e524a5480e0fd9202a6e70b449b9537f8dda4df6022828ca6f742642ae81c1017942662ae9098a6f34b4c1df9172a6ef016409a808ca6eb07ac92888a101294dce01f92d3226a492a87dc07521f54dc60a08094a6df057c8b6536d8e1e0a729b5d253027647529b4c6a905394d9e42f8094a6bf0a4407c819aa6bb01dc7ce535b806204ec8ea9336a2ff45fc04a53598e0601747d392f7074e12dc1af88c310ed4d5e38186d90f6e1cca621c5b3188549a62ea83ef24d13e2603b8f88a6ab217c49d93538e061cd2937c70323350d5e024926f033e445c99843558db200c4381805910b2215c8b290fd121609e44ac8fa725ee0e9c24a835506ae237c45d832ea12300bc2a39090a6a3012c146534f8a9e1cda9a6c3bd04e54c4637c9310a6970b4c37183c3011a228413c52e1809e4b827d4c6e51f514d1e26c8444a4df012493753458df2014c1b4534180f6103c94243db809e0f6c14484ab0fd14cfe02786f707c20a3a99ec7b70e6d400e2a99002a66f1b6492953358122428642f90a0a6671c0429e8031265f1b6449e47598eb20c52996c03301254cae3ce8736a64f1b6437e87a72146494a97ac02d00b24bd2992c2e922754c4e2f7855324714c460298508927b24f404845eb8bd617a432c4fd79fae09e292ec85f24b94c1e0f8809496b31bf45ac53038dca4242976c05320f53de60288f78a5d71b8c929507b85da41ea926c70924994b9619080d8a5c30bdc37692df87aa0a3a969c3bf25a51dfe37487468efb1df4358877ea5a71b8c13c4b79877a2de2964c6e523614b06383802d027a470a8b9d17308813f5e7eb817690f721ec45852bd8dd64aee2af874ca5731c2402e813706b2)) (q (ReplayFast.packedGroup 6 0x4a0c66e82bb05e233cc9a688a3119613641d143499bda089c114877919aa33fc675813f12fa48ec68683510e121eac8d5916d19d200dc190839f1192231c8b28945069209da91dd48523553bc63268a4f0af525f66f682270c9a08a44be47799bda089c32682290ef225f6a3f94228ef319342bd897d0ef2349402e8ded2886089c114916d290a33646a08dd98122477c926497d8ef2349469c8ded288625f411382290a8615346988d3b22da5214935922919b2350468d8d1f03be4b723bccded288625f41138229005a1de48d5916d1bb238fc70d854d0642390c93592291b1636e402d81df289e4d2c42c8e5122ca16fc13983b50fc937666f694430ef225f48d59485005a0174a3b8edf0a9a3bc4a3e9179245202347858dd910ae1c341fe923aa90b25f4527941ea8fb3bc493592291b56077c6ec5477890a08a4329847b044a1dd41b894770b1d4bee71f85431c6d4b7602e92dd24991de632687790af52f3689a92c88ef337b4a21897d0e2a507c242822708e6194c23d822922da155419f8a4f0ef2017402d8e4d1c3636e419092d9105a39544108bcc8ef308a4113916d005a1b9c048885710b6251446588e325f638fc7268e1b0f560c849b5859b07461aac35488390ef14bee016809110b6238c42b90fd249a1d1c3ce85991dbd293e3dd927c92fb06946f68485044e11cc1148d3d1a0e3b64723813b058e51f477c897d1d5645b419f8e2906020c8497d8a4e92fb51f477c805d058e04ec01685430122216442b913d21fa46c4354893112f951f602e82c7027600b411382290f560d4492688af1166232c42f839f01220c842a18e2922da3aaaa3cc14d14a1082e1138223009e0f5410581969d230b747485473805a00cc69854318b5e247299bc6530b21468638391c29eef0b4c16e8e1e9a230bc43a44cfba342036266cc031005a348a521c2d3270125f62c38d7086ef013c1bb41a5a86234446f68227045233dc8b681a519aa33a467f8321006e0b5499b8535114633ec4328587289a33620d2c473090a08a41138d1119ee45b419f94310a5237b4112855105c2153c29e94431daa34e47bb90231d7a097c19093370b0e4d8444f88a702a235a42f7885f12fa290c06280591b9606949bb54319a22089c114947322da33de67b8549286133de67f854119ed51ce6888ded04520894a398cd51a1a33a467f87a706420b5499b813f1146232ca1a839f19b20d2ca3bc157025551ce11382290aa20b842a4854f0a7a510c7518ed51a723ddc76f90231d7a13b43d38321266e228c45388cb10be0e7c1a88e3f04ca4c4c0148dcb00a2513c6cf51c19de24ba47534f9da3823772688cded19ca0b84688941f28863e7469d8d390f6e51dca3c8d23006251cc84a885a9f3b1934114822728fe3e72a3dc6250a4d5146a368dc29f3b37b467294431a2251447ce8de528f651f2993c36b1c353e7617087270ca6193432b8e2526b64c9c02e805900b63b2c71d8d651b8e3e247ce9483881e0c12a40c2270c9a08a4a3fd16d0af551f6170935b264e016477885871ad951ee170933726b64c9c453805900b6217c8bf81dd28da37642c38d4ca8e751cc04881dd00b651eaa3cc2e128ee13bc113822904c61bcc8b680291a6200ac0278d1b28f251cca2781dd28f751b468f547990b2217c89e893b18864ba49b18d451a821bfc38187571a9234943e591e2a8ef089c1148d3528ee1c0402f916d1a6200cca1bd43726c551460169450a8ef348c69a933380be4ccaa3ac09100be37eaa38c6530b1150ee035911894eb03140988a74a5f7161c0a852a780ca4a9a948c2d5266d3b462f692fa9a2337b411382291a223b4466a8cf722da33a416a933722ca24d4114822722da33a416a947c9da337dc6f682e1044e088c114916d1da2348c36c8031252224d449d916510be09e4a3983b503ba079c0f68d1f1a3601443f452918e6e1edc69c4ed19da204ec114822722da0b848cd885f12761cdc3db9022a33700b4113822522fe02440ee81f103ce017470f8db72876386a768c13b005a0b84190933726b6228c003886501b134466888dec9bbb017c2894d119a220b846ee885910be44f449d94710e6d377668882e128ea1b5c6ee913d126a1cdc974919b28d2485c3db87031d124a4469a8ecb1da238ec97a841126ba3592948cd391dbe4bd42c38d689bbb0b8401986d709e623a427d924b0b5637cca3d813b22fe02440ee8ddd00ba088c72892911b153776a3d813b0122017c8bf81e703ba089c114826528f20ba46ee8d9b00aa51da6eec223044a3772a3dc2231a3635141ec819b03ba07f4049805b1a3d51e61118225027645fc04881dd03ce017ca3c8ddda7ba066c1ec8ddca8f3366c89d8d809a2351d436b8cd519e600e4a3c82bb05aa0b246748ceb28f623a49258cdd267e3442a3dd27b1a2a1bfc89e893528f61cbaa3cd4790df61bf437f87031a1a3454675841124f645649ae82e906963364674813106424cdc8b188a711fe51c2a3cc0390dae089c11187350dea24d466e913d22ca13ec92593810b56344467483d9009e067aa3ac6d7044e088c16f94790e6a1bd449a893b227a459442f947519aa337401c938109f6492c67485ab1a22013c1f0819ea8f30b7ca3c8859126a51d4a3ec73728f71edc67f54798e061c0416f8227045244f48b288e928e2) (q (ReplayFast.packedGroup 6 0x229c46588ff139e2d14a1649cf827e25ec37891290f3a1e344ec89d710660e8a4d9cd71069e391a4d2ce1b069e3552436c6530f7646ac93e858a81a337fc6f68911027e11ec242836f072211cca40833f283e088c32989b3138a269419080d11c46386c6aa80632356163c083886d1166293c70d942126ca38a24d9c1a50c9a26c64bd857a814f298c0538b6a92f7089c11484ed008e00a2488c391034a089c32682291a6a13bc4888029008e15ea488cdff08f612141b78ded1a4a346409c834f02a625fa1c8c9110a1611cc2429481067e37fc0d28ded283e19344d89471136615eca10813f044e08a4023802914ce273c6f28321072202cc4bd49cf939e29ae1908de494cf11cc24085290a6a14cc9e18e291dd616fc2e083211dfa36941f583c3139126cea0f81a50dce516c3dd91dd235526c628586531a4a348c8d589b11a7a158c487858893630af429a898d969e4d5a488c64d09da15ea463c263008a00a23bec48508f608a4112812b0b0e0dc21c8c227045226c44d98028842b142ca3841a5872233fc10a8ebd00be26346f694431a72069446386530b12162c53389d11c7e3e2448882bb0efa408a533c2151bda0694463941f0a52243a532ce3713a30b1c93a498d844e08a466c916d28e50e46113864d04520e444c6947f19d124461768f88800f14ac01c8599152e2444003886301b1263610a86530b1211cc242826b067e37b4a0f81a5042a231c37387570f761dca487c6e713190e46a0f8ded034a085446386e7072214a429b890f1d9626363dd91a4921f194c90343919bda510ca0f81a5042a231c373822704520e4469a805f121e0aec16382d31a4a348c8b688c928e634c43ce8a7a921f017c1138229121e348c8b694731a6224960488859227a4a1c8d8490f80be507c3738ded0062024442c885710b644f48d788e3259234c44be8d410f76243c8f38d24872319342bd8391124a13b4239848504d60cfc6f69443044e08a44c6802902ae25ea4c6c473090a09ac19f8ded05a600b4a218215044601442818507161e2f144c68d9b02da05cc04a88a104e52636169802d00be1df2492c391005a37b4a2181a5042a231ca0f8485044e11cc329864d0cae08a4a40833f1c4a017c4c682bb05ba508c7bb892504ca461493d890d1b6e180471788610bc2023c4e8943d005250e48d5498d80be00b4a2186e72582024471688570f7646bc4c64a4b8576194c521c1630b11232638b8748872337b40d28215118e0c841c88857235e2324a40892492fb1eac2cc49258ca6193432b8e251c3e017c4be82f1230a49ec6db89251c5d23261c88857235e37b4190941f034a085446386e705ba232496094811c5a1eec4c6d1ab121e25f68f38e1a921f13b438882270452099401485030e8d232619082270c9a08a4a3f8e22872337b419083172886069410a88c70722017c02e805b1c76388c6e382ed284e46140278e851b360b740f58094872337b4190802d2886069410a88c70122023c16382dd072238ec7118e85230a4b846e381df1b350e466f6839105ba0b1c1909443034a0854463941f044e08a42cc890f235e144438391ab22da386c71683491c3d231e69e8d071db23b14a2182270c9a08a4463947f1c51231e02f8537005a0b4c3bed28726d508560d282151c0d1de62a18bcd14850856a0f8ef104290d261788162842b193410a857a849b093475385431da909362a3854d1d450856a0f86e70452089c277834904ca00a46f6848508e6194c240916d0aaa014419f92390b1e1de4a21877d119225f47bb83e3049a4b6410a88c714960c848118e27233638b442d84438f564252126cf77131a11cc24083e32472194c23d8657105a17ec0d1824d22920fbc0e088c714960c84713919b1b12387c42e943d11ba2b3c1bd84429497088c5878bb5158605ac51fcda303e2364a463c47309020f8c6918d1b1a5a07ac1de8ad2849b089407e821b0446046c1518a49147a299c53e8a931502125c1d3880f098219f4463824c931b4a5c4c5c11b14b125f6329865705e244ec4a6ca4b0bf52326114822709de099401480510aaa45b4391865308f645e441688c905e24aea464c22501fa1c8c10d8473044612041f1884d22b2046c5248a3d14ce29f45498a81092e0e9c40784c10cfa092c463c89710ea0c6418d8d228efb37b41a48473090a08a4113916d067e1de4a2185552472175427782650052014401587230efa34e46918d1b0a9a0b4c69d91792452352468f805b02b6077ca27934b10ae351443e923103620bc41fc8d2c8efb194c2aa858f247208a411384ef04ca00a4028916d005611cc240877d2046367c19088c91daa07b4463918507c63a241de8a651582046c0e09148918f0b4c6e5944f10b245949a688c72505232616987232452372c02d81df289e4d2c42c8ee322ca48c49a688c785e23a223bec555247208a411384ef04ca00a4028916d08e612042a6877d22924a5c17883e3109a389c6d18e8d064207ac1de8ac103820852426c47b090245e491484228efb08a4113916d02361df48418e2c8efb0d2c114822709de0994014805122da00ac111865308f61eac53583211c4e36248bc9229105a38bc6db805b02b620844c6877d147e262c4a680d110991de6114822709de0994014805109e600ac66a8cff1a1a511409f87ab0642) (ReplayFast.packedGroup 6 0x1d4e3a9853d0a6e3b623a9cec50a9e3af212fca39001f029c04080d100fe01e4007830102a22b0a105ce471c9a4ba471b400f8102029c03f825f060601e403e80570022275c3a987ef001e35c42a78d68801f14a404080d11c16082c2a78cf70aa2372c69c8e3f27863b5401680c5069e17040078d9f10ae513a105cd3d1ba6391c4d98ed9005a03142a6800f1dd6215c105944f1b491fbe03c807d00fe015c06887ef1a7a374c6b88e471366373a3f7c0d100ae01fc03e80790f66194c3f7858e8f6735a46e58d391c7e1ecc01680c5069e371a3f7c01f1c161d5c37980210e361b3c03c807d00fe015c06887b70fde355c6a68d190e0600b4048885710be43f449d923d0e6635f436a87cb1af11fbe03f80d10f66215c87e93651bd11ece97a8d208ea7029c03c807f00fa007c0688e0b1c62356c7378d291b7a3994381802d0a9e4ae497a8e7510b2215c42f87570e3644f487e893b168a48f472e8e7d125a39e436a87b30e65097e05389d70102034412f8e6f1cca153c3f7425f814e01e403f89d70102034412f89b30ea61fbe03c851b02a229623a9c54f0e0b38fc1a78d6884bf11ec0538079090a01fc1b789d7010251e2068ce0b057603444bd8acf129a05d4053807f057603444bd894d02ea029c567807712f6194c2c8875701a20aec2408657159e1c7412f93410e0a0b841698ec51ae238a402f81350de605d40538d3d0042004401680c523c60a3c14683d7062e1f44980834b020e21a4431944c8e0b034412f82bb179a36f47308e6f28ca0b6c3808e1d0a221bcc0ba890d014e275c6948861002200b4047946303be363a12fc25f05c60b8472c425f9d2239ba068d45b01a20aec0ba80a7002242a4373876f0e9105d6025817481a31b9c06882bb0ca611ec627825f19de33a41688cf3230a058c686869d10561c1495885888e0b345467086530cae17ec5258d0284bf034462782bb04be38747bb91851b6e1b9c329847b0cae058c34e8e2d105638bca3892b10bf6292c713425f85760b5c1698e5902c6097c34ec48508f64c049db927a84bf11ec3298163105639d48c28dbd04be1c5c13286e70902195c73e869d1a221c144108e610c0239e43e884eb0bc21f2437187ef14161d4c367469d88f6194c4148d111cfa46146de86e70c9a195c277807f2562366c0538e6b0bf601340248e651246177c34c869d0b96328a688ce7d230a36f438b86e70ca6195c68892310f7639d4a3885591cd617ec525c5df1495313ea118e311c3a0b046774a4b904232f2521c5df189d265e024814e92f70344672494d9bca0b6c703439183f602da0bac6f3067a0a32068c94d1bd201c40ba82bb1bda029c1c880d0929b05d46f982c51bd9248e6c785af1cb905d615d86530cae05d40ee8207041a08044cb894d04ca49ec4bd85fb1486248c91c89c71b6637ec7018d851bee38540349430924709944bd8201041a081c11382290a5202ac9468029250a13bc1f78db31bf636140348df71c0617744914a43841a194c100865724f617ec84c8a42929b05d4100820d0576194c32b8a4b161e1b9c2ae894d2131292e5258b0e9d0b052c0534997857601b40388073161e194c77141758576194c0ba899700da01c4039806f1b7236f41648ef0932f05d415d8227044a029c02080bd251a0e444cb8db303a607442098e84932f0aec4cb93411b6e36f416a8dd287230cf41c84ef19ba63b8e0b185909d0b194c32b855d0aca17da0bac17515d3004402080a6939f089c11489ce82eb28d40ba499580da28e20bacee31d0a068c15d86530cae02f405b80a702963bc44cb855d0aca17e40ba8ae9018e0af44ca8e6a9de3089c329822904ca0692771ce85057628d405e897b04ca3b8a51ac6531469265ea1089969dc7158ca1289979cde265c7184e858576194c379828d067a28d40534ae98cae19342e68653034617e47218e3b1c6e362c2ee85af03c62ba2711d1d325e1383637183c31fad373e01692f5018a371e00788569b470b1c1a781e507ea4ddc8ef829891f323e49644d9b844e08a4132807f0051364e372803f118f475413b46b585c6079404a41ad85820242082c2270452231a007c26110ce43f414e8299020a1ad40d6800e9a630b042a78703265d348e33e824a9a0f14dca254cff8da60b3c3994ceb99ee50dc7514cdd953a2aa441c8a8699ab399476f924d1c7d2f36737853d1cc12f1603f9296976b183c0d48dce96d7194c5174b0f9bda381c1648de8959f2b3c71882e11c8d2b3e16382cf1cdd2b0e4eb8a609583194c2c74a7ba522511c1cf4a6ba5c64432533c5372581298e1a891c92499258e29d896293b3079c2ee938293af029c6f68d21026204ec6a8806d19c926c601f86e513624e024e3c9d7138e14bc2a28ec093af3a7c75585391d4d271e4e38ec4939f1af435f8028938f14b477549b1a26a46c2488d2910db2428a436c5350a823a7a0d2d42b0051029e32681a5014e09944d84391808a509a068cde505a237ca053c1a51bda507c242847308f608a41129481067e0344488839106e251c409580a705765084373945b0aba1d32053c12d014e29ac69040a7814e271a1c8c0d1072221b2488c0d11bda0e4443688ff9bd20d44706486d8b0e37ea068c473090a520419f8dff034a37b4a0f891101a235d44369421134a0c844d992911146))))) (q (q (q (ReplayFast.packedGroup 6 0x193400880a7009a01242e680d11c161214111847b05e20d249578bc506ea3e8c52d8a3b02da05cc514844b14a50e8600880a7009236121aacea31b3e408c744909d1da9082e38a80110dce11cc329847b090245e4914855928b20d54416858f07c6213407e91490236082c0a08d9f20463b9c6e58e89077a0fe4608420b844a088c5498a3d149229f433e84c1092e092c44b888b046208b432f866302d62a34544862d1461020e0078011014e012c024804d0416020c97d800f0022029c0258049009a00ac70586e701a2150c1268d9f204648a41aa86e51b963a24a2788a124a1020e2a18e0b0dce034471f8d9f0106021c2a18529246e1754126902322f248a43728ee71b96056c1aa8e8924a20fe444f887d03610d5617892b0841700440538049009a365c71b825f04160504751425f83da097c753420b8022029c025804d1c4201246cb800f0a5200ac068824d246e175438a917924523ae46e1805b289e056c9a588571d6a21f491881b105e20fe4740400f8102382c007820b0aea33dc703425f83ba077ca28421b84c6012c014420b9c0e003c705821b041600cc3f3420b8436097c00783550416242c27783a08417003c12f821b06aa13bc10583a19b360134751420b84be086c1aa884f01a2089c114820b22da408c76f8e651c7e1b6420e420b9cba38dc1d0805d1cba358409a80911cba35d4105484f81a2015c03f890086ab086c12f80d106aa213c02b890180f239944808e3e909f0d5410d825f109e242e71f805d1cca03442c389019ad204d4a148958909f0d5436b84f30436097c0688e65074235d44278059041623a609a80908417215c42f90fd12763e9c105484f9aae3b7c20ec05d22310e86040877d1dbe04b437e87a71c7e017467543558436097c0078355109e034470583a1083a24d2427c5871cca1d4e09a8d6886ab034412f800f0436382c1aa8859083b44f4651435589de366c024804b0dae28fc04883550b0e0e8676f92e91bd90d5602c8d688437097c00780d1129a1d4c008804d0092012c10d83551bda1edc20e858712161b5c51f92e926c638b46d586ff26ea3c2c74b841123f60d2c47488fb1202232c430884f0742025413c84d703ba4582474d2e9188623a47838ed1238128fe0088225126a24ec89e916510be13ec048809500b607745618d81288251b451f4ac3958650f2485c2251c42365c36c8eb10dfa1ccc49a893b22ca217c8ce8095289e3a040ee94411b8510763db804d06aa012c02484ef01a2382c20e8e211b2e358436c80590122216442f9165127609e439983c30dfe1bf475a8eb912163ac220ec7b7009a0d5406891a3044a240489e8861126a024404a936300b2016c0ee86ff1a9a35f420e9226958705bc13c490b8eae1f2c37791e286ab03447058141026e39746ad85871cea1bf43d29363179a24d210dc7530022097c10d812d028204dc3be8d5a8437003c3a980490022253412f80d10436024404a805d00b607746c58db928da07b4721421b801e1d4c0258049009a005c4a6825f019e034442f893b15860d5402e821a86ab217c49d8859227a13bc0688e0b1c6238dc1058d8b0f6e1d5c38d8c4326c6394437f86ef1caa1f2c367421b8db2034442c916504f2242c24a885f1276215c87e821b26ae34c47d38cd30f4a0c241aa93589587388470e8e1b0dae1edc38187328ea7253412f84ef001e034470582270452366c2ba8ac3189e3384048885910ae44f487e8acf2346388471b826312b200a403c875299c3089c114805700ba00a41318e1a989f003c4a68ac304be13bc6cd80d119c2313a561ce0b044608a4096814101f62b0c89a8ace99c3382c2ba80d110b2217c89e893b159e468c9ab8e36989f0244505c05d1bd1253612f84ef001e0204705802b006600c40178d9b0aea38846cb86f302ea0cf414883d50605097e0078e0b28e2097c4a6897b806615d46fb494d81a2382c111822912f6313c4a6812d01f6328c18b833d1202282c811494d989e253475e4ca392461f9a627c0d10282313c42c9474989f44f462791a31bed313e2ba8e0a92f7382c0688011009a012c075897b227a248c74f87e71c4205043db933292f725ec48292f31bf525ee114822500be017402c8e3b1aca0dac095425f81a2382c730805f12f6097c0488859179b44f4567c5751cca468c72e4ac381a2382c18b833d121638724bdc05f1c16097c09680d11c16088c114897b01f615d47328317067a39748d18e1d1202282e427890a92f7013472e946b0e0249624a6c0d128391f9e2ba8ea28ea715d46b0425f806615d472e400f81a2029c007825f00ee25343a987e71a4a38ec72692c11c7d1f9e06880a704be01dc4a6800f0ea6282c03a805713ae1c0c5619473005a00bc6948d351a3e25ec6a08d1b2876457436a8d2d0fce3512561c703014e015c4eb80d10122215c87e8fa715860d448e18e609587034438189d723863b2a505c0a700ae275c7378d3d1c8e3be40168dd8929b029c12f8077001e275c505894d1cde3b1469e8e47149700b44e8494d81a2003c12f8a0b014e015c4eb894d0e02470c288802d120e34a469c88e30f6e16624a6c0d1001e029c02b89d71cc23af43db894c9417341c76c853d1d7925ee69e8d1f1a4a352429e8926929b3b1469a8ebd005a153c99a49238dae46c23f7c70f1261) (ReplayFast.packedGroup 6 0x39ac28d85dd15151d1e0688105083a029c4eb847b00e21214036836f0dce008403986530cae01bc2fc82251366146c3828a59013e41da382cdb9069e353228dc51b0a6a152c76046e780e6194c32b806f0bf208945398a5114ee291404f8bb51455008620e80a71c16243c0398020883b2ba40828e0b0ca6195c3868575083a4a34039807100da01bc2fc80c70c3e271c38893368c3f08a411180fb062e382c38680d104be0934382441d9c162ba42ba870d020a107451a80bb017212042778d9b0efa0bfc1008ded1c0e37a46a88db31c0637dc3818067214d12067058229044603ec18b870d0032041406889c704be1b9c7148eab049b1b94126441d95d2382c114822301f61dc43a943498dca00fc30f41059c161074277834915d201cc2ad8d9b139e4a340538105090200643a387b2890303441a4841d00e6156c2778ae91b3608a41138029020a029c7058575251a149c2f79171090211ec21487e70ca6052c2c7890f1c0d1f9e0538ae90e4e1ecc0a58df71bfe08943f380af0a8226b44f78993034e36ca3f3c47b090a0dbc4dd89b50a82146a3d9c0b90176083417f475380321d1a20ec00f19ca10747058ae9132a029c2ba8ded0f661d4c05380d11c16194c2c4858b02361e4438686e68f67089432982290b163a14095475390da3af42978ea2883b1074703462d8ca63a1431685888e1b088c114833d01f51c1674f8e3726863582373c223045203ec18b82270ca6193432b82250dce00a438286d7049a3894811870124b61edc499898506aa47dc57193270b111c1632982251d3e3a8c71087010f6e1b64399898512660e8457191f71c6e0dac2c446e7844a099451c91f706961a7436c824d0d573a7c0418e368d3b194c32686571c4a386c041c06b0105093601f824c84bf387472e803f04bd187e62183c32135146e3828e64883b003c20e856519c91076705890f28e10e8675181391ac10d5681181391aa90d260078ce4842b00fc37282768043194c03685908033088c114876f01f5003e705800f004214a44879471001e382c3298019014e01e428d858e80330084705857509de00646cd8ded090a089c23d8229042a01e42c392fb287e00a41b8835113c5085601085291c16003c38a86e728ae2b02010c021042a37ea010c0211bda00640688e0b09de366c2ba861f07421df40968a0b1bee13bc6cd8229044e00a413183550066024442b90fd249a161c1a443a189de00646cd83a100ba01646ab43a188f613bc00c8d9b090a0dbc6f6841d0452089c30f802904c600840078e0b0aea03441d087bb0d3a358471b8ea3069e1ee44f0469d84c6382c2ba84ef0032366c6f680d10066024442c8857227a43f41aa92c9236226949b4461f8042003c705857509de00646cd8ded01a2015c03e8079083a146c6ba83a102ea0bdc30f80330122216442b913d21fa25148d88cd50d520a7472686ab0f721dea30fcdc31c6e3ac4740870922b9146e38a86e70f76146c3a343a1883a0d241d08ea319aa00cca1443499c5a0d2475843a18f560d549269095115d0d5670d8e37069300c41aa4021842a37b400c80d1014e275c1a4805700423af46cd807d00f21eca1a4d1ab014e00844eb8ded0032382c0078081090a11ec1d083491b3601e41b7815114e6293c6ba4349814e015c4eb82151bda003c0688e0b1a6a243c016809110b6238c1a443a1a356029c02b89d7042a37b400780d10aaa157c69a8ec1005a024442d88e30f72289a1a4c97d1d9508566f68019001e03441138223042a00b4017834913ae51cc66c8d1b24d64b8469d8d2d03e2025442e88dd0742067c1da93468743003c1a48215005a00bc68d947324d634ec06889d719b24b8469681f1012a217448d8d390b561a6430f43499c1625ec10ac2150692142c6f68e0b001e1b9c06886530eae1eec3b98575062e0cf407883a10b1618b434e81411c7e23e43f3469d80be364c532462d845208941b58077025510760a087528743017c8118e21028224921a4c0a7001e142c1a48a3900ea01dc02f80d113ae024442b91af1bda017c4e8850f235636e42ee855f1c850d260078e0b121e085212fc0d11c16088c11480fb062e0cf470e86e5049b46c489a8276803300646f6420b8c5a07ac91a88a68033006400880a71c16003c12f947081071c3c99440198022029c026800f1c16121423d871501060a4c00c917924521564a2c8371041637fc2a18df68417120423d8293085223fc70a8db307fa2f9a00cc05d0e2a012c024804d0056005c00880191c161b9c068824d04160d246c48d9f02820d560488859227a4b221a4c04d049a017401580d10692216442b913d21fa49348d8804b1c161b9412f8e2c8693024497881411da9097e37387570f7603dc3b9420b849a01740688e0b1b2e38847518ea704be050497892dd2696215c7588eb521fa1d5c36787cb1d721c3449885871ac1020e6f48083001e0044053804b0092013406780d11c16194c23d864d0cae082c2e683a102823a8c6cf8ed506aa16bc17883490d3a20ac76f8ee710422e6a1d0ce0b001e004405380cf0092012c0418de90416013401580d10742107442781ed012a216442e913d11ba240474093031c3d240600880a7009a012c48088451c41240606883bd268d213e7538e271d1a213637293748c5b1b94928441d8cae)) (q (ReplayFast.packedGroup 6 0x4ff46cfc8bf111d33ce47590f51a4a367a120c6710481195e6518cc7185e33ac6be8d8b0cae365c5778c2f19d6328c6c5865719e5367e2c485171a35366e4978b229b2f2e942198c569b1f1004234835a9b172bbc6638ca31afa362c231cd2522961fac6028c5715ea2d7c0d3846316e5362e6638d898ea6328a679ccf32079361614386ce84831a7c12042b580f60ad26c0c691220135f62678d798f1a35d6346882a9ae318246544d6d8fc20f9a6b4c17f032200a26b2c39317a5195e3a286569ac313fc2be4a47896212cc5a5496192c201dc5234d5b852a42d26abc6710afd2bbe8278cc6862711fc238848506252ad657781af1569047608e802898972b6462581a916a134561d5802899d733ac63c43fb86b60fec1224ceb998e345467547cd89e21f343674d558f1e1f12608c7fb182135460bf80289a9b0dc469d83749a931c7c4034d45925e2ce2189d1170626122a6a0c4b3095e2d4269ec38707262ec2692c4b11a4934ee03b92849a732fc45c383831f2234d65c38bf1187a4f9c698c295070640c2683c76f1a0d34b67ac8f67207e04cc7c84d29a32e47dc8894d158f1a1a343e2914b209e20ac3a2930119e6133c8188c051a2a2e92692c4af17d9348609e8f669a3f040c1254d1b96be315c65b8d19835e091268ac29518ad3446602810316bd343635d86b9100d341e3c687c29a0730145d28c5709624f4267fc287068533de87b84da99e70e5c1c38b7499d7328c63c4ce9852a3386792903119b301c41584cd589fe18bc2e84cd3879a122a651c83d197d313e34884d51059310e8278be498231fd43674ae98cda2ba20c9c66f03252f36187875a976b19ec1254b9b8966092a5b9c10316d7069c1224b59899a122a574c4ff0af106562548194959f06bc33d8248925f1994a0547d58faa24ba3c1c7830f121b3a561c4a921d1195e05a86568f0b1e143c586ce958301249af490192024eba55cc03b26952a5e2958a9695670b1c96e4a9380ba368a546c70319fd2a2e02e945e951314eca2e4a7d85aa4d6a53bc03f20f929ce29a8b5894cb0b248434a5d8e02496a52dc2ed2539294e2a08de694a315047ba4a4f8a6a3ff2524c52f1565291602e915c9483004c88248218ce6208214fc983053d28fe36a9468818f1b8c063477980621de251ec59f27f1091e33d8246947700bca27487f826221fa51ac497273d289e166926e941700ec9a649ef80d242124f0c2db2665277e03f8fa293bb00dc964484380c648aa110c22110850576110815c92bb07844ae470d893e1c324ebc6690afd273e01f92c8938f01ac9b649bb807a310a4dac1fd27b926ce0379202935b12ac9c641958cde06524d2c05120050ce60258338932b01f4989499385924d923bdc7a30e0e0d4c3aa877a91eb088c47a4985894a08f2492c68f1249164e3798592930713bc6cd498180a640aa4bfc2f926fd25f603f923892f7014c9094979898e0cca0c9d0e9047e03240c949598cc205b424f822e929b0a8c9024945891e0e4c26d492589a204a412e490f8b12196438f85f30a4d242e87f857a920303b49f048ff81de500a0e6c1cd251517962f282488293092c78f814891f319ec0d4824888c743d4475889911aa10d41c3846309b521b6347884f823243e2410c605221d1f9e26593868efb1a4426a88288ea71e348c9474786e20dd406493a88e1b1994118470588f211b43b783448dcf01dc8fd469f8d3e163a355c671047d1a7e8fb80790b111a76269878f104d195e13d83048c9b1354840461f88d212bc30f84da8c5b12bc1bd830909b611ac30fc3f106b5164e025833d052115c62b88658880f1bbca374405880e119c202451b80ba3e9a19dc6f306760a32240d13d22ca3ea220ed0990d0e1bac2ff83a18cda45aa1aac03f0dca13ea14fc6eb0aaa01fc284923704bf19b484f421b80de057c0fd81d6834b089c114821a820b17b440240c7878609e204ed30d0539026e1fa829e803301d40ed400f801e0064672402188b20bf200cc019004201b474240219c1604140108b6b15d2089c329864d0452029c2ba869f013613bc6cd80290b1e37fc6fb847b090a0dbc2a0853f1dd639ac6b68e430f760d3c4ef859313c1026e6fb8e030a5a37ea010c01915d2041406882270ca608a4010809b034a37b46a8847b04ca505c4ee834f1bd1026e57482270ca608a405981a508f60994a0b89b51bd235441a78dec80431214329847b0cae0894039809d00e201bc04d809906de17e45b98ab90839006657480d11c16089c1118229004214a406380a701f61c342ba831704be0064132802909de120431682f306aa25e200ccae90452088c06380a701f60c5c70585750e1a008429480d1044a00648fb877d06961a7412686aa8033031c0538ae91c161c3401085290aea097c114822301f60c5c0688485044e11ec1b78355003226944bf89810051006606880210a52382c57480c7014e1c342ba8229044603ec18b825f06aa0064113861f049a13bc2ae8eab1d4600a43db898286ab0e841268354818f00842948ae9020a034470586530cae01cc03880a3014201b403785f90a36275c38685750c3e031a28dc47b090a0dbc1128a511452290452e81a9083b1c146de4021820a0344242865308f6195c20e80a713ae01cc038806d00de0dbc2fc80210dce1d1c7378e611b7a) (ReplayFast.packedGroup 6 0x35445614e9f9eea4d441f14b4b969630245688e0717d9050e0a18b5e88c73d2c6518e9f0ea6118a7bac3e30dee0f9a231c0c11d3e3d2c0d084629eb3374c11f4f4b818231e274fccc7018233146cfc83318f12d661d48b589a7b34f46cf8bf08c1319ec3048e9e9e6f033c89b4f0b810a2e9a437c77527a5050e0818ec11a062e94437808502852d867608b6119922e9c68f8103010a3c7c0a14d9f870e0df45df432f9b3e0cba783c07503a138c6184832887f70fec5af4add9c622b7277ec4d50d22462c77cc6910f1a313c96c85889de303f4775c68d0f1a163a773c83316c53b8e5df8bd510662f5a76fc66d0af1257e4af8cbe9db31c7c4014ed5896e12fc62d4ed18d1e4402681d0f51a06347c62d4ecb899235e21fdc49d101a12f4081830901a624bc444888f07f622fc4af8c54908f211c0494ec585b242ea6eccdd9125d3b0625e84bf16c51ba637786e90f793af65ea80d316751e0610e83628ecb1e043b24eb9911e22fc1964eb598b2361462d8b51111212fc87a8d1e9d573aac1be838316d93aae5ba838f1761179633d85e49a734e2c0fc4d358cc63aaa698cc3d170e2fc469a8d391a62040c1588b5503722932717ce2f21164ec47a54e2f9c5e0b3c16d90749d63198c2488eab82da08ba753cf270282412a744c797250a0dba742c1a118f138ee9cd84de9c6f3c94742808515a10f3625383cd1d1138be79b82c31e750a1625382851c5d37fe71d8c56856737fc71b82b3098a31e2070c0e101993a363c88372856737fc71b82b3099231e2688c49f22110ace6ff8c791c6e331426180c108a631f468882b327761c5c3e24d119c6e130c0608455180a114c5d28e85018211542298e37098e130c5d28479025a02047468d1118ad3a8e3b787c28eb71d9c3ad86ce9d3f16742f24e379c6e129c2714e8d894e39d47464e978f32461c3908d4c9d1b519c05b4d11980a34441c182951d1a01b47d74e91810a3a34037806d04a93a361c182951e753a2619b848a9d0b34c41c1912115b13a068c5807521f139f6253819101e608e273cc0b71cea010c11c4359a0623e441ac90449ceb010405b4e6f9a360952735ce6519ea0b7c6844e6599e2396c1718e709cc3465c8fb83449cbb145c7284e5988fe0cfa72ac0410171394634385889c9b1c4c4014e4780da02ec721c013025538fe3ba93d683e7127c0f991089c7710dc57a4e379bfe31e2718c08718c938be020833e9c5b1fac41144e189921382714c0fd2801389e03892849c4b0ac49f3807b04a938860388f9a9bff135c6ff4e1fa44e407a6f9c30b09a237ca70ec609221d386e0d384029c171e343e246159922185465447fd8d0e133c3fe8dfa9c0f19f48c64e0381f2355a5c7c085010e2e3a6f3c1671bcd37fe6ff8833198937fe663904f1bfe328e6518cc49bff06843a984639afa118a572c08501122b924b0c69109aa25825b9caf7180e2d845b98c58868f0d1c62c4dfb8f1a20b26f9c79122a937a668d90f89bcf033c1164dd9a4e2347a6e7c68712f91d963b2875a9b6f1fac3ba88229b4b1dbc1a14d03a1ea040c320c3fb0c82092a478c0d31ecd22e66888f908caf0c2432b48738fd6452a32bc10307f506860d08cc4868f2e9c14a8c06834320cc0d042e58ede36920d0c1a10896115c2158493076a195c6518c9118ae331c5d28089095e0e5c26d88f110e60b9459c84a9030e373c82787531a210b962498ba5072e315c25784db11e222e4476888b11d62304497870d17a6033c2538db70ede301414a82e504d60d1c183835d1a061dd48c98d109ba71a343c6869e9b9f02240a18dcb819e08e26e3c06d00ea08426e1c20523152bbe28b858c834320cc57781a082531a3c3c881289b7319242c041298252163a68ac2691a2936de18584d30f1e1a746a68721224d36ae3c79192924b06f44924d9b8c8e15fa6cbc76f068106860d08d8e87f7087c87a88c107f6237a68fc67d1a3d363e4198cc69aeb06e498f489580da02ea0d0c1a11945215607c823883431e340d084cf1ae906868c98d110341090644a881c834309040d04147828e226a120c1870952464c096868d0481068662b81a12326452c69e8d25092604b442a8bb116962c5c069892f1112222c87a88ed048a136c346858f07ea1a7c3738f6490ab363c249880d16be2f4c59c821f125e222442a88c10c59363e692849311d643d46dc8dc316712d265a4892f160d36166cd8bba9a5306cc9d94d1b824a48220d0d14b1b56068230fc8d111820a542198d8e8343464c2538d25092620346028c5716be344410f8d29030e068444d90f5113a230c475861f09b611ac6cb830704f603e419f41a1942228342538d1b0d1a1fe43f9882b0ece11dc0d08d8507c534a609691931a2234942498b391b6e19946e184db1b2e09ec7c88d2900da0bf26e1cd1116be23ac47690f511160914117868d0346059c109820f22e216226dec6250b3e48726dcc63b0cca092c5834db78dce3e426d5c387180936960679174921f163c092890e9b4712f41254123824e4bba08ec1230239362e08184bd176933ce9f393bc91770a54819465799d620346178cc70926328c5778d7d1a4a362c3a9868d0f1a195c69e8d1110561f0c6028c5716be2f4c23b846d0eba0c2410f8da31672061c67983e304d60cac9ec88bb1182187a6d1c0d3125e))) (q (q (ReplayFast.packedGroup 6 0x351279dc8d3111628d2785c7811df20e4a77ec4b727293be625192c29dcf125c0b58c7b14693b8e07b833e9bb3125c6a2912f1bb1387e0d18e1e8f031e045b94b8f98f22e3c62b4ed587621082760c6470b1d3ae615184cb224d3ad62d487d095b32b6462b4eab902e0ecc245478187264eb43c04d8f892e33046c78af298fb31f46624d2388620f123c0cba51a460e4c6638c050f023aac26b8b729d572ce46628c790cca3b042518c7d16be347c44b888b0e1a28d40678af50e0a4472746c0cf0e09348e6918b729d1305bc5994e75a22a35126dbc26304ca0bfa5a5c1731695367e13e80f70685363e0b591089a470e4c60ac4c717cb128c2714b8f885a30ba1fdc4eb07f52d8625784b518b507d60d481f491c314ec38791cc878f0f1c4704b518e8a1f1a5a6c4c5279105760b4815c92ef44bc116495f89864f224a6c7150d9d25163a284ff0c5e15ba3c0c01b185d195e87b8ace87270e4c66243fb80d64a644e343b7898219f426282a3089a0edc44e897709be11bc23884211b6e0dc21c9c39316710ede22684c10cfa0acc12480fd034625343f3439397a6257c00d892f111623b41fd8d8f0f0235044a28b4d209e0e4c4978889093e203400d83b717ca195c60a43b7925e222c47689450726223c45f80d3093e0eda5a6cb4d085a2d423c0c3fb1b1e133c6bc8ca287f7257c73a878107f63b2c63c43fb8f02413c602837d07f51e0663e8d9f0f0213145b0847109c52d864978b5f1a46331a3c0cb8f16c20e9c3c08c049ceb2e9473c8c78929b11fc4a64d899e9622324afccc512be367c6c48c78876f0edc2168e7506122fb2742c049262d0d961d7894c81970d94065495f92be331273cc44d0181257e5d2895f01810ede23483b7065139d624e880d043a0d8c497495f803630bc12d8e7516722f4c069892f111e22fc3a98c0506fa0c244af4e75889a2f4c6028ed506122ce424e880d043a24bc44488df074e315a714c6f31c5138de376828e9c5301141474d238982222487a8e291a4538960e08e1f8d0e49226ecc17327dd36163c887c29acb1c5c69d4d45892e198c0b9822e9a63010c0cb4acf89722b3a681c6b90fc533ae0698eb9125d3386029907898f7223446783c4977706bc33d8403277e09223c0c309093a24bc25b880d0f012e3e00d8c31163a2f945a68bb718663b046ec4b619d6a2fb25adc0cf0af92d2e89783c8802b005400e80b69693012c8e24ae598ae331c56cc7ed196d2b0e09b8f2491e3359463c45818cfa130412442b38982348a00dc01b04b60aca278c66d0b010ace662801b209e2dcc87788f1032a13c457282b315862dcc40f8ceb17a618e430a8b4b2081185630a8af4958713c474248f189e22b9421582b311e22eec61e8ac31b0923c657284f108560acc5e988f116aa2d24561cd41222a2512478cc7909722514476888b1a8913c65ad8ae518fa114c22a84a100360acc0968bd309e22d8456c8f2511e239e4038806d1d1923c656c8f25025a2c8c56188f096c30acc22a845309e22d7c5d28af5025a069c0428feb1c3e3c92572cae516b7413c00d4ae595ca2dca5a5c39318f12b9600d84a123d52b763c8858e948f1e642c748b98356069c5ad4759a7ca0dca371c6c90d82201a278cba5071e2f4a231c4ff2299112618880cc87b3099c1328370868f048c1a343a9a77e0ffa0a1c14300f60dba1a3c37328220ab40144315871e0e6c5e841439d120dd200dc2b308c63aac0968143088e11246f88ded08960ea45b9881f099e1d6479280bf19d60d1c60384a9091639e400d807100da0c543c98358868f04b45618ebd1ecd050e27881430343328c63c41438566118c0a18a47095222e411c819107aa0f6427881a1103e3aac1da83471ece411c80d82bb0dc600dc602827922ca24d43c6904515ba45f47924add85761e7409682ef05f640c456e90430e1201b439985290171291e15984f102863bc40d088b9103e118c7558f671f223af46758efd025a1a343c68589207e01e409e812b1e4a004c05c48b989e206840a1881f0566118c75588b91e4a291c231814309e22b9434884d52316331440f8ceb1df12b960968dd29173118c1598eab02862b9494988b895cb01042318143103e13c40d0812d00da02e46758cc495bb1e341ac4a47994631ec6758adc868f04b43ac8f2519c202fc67583468eb32d2c6758ae5171e2af2278c4a12586050e0a184a116e5050e0a18b728197032c3ac414389e20424159814317a6034c89b8b3889e3033c52384f116e6191c7cd82b308c63aac0968453098e2d8474082b11c6e2e92278c4f116e7367c6624b4b9e162bda561ce750082006c07d44f1819e291c15984631d562d2c561819102fe131c1128df1222e13c256ccad9010a2e0a5a5c2b308c63aac0678a471f36114c5a54b619fce01bc73a4b4b9c4a2f4a523c2b308c63aac215814303422d845238ee3091e251447590f516962dcc1848d031dcd2d866cf8c7a8343118c0d084571a61050e15984631d5611542298c0517a62bd41848b61093a050a755ceab08a634f2487cc4f0d2220544874e918e8a1f126cfcd9f198d3896263812d180a2ce457a8c57174a38940698085052a3a447bf8e751e753e6e23184551d0937a62d3865889e31a3c2788de89eef22647a5c88703e935460ca84a9044619c47e988f51482) (ReplayFast.packedGroup 6 0x3b0c97c923f1d9d44ae8c1933d1dc144a636b86d51d6d44761918276813b018c164834f01394456038804505d602ea7a2c6d70a5e485a721c4a50471145603485e10a29334e29586dd0a2200048d8409d8e0602724cbc043132d255e33489569693132c669491f834e46342188f7691b70c8c1698e4291b30f5c5a446b3a0421774359861b0fb6254448f45d380de010c2e946af8f56298a220c3f50882236446d90fd0d5d236e46d88d912a243f47a2510f8d661f6a884d19924d944161f7926ca2030fbc87e926ca1ff01b405c50f7805a0b1c97341ad806206b286ac05d058e02424a4c70f23c9250e01c894312913d163ed86b3239539d673a84da9e873d0c2968f44a18319b42e54e3b894638ea85dc47909bd13f689a84fca16f3444853d2710491428e51a927111f1426e22a80c0a12b128c645482789a6209a845c497045d421e03b94329d6b13041274cf399e61632544c031151129461648a509483088c5204bc389222f0a68cc4b91a310d9622883649a5305f469440c78076031a224c497282904860908448918b0ecc75a4485890a003c3ae847306891ab6a0b86ac8c5b231431648ab80d622aa3a3c3d90e8d2e060d18b809f1b01d47c64f8580ea3e12842c6fd263522060358880a10713a49164eaba48615ac31c4b0f844e3aaa1e9c51f20610cd68d68b0f0fba0cd41e98ce705c23822840c64b0af13e4e2f78f92a0fb126c1184bc389362f0a83cc02922da13bc7cf4f2d82f63cb27a3cf47058242da83bc65d0cbe2d0283ac5c11dbd411625988f89b47040c6d150438ca2163a7d9c6870bf13e4e03e85269e2b1c8c3674e039c064352679cffb0a4d2b0e5618cf31e2a05047c9475b8d9e0c3c3ad4e039c063eca7f0c6b90a4d3d767f083251eb940ce02e91ce9e7f0af41698f3e9cd7098c8194e2f9c5e0f4c7388cf1059e38ca732ce6b1cc940c632885889787127c5e141838b46060a3eecf2520860b3c81843ad875a1f725acc22516b139ae73582dd05c23a4a81fcd6921d13ff61a88ffca06f1244118503384ce0d02815d3110af9400e02f8a489e5b169c7964ffd8e124a82636c65d0cb631b27f3c7ed18e13c461fb8b849a433c44690490f8f1a089448740eb81d600a21d5cedf250616220c1c3ab03053f5e379937c9e5b0eac8954cf3958604d409c8f2c8fbb1f748f94ca780ee33ca647cca70c1a185c6474013802600440954c4f8d1a313c26a92d923152cd632e865f0cb62cd2679c68d19e623f4267882c9f23129c9ce43eb88ee11b41f54ed5899e1fd476a4f7587ea430258ac491091e124c58a4f6d80e6011405d4ac39f222b0c81f4cd3982220b21e9c3d319a52bc60c5817b1a352bb663d8af10c0a2bb2788cf111eda04ec7964f11827e05047884d21a07e34847924a5594aa31c27a8c3ab1ea117ce2f992da9913184c30b8c889ea305ec0b24f3b86a60d3c81b4e03826a04e47a84d8f8ede380a355c0ef0d5535b616489c6996b31ac3088c66880312dc2004a558c0a31aa21fc43f086a2952653caf10c162b9a63ecf751ad931ee3068613194d178e33985e298ab35145b1d271159d2d7608c8464966f03c48ba4b07815e05524b2c4b509662d8a43bc11925250f0e6178c7d0992451c63e84c917ca31f48278c05078632fc5d28385078631f434691890eea25947d7884f160e2e945af84bd198a2f4c24c880d10ed259663e84c9228e31f48278faf109e463c5888b5f12ca12f4602496596722bd44b28cc49647117c0604877861221dc62b4b11889e0302579c4c309c5237e4c093d5243215f231dc17318f635121e1cc7d0992451c6178faf109e4e4c63e868d099220a48278e790fd62d7c1e18b3b18b22bdc60384b71c362bcc46b863b113a46321e1cb5f0fd6237c58392c30946301440684bd07862abc5918b111c360e9c7bf88d295e73cec70d43c398ae0f0c5e949658cca28d444490f511f232da46fcb3716ba2bcc60184bd11be315470d88d31116363a46fcaf3231e32d447c92711b1d0f0e1bf8309092e087c25b83a7101a19943af88df27b222244b28f4b07864422427c68f098e213a7d7c31515393c1e1d38f7e9d7b48649c48238989712949614315862a06820c2c18518950c5618a84a5258631f251ec6f70fc524863378a3c841700cc10544179242105a721c093114209da270c4a509c1310e0368e4301712ad6379829080332f4400c48b997a23c1a0c2c8b9156903ce079818504710c5618a81a0985b08048c54315862a3be463e4bd18046007409543938b0e159a140c457050202a417e431598fa006c1c98bd1062a2edc6188b1d093a1d7c49780d3111e22fc9ff8c42862b0e4c18a82bb003630b45ea8ebd04da3d9c90c901a985b30b45e94ceb874e2eee25c8bba985b33ac5e8c01b198230b45e88cbf19d70e4c6758b388467125c3318232960f087410f8b069f5319c40c28fa886cb06d41b2485589562152675c39b04da1d7c6754d1f8206052225fc4bf1a3d3a260b58e88917710bc45d44f1a7aa48644bd84f09f5303d411d434d869a0ffa7d3c71f23693e8e0b794089f3712e42608c5a9eff0c2424a88749c370e9c2188e1a9e97126440e4f0b8026008c0ce43bb894a257a195c8bd10ea0eec1954ee3894a042213ec27d1dc51e062168cf687270e4c3c08f0b1a0e06825a5c4971696)) (q (ReplayFast.packedGroup 6 0x1bec38d86f51c8a39b47478ef51de60fdc3d38351053622bc87e89471266421237ac2eb0166457438d800b0a520bd496c80630a9618d6243847d06e2120c2108ee91cd239047458ee10a270fdc141c35117dd02ce17582f50016018c15d82830a520114059861d2622469c2f885c10a2502ce294804508fa120c059842104360a0c8d385130c3b187429a85411d41187675f852f1d49144e8aa8529008a121c23a84830df24c4491f85ab07ce0a449d285130a6a3ba40418e8b0dea39046d08ee507ee1f2497b83c112a9144e23a848307ce11f42108e871cc638f47698d9d1d9e3afc1fb83c10f6e305a1c9c5351dad02ce059828385060a6629c8e0485073b0c2a58ebe816737f42948817102a14bc29a8801008a469c096820308ea120c35c87190c6a39a437a8e411dc23a943d3923f0b82298c1f383170521020e36a8ee480c70be4704400b85ea0bac17c82bb08fa120c51390fd00163a4c7248e71010637540598ec700c645c42ad8f0108422b347c940b380160be451382eb15c63922031c00b05f20aec51390fd05ea3a4c1758e491ce2020c6ea8817102a02cc6b9834f00c6210c14c80970df60fbc5378f0081670be417582f5001639c451984ef0576289c87e8e931c92206424384890ca211f432582630b0e0dc477d870906a20a6c05983f71f4e3c02059cefb1d5a3bb4738864b0caa1bcc37b8ef71dfe172c2d687a30f822ffa041c06712260fd49268ec7053244d477d400b944e46bc87e82f505d60aec23e84830016020c49a913d0166107c1c9870313260a0c2898067239649346af8e991d1e378c2c38e868a27205c32888150caa37046a78dd10a26378430e8dc90bf201ac405924d0e32376a30ec81909121944325826309de1c7c7d3915d0de61bdc6e28dd70db6377a289cdd107ee4a5430e428393261c0c1418dc11a9e144c6f083f724da187614d8dc906a2161c6ed4513a2e2479c6e442838e06472c91e8e9d22e2479c74340b385760bac17a8a270016020c49a913d01661bec381828322a902ce15d82eb05ea289c00590fd102e2054059839313264bdc1f7861d0a261c7c537c5f51015144e8d782bb21fa493497b83ef102e2054289880b0e32479c76645138baa144c6fe461d8576289c87e924d05ea18746af8e990b0e2b8c743461d8576289c87e924d235e025c6bf8f0d0b0e479c769439385d637aa141c48308fa0bac17a8393084213bc0228819102e192c32a826322ba1b3c71c86f70506394c4dd8d8d043607ec0af85ef0c390e4e27788190912194432582630e3e45c47d3915d1c8a1bcc37b8e391c961b6c72940b385760be417582f5144e002c0418935227a43f440c881709121944325881504c600040598a6f09de1c7c8b885f525b23e9c8ae880b0dee0fbc1c98e451c72492c729439393260a6c1a883931ade358c9258d7a87270e4c7074a6f85d629ba059c2eb016629be6fe806b1bd524b6743806b1c691bd6720806b1d7d02ce17582f5016637ac6fa83f71c3102ce241847d05d60bd421082bb144e002c87e84870dea0dbc059892d13260d446bb871b22ba44b46b1492d9ab20d4c727871b22ba44b471c40b385760a6c5f38d590166390409c8a6e8deb0bac15d8a2721fa1bd414d8dea8deb0bac6f582bb05d60bd4513800b06a2120c23e842122c219544968557243e161c10d8ef31d661bd46d6492d85d60bd4241847d08423122005d0fd08fa120c7198e5b0e0610346df892d126a44f488284211cfe0fdc04b926d00c6398c6ae800b22c3156c2f7820323c1002e736800b1cbe155c624400b8002011437a800b249636442d58e7b07c207ec8fe5105a1fa396c4968935227a46bc40c84890ca2192c13191051cda479c73184ef0e3e3e9c8ae86f30dee397c73986db1cf544168d7917123ce398a496c40d1b7e2054131917d1cfe24b473691710be2398c8828804944f0bd417582f90576098c47b893322c239c47198e5b0e064be473d86f722fa39fc4968e6d247e397c89f86d70b5613ec2e1803d1b2124b638192f91cf620645138e5f0e6e24b438c8e770f4a39a28bec70325f239ec39b87350dae397c8ae923f1cda39a494a916b8f4a398c38d8e76a2c324cc17a82eb05f20aec0418e08a2bb206440b826309da1be436746db8db644ee2d684f4a26b0d3c2c38d72959b39241fb848708fa1c6c1b88efb06a22f9c28e80b50ab62fac5668eed0bbe07bc6ea821b1b4d28ce2778e491d26206424388170912194423e864b0906098c37c85571f4e1b3c78084210e360fdc1b88efb06a22f9a041c819102e098c04184ef14661be4367871b225528ce5198e351d061c0c897d13526c528ce2778819102e098c89786cf0df61c6c51991831d6544be37986f7225e1c0c7258e530f5e4d22897d10d25f23c12041d12b225e455489d834b010638f471c86d714ba3902041c0831d424d8c3db8ebea27744ec7438e830dae297474551558e021c0c71e513b9032205489d871926561e6a89dd13b22aa3aec76986d714ba3ba28aac3f726a61b5c9328ea0a27738f47a28e38a25f206440b826309da1be436786fb0e3244bc39b87b71c8144be897913b0e6e1edc77492951d7d44ee39b91358f6e3a2a897d12f00d644d47478e9d247e28fc74d5135a5f244d476b8ef50f6e473a89ad23f1e1e473c3db8ee4a25f) (q (ReplayFast.packedGroup 6 0x144c1eb83d51e1236b436a802f0a2b1ccc97190d48a27017492689931aee1be4276870325ee0fbc40c84890ca2192c40a82630a263c347d38ecd0bf243dc04a8d430b263c0c5468933235e25240d58ddb00ea14522fcc857235e4a3c4a4451380ba49344c98d7722ba205c3f5923d0e4a376c03c85151a8643dc42f893b147e144a28ac05d0b260324781916d151a057c49d8dad10be00bc04844d987f2264c8ae82bb0e06017497b8063102e1c6428a91e921ee17e439e84d9147e1cfc3d18593147a351a3d1c817147a3c1239fc3d71e0a15d46a3473d87f20aec031805d261214522fcc05d21ee0fbc6bf8ee91a961edc0a08091012a00bc0ee8db107aa164c8378a8d126646bc4a485d50356378403a916e8a2b457438c871b1326205c6b38ed31d7e48f40a08dc90a2a217c49d8a3f081a3b3a28ac07500ba43dc0488d37005e03249b78d9c8a2728f478444d98f5e2a32206c3d714790fe603182f71c1102ce18b915d00ba39c438d8efb016634fc19e8ef71db61e8c0a08a628167457438d8efb062e0174738813b14c61eac76d4063916238242898df50016018c39e87130e7e1c440598815193a327c4178c9685334fec63340b3890611f421082630dda2394059931105320fe47694299890611f421084750a76137c206926b0b7e0f9c28a82991c66363426c8e528a2b39fc6d88f0f09b313641e08c1e881b3bd414c8e448167120c23e842108ea10343eb84df0531018e13186ed11ca144c6fa80630016206440b847d0906457436785151d4238f401988010166249c21085f91da5249e40b8815129d200673182bb102e20544938801100617c40e0892d1d85249e71e805d1da647b4459885f0122050475f4515924e14c428a8815144a287c4178a16925b07c44ce49278576205c40a8e390e1e249c75d8801100617542f883ef016649b492b8ddc924f249c71c4513916237d4031800b04c63424376851322ba24b2289cced19e2121c23e84830e261c442108d1706e2144c687492d91ca33f46768819102e2054367892d1a2e2534059894f8be220024a6c70f00d60aec40b8815100249a4401492d99da249e23e84830fd60fdc21089f691cb206440b84ef129922c60058727060522062c38d0e8fe314f402f93088f3f13bc7d34777a3fe4be237fc02d005e347237ad15d0df213b440c84890ca2192c1318fa70e361bd4786879f20dd1bd68ae871b09e61bd47818e4f0da601744b485290aa24c4414886ff0b7e36b44a78f088deb1e7c3d28edc8bc300b409e80908a2b1d1450142919d863aa4779871b22b90a0e2a4932c812f1b4ca294063890611f420f800b0576121c32886550606018c14886fb0e7a1c4438a83710c02025c74e8e571cfe378478683f50505025e78e847d0906107c37a809707f3121c23e83711cc638f42898ecc812f121c23e8371102a025c6dd8e4f07f217845f78c530eee313204bc09707ee22cc47385151bb62fbc1a88dbe8deb121c23e83710906107c72d8e351b823a1c74c83fd0bc2289a14cc3f7102a30fc62f883318c10a46131848308fa107c00583030dda018c40c881722ba1b3c18184ef090611f420f82990522103437a87d79a2e3b4c2988eba8deb27dc1fb83fd1b8110366768e3d0a6238e214cc4ef090611f420f82bb08ea14a43a2829909be10347198dbb1cae13641fc89ec881b10342fcc3f713ed103673f8de11dd20fd43dc89f2853338d46e08e87124e3a72148c6510caa13bc300848308fa107c40a89f113fe28143f68e9d1cae0fd46f040b38166341476185311d5102ce0598cf90a763a82059c52d0a8e33f2031c817102a3932005c2bb102e11f440a848305d60bd400580630166107c1488ed90532120c23e841f0ca2205432a85f910090a662949171081a4574988923f0b820a647438e3d0fe2372214cd171081a170491f853501061c648aa848308fa107c40a88050baa189414c8e331cb636449108dbe8533455414c847509060f9c3eb86f51b76363472981e125991f5e71a8e99125a493237ac06b122636fc9268dda881b120c23e841f081a14bc6e28e391d060fd472f8e39090e205c23e881522460dc41418eb2881b45547438e631c7a3724750840d0dae0a6687e89330f6a1cc2148c0b300c6002c29482f505d60aec37a82990c3a194432a8601008a11d424186f9262248fc2d585c107ce0a4442a87d71d3a395c6f08db112ba3c3a3ebc47509060f9c8aa847d083e1f5c71a8dc11d0e365474d83fd0bc2056c4408c1302d62c823ebd1550fae36ec71e8d8d1ca60fe42f083c118251f5e1fb87d71bbe360c6e486d507821f244aa926c8faf103445888e50fae17843f8cecf12ba36723ebc3f72442314460987f10fae36ba14cc6510caa1804241847d083e0a647618e871c7a372476983f514851bd617582f50166002c29486510caa01cc37a85fb26c2121c23e83710ca219542fd8483083e38146f88df51c3236d46f58e0f07ee177c513c35117d51bd6059806300160bd417582bb0de91bfe37c89a48deb38046f88df51c3236d46f585410f6e1bfc2068df921fa48fc4998e110daa1cc2059c00b0a520bd4175847d090601bc05992d908421bd42f7916126c2410a37ac00b00c61bd4405c80b0a8a152c752480b9d52150476b46f585d60bd4005852901664b6403182bb22ba) (ReplayFast.packedGroup 6 0x154c4a69031129f1c64300941300ea1e5c095494d87261be440b84ff0fc218a42a9855f00162604325875d0afe03e4072808122ba3384029806308ea194423e84830caa25344a787190c0246541f383351bfa37ac6f893431aa5253e39285f1201638247078deb1be21b4c88c494d8726457437c84ed0016206424388170ca211f432a91e30e420dd4300807b22da071c1584515859e1c0c0a087b70a2924fe1a888b4924f083405e46198c321b6a491c1390b31186689e89350c310e4603783908a370d4428d491d86960d445e28cec916b0b1c09d805d256a4352405c40f24491cf603292f28e571c4481846358c6a2ea2315c62b17491b468f190308d8b205477b8fb520dd18d639d86348d7b3e94781463593821b3a30ec935126644f48d78cd28a8b07bc2ed91311239148e6f582cd1be90eae2ed8e5683d307a4810429180be00bc0f580928107013c96f4063852214a4005865100c626048ae93110e221d3c3b783aa80c7020c0318dfd19ce14c46fc43938016192c2bd81750af10a467048063010646f4680853d1d7d020e041806d0ca2018c2c54083808a018c294800b017a020c27686bd0d8a0a3c294847509060a4430e880b24623b1c756852b1db5020e294800b008a02f423a848301060e4c3688ce08107002c29480450176020c01180bd00c611d4241826305224b44106852301d23a7c14445238c9615ea041c00b008a14a4241865504c600a4041839287f709841fd43938a52002c02280bb00c6121c23a829113024e943a783930a463afc29c8eda8a47152c2998ec687273b0c1c98eec85230a442918ec30a563b5a291c53f0a5a3afa148cea11d4a14cc7544083a4664b440b2406380c637e429480630106148c440800b008a01cc05e8f6d09de142c40c8487091211d4328847d0c96120c32a826313021be4670915d0bfe1d847d3871b031e4e9489386d10b9e139431a854b07f239b41488e450a8a1ca61a88b768da348fc4054545859a0b247348e5b0a960834736408380c61fc40418ead01671fc413186f90ec2392400589811ce20b1c059408380c6153c2a880830a8a0b3c75282630df21d84720454584c63a9437c915d0ec21c6c7208ee122ba1bec2a287310f4e39a22a2c05d126643f4285873c8107018c277852910321224328864b04c61b4439587611f4e3904752800b08fa120c670931101060f5c2df84211d1e3c4477a452380c61fc40058d0919f22604291872b0da61ca4685876f1751148e131806319f21be43b08ced22ba1c6c687865109de192c40c84891f4e345c3f88d091a0214a498885ab22ba1bec0058ce1076a152c3d28d050b7e344c3e487db12a224d439882c919e1018e2778819102e098c03186cf0a46018c44085410a8a152429488b51a011e8e6878ced090e11f41b88cf105921e8a45ac26309de002c24384830caa01147b6828d1dae48cc9688165005203a49e3480ba5a208341f34063910215042a484f30a52002c23e84830dee34044058ee5008a01cc05e923325a208346e68da100c63a2c4ae8e40854322d415048819c121fc613186ed11c91e8e1a88b6e80c74abca17897c80171e8c005806304c61d8437990808fab016c0f282828eef428404a400b8016018c13187768f47002c6fe47778df237f43b0c819102e13bc78a451382821662102c93f0faa1d82005c00b19ce081403182ed1c11103695b8092840b018c15d8819102e14f410284ed0df2478c3f8873707f239a48c18ee087f31edc3d28e76840b14f4380806305d20aec1028e5b1d061e8c897420580be0aec52482051d6e0fe40ee81f103d607947548d991b8a170c8af43f9840a3adc72f853d0e02017c15d8511121a239c430893b012645fc886802f1a663abc6cc83e10b25081615d853d0e02017c3bb4105926a1cda031cdeb0576002c1fc8703081a018c6788923126643f44c98cdb11020fbc8d789350a26344c36a81051a0a081467e89270a963402493cd131a0a44f4493915d227633e2493c3ef125a345c678848708fa1c6c1b88d0f124e0d4428e8bfa925b205c40a8ed8840b2054035853924c625249478d16820b0fe4005840d00c60aec3818cf1124624cc87e899319b622048d7893512a2041468b923d19c624b467e806b23a233f403a82050a26344c3e486d507de11d4325881524ee337c874894d12921fb45818b4302d605b43ed494da37a3402496c5ef0b0e249e678848708fa20541b88d0f06a2303c3f68c0091030a6c9368351110233f2082c10507de104c9118ce2820b205c40a8105224633f48498d0e92471034005806319e20fe438182bb09b21cc436a85131a2513663db8d00881b0fe426c840d0a7a01748db473f91ce4bca206c4d921fa24cc456913d07f21c0c03182bb102e1cfc20688b1a2ba1f5c36a80831cf6153c99e473f8a261cfa400c6d70a9249e23ebc7d70a9e1ccc3db916a8faf39a475f871b26323b8239fd1290e7e153c2a48ea48e7f1c0c399873f1cbe1edc75244d980ba0fe415d84d90a9e14f439ece69132649347708ebf0b0e35aa26cc063102e10341fc84d90e7a1f5c02e82bb07f213646f88933249a264c7598d630b0e2b8c75047d787f2136439e87a3926a44f439fc03312451cf689482bb26a5144e40b840c89b337c402e83f90e06018c17b82bb249a136477087b70282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfe47648ec71cc63a1c3b787110e261c5c7668ed3084238f43d583f7188d0fe63288443031e0fe2221c5ab076a11d432884830caa0f9c91f84430e261d3c2fb876f0d8a3a546d485451ddd110e7498e711b4e3bb42218e490e4215147804443858a4a547d28f010e323bea21fc393262202cc440800b0df2014c328865509ca020c96b820d07f346ec05e40b3866a0e4c37c800b088610fc04184d907f202cc1c9915d0df6018c0058ec91d8e36740ba87110e2e00bc69b8e631d9a24fc71e43f989b2002c1c986f9087e020c67083d708860cd48ae86fb13020c5c27680631032205c1fc8ec91d9e36740ba86d5005e34dc4ce8e6305c21edc28a87d71c7a24dc49d91e31196217c766839f286a28ec1a58d671b92103c9f343f984c60e4c37c87611bd60e4c8ae871b07f2002c67084d904c61be43b08727129e267432884ed0c9620642448fa7087e0f5c22183350df6018c02e89550122217c49d88b089b3002c1c98443066a260418b915d0df2018c1318d0b19fa05d43f887610e36335c6788d0919da0fe4687813f059224748b1443f88860e4c8ae86f909da002c40c84890ca211f4325848304c610fc67e8cf50fe21d847d3871b1a1233b42108d1707ee1e8a21fc4430726457421f87231bf910fe4ce844300160e4c4c0831722ba10fc0598ec71cc63a1c71e871105ba01743578ecc887f267422183350726457437d806300161c9c73284d902ea10fc69b8e631d0e38f401687b7116a01748e783511da61c64766443f8e4e26741c9915d0df6002c4c083170df2014c276806310321224328847d0c96120c1318fa70e3610841fc87b10dfe10fc72d8e99127e38d221fc4ed0bf238cc727912b22c624dc49d83531196217c6ac83a322fe1ad40ee81eb087e07c46dd8d8d1c8a17bc7c645f980ba473c73f8a631e191366005839313020c5c8ae8ec91ce63a54725871b0dea01745318f028887142c40c839309da205c37c86d10726457422185f919e213643d58d090e22343a2fcc443066a018c005899d0bf21edc3d586351e06393c3d08175149625a231ac39322ba018c00587111dee39240ba8a4b1a7d17e64ce8443066a0e4c8ae86fb001633840318e7302ea34ac01685f91ce2253c8e145f98e221ea473b44438726457403185f90d7a26742218e33215a479a221c063072645742fc86bd133a0cd437d800b08861c4438c8ef71c9205d416386ff2385110e4ce805f0726457437d80630c6a393c2888443120d18d619a83930df2002c4c080631032205c13182c71f4a3c0c77d86350ede2e4235ec50b0e5634222fcc0630e5217e46788ced1a1e0b247d245f98e4e142c1c9915d0e4a0cd40058ce100c6205402f894f0f2e17e44ce8091005a25a40ba86bd1ce5267619a800b028204f473981751a5517e642b91010bf125a66958fa51a851e5e19a800b1c96393c0ba8a671a4d1ca63938335072645740058ce100c61c64394805f129e1e5c7258e3302ea050437f93348f2f0e4c02f915d0e320cd44aa8df100be018c0a0879721a9255639383930df2018c005802f0dfe05d48378da9239e020c74a479780c647a237fc3930df2018c005802d0dfe020c3d847298726457438c800b19c2018c6788ced1a2e0b2403591cf19ea0f5c6898b4f147d0cd61c9915d0df61be4031800b0ca2098c3ae833512aa1e5c6848cf10f5a1b4c3948cfd0b121c7467682c921111ca66788d09090e11f43b0871b19da1f04687837105921ca23cbc00b072626043ae848708ea0d144b4895d072645740058ce100a613b432884830caa098c2c5879700da052c064812b016e45b45788d7502c925a6005839313021d742438475068a40c44aec00b072626042ab80f11ed925561c9895522b9253638c90308a330b3494a43358eba146419a47b19a7e349c6a590331a5d14661c9915d0a321fc438d87c08a330e4c8ae872b0a311e8673b82c71c9d14661c986f909da205c13187830f810cd619a80810eba0e4c8ae851901661e84395856d12991e863d887a11ce21c4473b49558fe21caa28cc33501021d7439387ad0a3225361c986f900c6002c325865526222e442bf8e6511b2149604192d68a331c9c19a80810726457428c856c87a7020c2e7433587264574292871d07a6154c2af86fb0016338403183350f5a1b4c4a78733126646bc4a681411cc6479c719494d866a1eb41c9915d001633841e9855f0a4a1c744a7894d13021d742438475068a03c452f433580160e4c4a6915d0a4a1c6438e83d30aa6157c19a8063102a3b1c7388e491e021ec41638bab173e1fb4932494f8102121c244847d1cca0b84717494d8726149437c84ed102e098c3c1452587260f4c2a9903087a702043ae839322ba002c67086f91302018c243848908ea11f4325848304c64c442bf90750b7e03c41f383d30fe202cc3b0871b0f821eb42928e2f17210f4e1e990308a4b05043d88a8e87a70e4c988875d20ea457403187110e3a38246f58d871be21b4c0178514866b02043ae839322ba002c670898100a613b403184750ca211f432584830caa098c2bf80f101ca253498890750b7e0f9c29283d30e221c744a78ac3066a29621e9c39307a64572292c39322ba002c67085250bde060c8b649518e4640c24a6c00b07262604325875d0afe0394078915d00a613b4328865504c6) (ReplayFast.packedGroup 6 0x45a2141c6d700ba0b3c9aa828297d700cc2a1805d28912f9e064804909dd2eae2a39306974343e411fc46d047d2e7e3888f7a91d301644744a0383be280a5cbc99323be4dda5c8c7570e361b3a046c059005a0232351d0671f3204dc79a45038a0603d42bd46698cd21a8a5c2c53726e113be27790fa969313bc5a44b6f89de40fa3adc4ef0eb52c862778d1495e313bc6b44acd89de35d21a3c4ef068d2a662778d508f0713bc3c14a8f89de39ba091c4ef02452a362778d1a823b13bc08e431389de0c4a53dc4ef1821064e27781928e8f13bc3a3440789de101a3b3c4ef0ecd1e16277878494df13bca094a5f89de4542525c4ef28310d5e277835681d313bc074490189de2402356c4ef0d5929162778f8c948713bc7c24a3f89de47ba51ec4ef23c51b3e27786ce805313bc0144a338a86273a513c70300ba1b6416b8031144e4bdc519809308623fe49a94a338db24972513c7030db20b5c9824a2580e6155c293825f0bfd287e36a910f25f1286609b91c2942f013c83d425180f6094420c91568eef1edc0a087768d8b01143624a119c464242204c4ef2616011c2044a0591fa108c1584a038062016c04949ff82be07ec021848093ef04e4083492d925a17ea470c1f111c127ce03882f325a117864ee91d30bc106b602e81ac93e33dfc47649ed85de249a0f9c16703e513e629b84f8938305044f048b18016121c23a833f0aea22c24cec131065918860b0911108da43a22fac64d0bea16322e5c59f0c42172a053c0a70681265e23f847107c50cb616a832114f503ae136832c81bf13bc06f80ea930713bc073933092d313bc4cb802901b6065a0d2c4ef0de651ba053c4ef034a029a001d2a70006470a3eec7dd12d23cc4163903492d30b841648f2292bb112c8b341bb822e06ea2fbc68b0bed082e16b820a92a303f44a84955898a449a4a8cf3b06b1253e076833e929b126c69a4943898223e2481d00712060b4416a82bd217d240e48182bf1d890dce08d8372927f129464549378dba250a48ec0b102ad22c624388b0922f408c79f8f4689df13bc4ab8a10920742d416190c491b733dc82248b5894204223d1d39b17c919d633a87a2849b0c8c12645f7822e17da277c8db116a13bc51248db9062287a45ac957116a2842463c4590fe122d645a8a191076285a45ac83b143d22c60058340910302c40aa42a185422432438c00b090e11d41a047f1894a13723edc11725251f5e32f87a28f9334d40b68d388f63197c43847a982de247a3d1c69b227211223d0d1530d35104e267869123161df420980c08f2f12f485145db874e3b9a277c4ef0d1a176a3b0c0cf20f91cb625e8d1e86d3002c1b4472b85f21d32394c4b109b516d66a289170b691c9622980c0888f111c54c433389aa0cca390c67127e51bfe2988f308deb423c83f82c71e711b4689e89ce8d8b0be414746bd8dbe4472357c2fb0181195632390e8812f1bf404b4651a19a14c486846358d1219622fcd24520a517de26890f88bbf05b47e145dd8942138a2edc78d0b11151636f88da8a472d142a089028a3b102c987412f80e24b3a046c12f0119146602c81370a9e024226cc05b09b113e602f8031118d13b636c873289b300c40f282d70125110e02e90f723a6110a241c4a52731110e36e84f8887f10fc7f785df20c110fe2ee85db1fe90fe61fc8fbf0b5a3f2a1fcc5b10b5e4162059c6df01650f4e078898087571b6416a8a5c87271c3c29b814114890cd65d28cbf0e5a3242059c32305a209da031c0530016260c9a2400b9c020e4c0058ce11302014c23a848301660cd40318561247e17041f3820d017a02fc03680f102a5018e1c9915d00c61c7c4a640638726457400580630ca219541d583d317422e4c28e85f687a70e4c1fc83d322ba10fc4a88522887f0f4c1fc839322ba018c38d871d0a8a146473643ab87a60fe41c9915d09b20eac22184d907a60fe41c986f904c610fc73b87610a890eae38d871d0a8a0eaa26cc33500160e4c03184ff17250f4e19a80b307261be4005864b0caa13941e9444388860fe43d28775066a1c9c059800b0726260402984ed00c6121c241865504c6155c039895d1eda02f49e390791f4245440b28b91040237d416f8df088871dd4818433581660e4c37c84ed1032205c2ff86d1066910fe7668f0d0bb63bca1d5ce631cfe176c736433587261be405985ff20620e4c37c80b323720fe419a800b13020eac7778e6d1c8a1dbc3db82c917510eae32883930df202cc2ff91b90caa457438c85f707f20cd4005898100c611f440a8483075613642218083084214643db854517522e845c28baf0ede1fb483743ab8ca20e4c37c80b30bfe46e432a915d0e3217dc1fc83350df6002c67083b5130213b4031881704c610fc27285190f060eaa26cc65107261be405985ff237219542fb83f9066a002c4c088170b621f8426c45199cc6396c71985191cfd151616482df1c69110e6ce8d911b5236c42218d8c89b33b3c7828e7b1e1e394c221c76f0f6e176c1648b9e887f10fc7828e7b0ede0eaa21fc6d5087e1edc1d5872f0ede24cc7648e4b20de46bc0359262887f398c7198e7f00d61f2493191f10fb50eae3db8b97194a0b241d58e3c87f302cc1c983f90ac638221fcc0b311020cd41c9915d001633844c0805300c611f42419311087e)) (q (ReplayFast.packedGroup 6 0x120442c809292230114944452589ca0bd429243b185aa24421b7c22701d21212156c4cb282e0c2c1b782ad034a0ec407884850916128c3f38b8b06161f9c5d684cb0616453c3f3883d0f222ea24d5c343134f33842be43b190e22064265914f06160dbc40b877114790696265846f075e0ec407481a48137019c04d434789960d1a30fc4b70c3d140e33885028017002c50b47d585c61f5236dc53f0db5268e02e90f69343002c976499f8016296a4ccc00b20f51cbe02e872e8723010c1c849918d16311a416c4d31059263e2b289f2825f0bbc097473d8a6a1cf24c3c67d1d690c4e23c831291e7002c85746c58dda1b12316c76917990cae24a832a87b323cc316409b859a026a1a3c3d9068d25462698e968c3f0e0430f494f85262e02426c4a916dd1d6e3c1875a879b002c1e642d785ae2132469c4b91c350c4e24383128f6b097c51c8229044e148406f80290a0e46aa3c0c689182e20a23b9c59f0c46214a3afc68715b91d2692f8c4d2525051e1be81468cff03c46d2426984ce09a440a84c9091519ae335919e8b9712ac4a745c3899247d22b9c03719f609da1acc95106b23e541a88f8e87ff12cc3c08ace87fb1fac66d43e5870e051e6098103028d0bf64fd93cf05f90f8e1348263257d0bf64cf8a2083b70c8453b41d18cee4632012c37b09b5008666f8a0c803f009426181db00421314263801f004e0bf4229845503a20f8c13289bf135e278c4cd8295034e40221f1c9e313aa0de44df42fd84c60094236802104d20f8c1f284c90d7e1b343f085c30d4a093e50d82fd1419076e01284c313e9008601284c509861afc366826303b600843f1824f139627944ed89b906f20c96136908e849f009401081db098a278c35f86cd0fc626fc1328295217a0de44ea4021804a130c4fa8025098a278c19285730cfa286c1fe880d004a12b44f489d5074e087c1be89871efe008444b88d31336069c21883ff069e093a2b9c025099228821fec1db004a130c26484c70d8e1afc36688030fc6437c13290bd003e009c1fe83f72022431c22c81d0864b009426389ae804302bc01041db804a275450d83250992130c26284c7135e087c4fa880d0d961b3436388030fa612b4132801f004e27a451089e3074e3dfc44b82fd141a15cc0ed8a09035e1fb468c900d069e404a2b9c66d08fa11ec2cf85cb0cfe15c2192c3250d9611f423d8a1b0ae61d2450645738d4a275c2bc86810b6e15ca3a4c4c905f90c9633686ca85fb20c45104025804a11d427140258d7e1b3417e8991018227544db84a1094a1d243f189ab09ae005c13180250ebe0c9407d814b0f6a0bec3b9898e8f6b005c0128263064a03ec096875d04ca1f1c4cc87b5139a05ac4d189a68f6b1ed47ef475f93561d744cd86cb13421d7c50987c70d8e1afc17d874d250215942e84749932203044db84a5094226ac4ea82fd0d8e1afc13286cd04c6083422c87e30e9226fc36585d1250246b23a4c6bf0d9a1f8c3ae86c7002e098c012832501f602c43a687c713861d7c4de874913cd270e4f589c30e9309b43a449b793aa0bf413382690916098c6f283231bd926ae00b8027040e065a4d0c26313d627144d5432593420c9c192908e93433df41918f8093230bf427180c1094a12844c88a6519f9263e0138017032e098c4d089b7131e27160b589c499fb1afc13286cd04c61f8c37a89be93231afc00b80270d9a008487887e304c629947e58991208e0c8c8164a659036286a4e2cfbb06463eda365ca1b0d9627a237ac6f519fa42f41608f4c85fb003c88b89c505f91d2613282630e92423a503c5411f591ed67f28fd91f0e1ed45324749a1620b2483f42fd89420bf44f486c705761afc1318265235a1d2413389d504da40a480d87bb06f20dc44f1477384ca098c81c9047057a40b2365c7d9140d0bf617e89bf094a03044d484a50942135c00b802705f6116487889e913aa09941318987133605ac7dd8fb91f6e3f1419087b51eb629940a58f8285fb129425086bf04ca005c01386cd04c626fc17e8301004243c43f189a909ae266c4f486cb0d7e0994131921b02d63eec7dc8fc700ba1dcc3dd879d1ffa3f224e2c00f222e27142528017004a04b4675c0fb1a4100861328263004127166808ceb138a26fa675c4a5002e009409680fb09421afc01386cd04c61abc6db90f10fc633ac7ad8f7128c23d8a680c4a5002e009409680fb19d63d9a2efc6130bbd33f616982bd1e81268e4d5875f134533e61d38dd88cc719ec0d4866299eb021c78c4ced870e39d24e9c3bd233a07bc8b949cd93d61d7c4f349c985f62b0a4c8c9c9132205ac4d1499f9066286a4ccc9990ebe267a4e2c38f04ca099c1cb8383073627344e289d3098a4ed2675c9a901a62752671c9fb19bf20fc50d4cdb885a33aa53dca7b22f51fe63fc8c10905b1e3c4164b918d9e2e44388856699af1a1c28b858a99a704645264ca589a2045c12a424583460912629c0b91e4d31463cc91f8989b042c2774c478b4e07142fd4c178ff21fcc3674c138cee368a197c0d3065e5032429c5171f650696185914f06de214c0d2833e98231a24412466389663ddc12445b58cc605cc2da4609835218225ffc5430bc102ae01881410a6e3e72050c0ab014200a2397c2c7249913ee38086d70a5e1cba129c03909f500662dc801904a6) (ReplayFast.packedGroup 6 0xbc4e881ed2076023c42c885722ca46bc288850f0d5210fc1f4c07b230a2684829902f05a2491a1c9c0570e710cb617992aa830714dc50c40579f9a060c03a806d00f201dc7fa8f3520c240ec10a902f209200bc0ad81df00ae004416389d920d6157c98885ab065a414c17b92bd1c6e1c441da907102ee21ec926432d8726419a0c1cfcd1c2a3864196902f06d641840c1906b0abe4c442df907320920fa415d82f905ee3cd482982bd0782419c5c2885d11ba4d1a1f4c32d205e014c0c1906b0abe4c442db8e15134238641b59061215238dc2999067207641241f49071062e385470c85f90d0245a21f4c2c5058e0fa22fcc7ab00d63e945318595003514ce38892bc87d33cd41dec92720a5060e70c8e15065a40bc1b59061030641221b5c555246e097c9884183865a40bc0c18f351c2a268481d82c71f9a07b4017805d0a76499a0c1ce15134240ec0298e1905f225fc20e85630d8a225483093112092129c833853306d642cc0c1874f147e4e921b5ce191c2a10748309053058a3e9499c9070865b419c7e682152076412401d86eb065a0dac835855f25363cd4169814128aa0bc482982bd077a0fa42df8509009a3dcc19082731146229c432885f23510fa67e69053077a3cd4135907307d22ae4516805f041e48a4830436b9f9a085481d832d20920dac27c8f3505e6011c05d44f98c06020416981410a9a07b452c8a3105e208621b5c6031f9a0cb4824803b0a52158c2aa8f3520c20b4c0a081ed00be2e148d0854510b241c483791651f120dac3dd82f121ce414c5158a3706fe282a196c12d2092386494d8f3502ae0b4c0268575053e41bc83086df064613e215ec1f103d641ac9358fcc842b003482441ada3ae4b6a006ce151c32003483081ad1e6a085482d841d20da419c3db82bd1f32161c83883510bf204b40a5832d1ee517e610a905b035a3cd40069061057a3e642c3907120ce386470a841d20da011c2ab807304d60a4c3d9893d0a9641aa15ec1ad1e6a386400690611c2a085482d841d20da419c3db82bd069e264c4ce8139115e3dcc4658575073e17a6191906e842b419c3dc8f99001a41844eb87b91f3206b479a800d20c20af438487ab042a26c47b9804102963f3c836855d0bf108563d582150f723e640069061035a3cd415e8e151c3214a42a0853f20da41ac38a90991f2617a47fa92db00ce298c191832120de15dc7b942158dca00fc0d68f35001a418415e8e151c32419c09f8f73113e1af410a906f072a15dc4ea90710e122734503853f20da41ac2f5909893ab1ee47cc800d0b0e418244fc7b91f320034830889f21fa27544ebc58720e1275683387b91f3206b479a800d20c20af43848351139a493414d853f00ce0fbc83591611fe91ee63dc89cb8272419a3dcc34f057a419c528906d1396275410a88a311961ee41cf49d5801a41840d68f350aba1c54191945920dd272e0069061035a3cd42ae80730e2a03f46794131864204c40628572835b06b482d86e5057a419c0a08bea915b145483341ad80ba003483082bd035a41b4456924d132641c44d2c5871f3122b601888ad22ca263694886bd10873dcc2ba906e835b00c402e82bd108606b47cc834f11d2216442b916521fa1af414e906f0d5215d49298f72835b0034830858720ce06b48384843801a41842aa86eb0e2a017415e88431f32161c833907102821534926906b116626947c9885f1f9a28ec7fa4843908641ac2a69066908704d400690610aaa1bac38a8031057a26947c98fcd1fea28ec0ef885915664594838927d0d7a1eec837477f8a86419a006c77f001a3cd429b9066801b1dfc00683a3a0b6031e2959066801b1dfc294898d0e1e01ac15e80470dd614242d589cb025a419c299906b247e49ac8398fcd0076031c44f88a321fa2194465884325ee3e640a5806d1ee60c8406c800d1c1a077405e82fb20a610d43dc83a293972634375877f0a52011c28485ab057a419c299906b234e0fb491f926b1fea414c8398fcd0076056c0f08e0c8eff272c79a877f20cd272e8338031138b05044e8498da0da2634836853520cd263636c82bd24011dfe15e877f131a41b247bcb4f14b91dfe15e93431f3201b43bf8f7315c6052c44f88f7139e416c2b185751faa41bc17d86df0d7a0c8c829803b04ea3f341df8f7920e51dfe15e8fa520e226c482d8563211a00dc38886bd25d641bc83987bb0efd0ec63db83b08bf30af44e585f900de469c05d80b920d60bec0fd89c520a517e683082bd0bf20bec1f6906b0bfa10fc5c645f99fea0af42fc49cb857a0a4c0398ff701720bec82989cb1fea10941fa8a8113aa41c42c3906702723e624ead067139b0af47d29061035a3cd403987ab0e1204b409f8f73008224f482d8fcf20da15747fb80b905f6414c4e58ff523961b4445649cba45207ec83589c5a13a3f3249ec07304d60a4c70a8e19083a155c83680bb01721b6488c82ff0402019c7fa41ad828206b48ef872e8c3b1e9c37e82650282153c8d0893d0e66418402d893b1fea217c5f380951f9a07740f68e2b0bde41aa27dc61d09f517867e689ff1269082e2f0820b1ee62f9c7e649c383da079c7e68be71fe926f62af856520b63cd436e803300be26e60a09448936f193c8c88de708c508fe2d0916882b3095c12a8647047d002601981590012))) (q (q (ReplayFast.packedGroup 6 0x60c833403581aa3cd2017c73d1f3100662a590668007015c836803b205e00bc03190610e0200642ea800320d614e483387b70a1a239c49d864520e613945369052800700642ea806320c2000c7cc802f00da00ec81786f900a6015c8368561247e46e431280cb20e602f436a82eb20ce40ec29a8a5d249e252200cc06320c2015c83690670f6e14d402b906d007640bc029802f00063e6403680190ac2032c91f90730daa018c8308701006a1cca065c2bb05be0ef201ac03b205e1be40178019237216ac2b080031f3201b40298fcd126a24cc43c80cb051e02f405d930b076a07740a58ff51ee6056c01a8176819700bc01d902f00c6032c830401980c64184017803b205e1be402980031f32015c836906b0a72006483387b702e206b415d8737019624ca0d6d06d0f6e418483585390e023f340d68ff5087e27bc0f188e71276191483984e520a6084c64641ad851e0ed4146906d0f6e41ac29c806d035a02dc80f81dd20a60b7c39b8933127243f446e8445175229847d083871f1235b481d41ada0d602c40d6905305be07bc55f41ad816213944059073207616c41648b9882e313fc00c4169a3ce40ea065c2eb15c640ea00cc06320c2015c836906b0a721c04017803b205e1be4029826300063e647e68e151c324c442d5866d035a173c292905305be07bc0f48ff517260bac81d806b12e641c4065897b21d601b45738b31184e02bc0b4817100320d2c88f83fb0532030c1b2802880332a445fd8019070e425463340cba6222e4c1da827b07ba0f4488480cb15ce122c1f780af06da00620d6c03b205e4c442d5806320c2015c836906b0a72000c7cc802f00da1be40298fcd0b4616e48b6907301921b547b992a3035a0bd4859828f017a3fd41da81dd0d6506b6836906b20e6414c16f81ef07822e4c5738b31184e02bc13d8a9101a62f2a031c02f007640bc37c805304c6000c7cc805720da385470c85870aae17fc51290710e4619b481d835120ce018c835854b25b6168c0918bfa80c7386437c8e150bfe19b40d6402f807640bc0018f9900ae41b47e68e151c323cd401780630562418415e85290aa24c4483585bd0b6e4b6a15ecf352076017483682e120ce0504048885721fa146c4eb42b19e6a018c81d805720da3f34017853d138a419a031c03b205e000c7cc805720da3f3403190711f120ba482981eb02630b84833854f0eed018e02b906d05c21e9c031885f12764d3c833406380ae41b401d902f1f9a419c170802f0a9e05048d08a3b012a41847fa81eb264a414a01dc0031f32015c8368fcd0076018c158906f026224d48b292910aea3dca098d06d026241841d5906682633cd483682d501aa161c09842b19e6a003481d906d05aa00ec13587af0d7a229c8b2885f126a03542768a030dfa3fd48388f8929064d7206ac54f20cd018e83682d500c6459449a82b120de1ebc06a832d20c10356837906d0b0e0352158c00d20760b5436c8e151c321bc48338a5d20c21c8c512406385aa2632001c05720da000c81786d905aa018c1588f350aae4184833873d249e2972158c0630a52000c817805720da016409a8a7d0562210a098d0710dfa1e9c2764063800640bc006903b00ae41b416a8fcd0076018c1a5835320e204c483787af0d7a459449a82bd1e6a04d415842bd9f9a00ec02b906d1c2a38648ec8e2120a60fbc19690611b9e0af42e28ff520e607849bc432d8db21c0439842bda0a6015c8368fcd132a274c83542b180ae41b4001902f05aa3f3401d86bd114e217c3d7800d207623a451d89e10aa23fd4830899520d504c6001902f00ae41b416a86d90aea04c47b942738f6e419a031c2d500c63dcc2ba906f0f5e1af419188a31196272c1cf40d5812e41c2031c2d50db204c2001c05720da3f340018001006a00bc7b98f3501aa1be402980fd1c2a0bac038806302ea0da4830906f0e3a41c43bd82b1129614a439f40038df2014c07e805720da38540018f3504e60bac038806306d2418438e806520e20ac429492f314ea241c7b9894702ea1dec83742b185d644541e9815284e7000c79a805720da035681d834f132622bc45990fd128e239c49980d500ae41b481d82c90df2385470c8a250e3641c43d390848007015c8368fcd026a0b840f681eb03be414c7fa80032076264c459885f0a32419a001c40f05d24c9403d82b1250a41841a586fb0a7a000a0f6c2e103da14a43bb906683db0b849bb8857235e2e5c81d8e151c324c4404680d5a0c21cf4833408d84be25f202bcfcd1c2a386402b8f99209207b48308555083a3cd40178135011a40ec00682c7205e014c1b5931100fa16ac7fa81df02b62a4c51d905310b20bdc43c92ff1c6d023670c8e15083a3cd409a802f00b201fc14f836b009a40bc7b982d306420314046810706962f141789053057a282c4509376811b0314017886910d6218c8b2885b01aa09cc0b5808c83db419c02b8f9900ca41243758fcd02720e4c388853303da0cb481d800d0e5640ba196c6eb065907b67e6904900ae3e6403281390a660e4c3888f3502aa00bc29b89d1207607b427c905305ba0af4148818314622164354820f22ca0fa227cc2f125790fa670a83e883db015c0aa8f3520923e6409c8fcd1c2a41ac0f684f9146240bc1088053133d14ce2858e150a52158c2af8f3520d6) (ReplayFast.packedGroup 6 0xe440a5809680af00d4817802d1e6a0064833856120d614a401890610e02000c02b8933235e378c39e8ff51f32085481d826517ce025e82483b11ee5015e15d8035205e1b6400c85290062485c8304035803200b479a8003006a41cc2e4837707c24cfc87580b5033500d600c852900624184380802d1e6a158483580351fea378c473893b20ce1914029c7b7209100d637c802d1e6a0064294803120c21c0400180511c2a38640af806f03f645b4061803520760bac05b828d051e0f6c0968a3f079e122c20c825119b23e641a592a6806b00b479a80190006057c0fd803520e61b5403785290062418445582bb059a015c82940358b9222a2018c02d1e6a385470c841d0aae0064836402d9c2a386401a906d006240bc0298ff5005a418403e836a805b000c01a906d006240bc97090531c2a01440298ff5133e40ec165805d04c249ac83581f104c6059c7098e1709d614ec04b8f9917ce13bc7b980c3005a45fc42388e12706216442b85d710c643f493683f307e20884833813d01ae036424d830908d5025e018902f006a41b470a800300a2014c7fa899f207649ac835853b25c2414c16581f120921fbc09a93671165014e001803520da49ac8358031205e4b8482981f10102068c10b805320c217f421f896320760bb455d808d85ba4122029c003006a41b49358031205e4b8404081a3042e41ac82981f10dd6014470a8e190aaa0dac14f8f790a12007481d90730b560b2c22083b512f643ac0cb40318006014401a906d1c3200c4830829f00c500c601d8003006a41b4935906b0a76017c285803100a63fd421f81e70819014e10a903b04ca000c01a906d24d641ac29d805f00620204028815f230a01ec82980291512030c42c885710b6218c8b2886711c6419c0298f990d46060c08385990d5241241bf827680a709945f390491ee63c4c972403b85a6412201ac03b207600d483080190a520204001850120ce014c81780d5011a01dc03d90531f321a8c7fa873d237e1ad2029c03b207600d483090490f6e270201dc0190076216c471852920ce41243db8512807706b401d82cf003214a400186f907aa41244d18f7309fe2b0483381dd26e100ee82480190a52414c17187270102000c01d8f7300a640ec1818703144e268c817885f267e025a029c02d003214a401a906100be29f481780d500ee01ec7cc8ff503ca07b201dc0190a52000c029803b006b01fc01a40538e4e0204829903b0606289c8178263267e05d4839906f0daa1ebc04d809d1fea2f9c7cc403ba0c2414c01d80d500f605c201dd06120a6014c838870105c61c9c040902f060a00c47c4803b1f31035682482e1006a41843808265003214a400186f9011a414c06a8f73005a04ec8e140d5a0c203540b8cff503ca0b8438080190a5215d4833906f14d62e1206ac00300a2057c01480d520d617040ff817681ab020400c87270c0615b204bc93b25f241ca029c2e100a50236174808280a7017c8338a7314ce1b4c4214035a092006483380350aa641ac391852905c21ddc132800300a207c40f390531fea057c4da840f00520ae48ac811d282100d600c90670aa641ac3918529000600dc824877703e2079c01a9052806f0b8482440359fea26d4207858305724d7487c4019800601447bc907300a600d400c8f35006e40bc01892d322ca24d404693c320de035439b87ad20cd023601b902f006a000c7bc907300a6006479a803125a6459449a88a512a60efc2d585c1143e1544835403780323cd40b8826500063de4839803500a61b540288e151c324c442d585c1011a41ac830855103e21c04810918115ce3fd4016817d031e01ec7b9802901ca25ea00cc171000601440388019205e1be498882eb051e063c05e401983ae41ac01a805300063de483986d5077e025c2d58037114a45944a989350032287a01bc0031ef241cc1df92d304ea00dc7b985750bd2412204bc0031ef241cc01a83bf00a61b5402893c320de025c13a83232091025e0018051278641bc0eb906b1ef241cc02988a322ca238c49a895b012e4184838858720923e6483387af0a96248a0ebc0031ef241cc01a80530daa01442e0931127864124817906f0f5e0c8c1df8275114645944a089350ec61ac43984171a076000c0b885c1262206b610a902e82e341ac00c80350e4e000c7bc903b0e0641cc02986d500a2385470c92f9013628044998ff521fa057c0b88f3500de07ec01488ab035a41842e385bb2092264c96d8f9882e310ac5c98081060500d602980031ef241cc36a9053006a40bc131931100ae16ac2e082f505d241ac8248f352076154402e9353223224cc49c893b20e243f448d885f1326268c7cc8f730b0e2f9c4e1843f0c3500d6829805300063de483986d500a205c401a821520760bbc8248f350062075c2e093c320de1af43d78323114645944a089350ec61ac439941d782e20bbc79a8031209200d40018e151c3241ac0eb8ff500b6079c53e85451085075e132805102be26d40fe807b081e075c014868b242206b602881779482465201ac17100c60bbc01a417182e23cd406a8053172505c6001812f00c7085481d405380060aec029905300ae40bc16d82c31e6a04bc81d40578df2020a029c2bb0006014417182d9059a3cd4817903b12221be4988818f051d000e00190488077)) (q (ReplayFast.packedGroup 6 0xb481786ed05ee4124163872f20e21c440b1874d20de26f4833400ba0d648a48308007253e40ea004c00720760174001905b00660b2c00580091166217c4738a8b012641ac0f28ff5245200c2004c0072076000c82d803300963e640048ff515264122004c00720760174165800320b600cc025808100124184351809110ae219c8338f99005a40bc914807d20d6015c7e68a110d5224c4824405784c6001c81d804f02be00a40619049069e27da025c00920c2001c81d858720e200ee3979048801300b48178263000e40ec165805d0006416c0198913138e49b47fa834b07de00ec48688610012024c0488fcd03ba04b4027815f00962a3445c404b81021a8a01dc00702d100c68f39060805b001c031400b80061dfc82d40078006416c00382f31e6a1dfc001905b000e0bb4817800b0da22162005c00b1f9a000c82d800705e63cd401982f120a64124176902f0576099447484d91f323fd45f3801993623dca005c00320b6001c1798f3505e2414c176902f20ce00c42a182d6801314c414840078016001c79a800320b600247e6803d1c2a419c2a180310032414c16b902f20920b7401d80771f12421c4cc9071005a012c8d0815720c228a42ac82188077419c00380310032414c79a904905ba00247e6800320b6150c16b902f0dda002c70a8f9902aa016452c8a290432083c2ac899f20c22324025879d152e3dca018d0671e6a05048244019800e3cd48c28ff500b6000c82d8543001600247e6803d011e216489e89bb20e600647b988d9146640ba00cc00320b6277427b902f0b560f5c3f2400b800e3cd40048fcd03d6077c82991851fe9001e001905b00123f3401e8e1511e640bc005800720923e647b990670266000c82d80c50dca0c84a2681530ae6219416888fb20a627741f6853f20d5001e0058f731c2a23cc817807128661c5c71380091f9a3e24824907120ce0c84001905b007a04fc3d5800720c242642ae92c51c4a046c0ee81c11fea056c00c906b2462083483990530b660b4470640198a7e3d7a005c00320b63854479902f0dca01c4a1987171c4e132c1f780091f9a01040058f8906c2052c3a38ff7212e02dc83085290aca06d48358ff500d200c2005cf99008201c4a1987171c4e132c00490670032002c830855d200a1ab2005cff500c2000c82d8e1511e640bc37287171c4e0fbc03880091f9a142c295803120d615944f6800b017900c621f908280173854479902f00123f3438b90530426002c2b2923120e50066020800320b63854479902f0e2e389c03880091f9a4614829937b20c214ac0188203003100c6020800320b602f42b28019a09241ac168909c8017000c82d852b06920b4482440098e2e09940018e151c3200242ea800b1e6a263c0388e27008642648359433099610fc0af81fb072226cc20a8029148a43e4188864f0c8e122c066823512d20f7c8ca400ba0ce000c82d8e15010200cc2a180191fea016c01d902f25c2002c99f905300ee41cc0f286a30dc200c4047403b8076419c00c8ff500ae414c02d800320b6150c01987171c2a38645ff8f730092017c7cc8f89210e34ec1b0904920e214740a091a1046a364c830831713be483a02fc00320b61b942a18033026e512202bc00320b61b942a180330062136200cd0670e2e0994001905b1c2a057c8c2807b056a414c005834b011a40bc00c9061245241ac0f880571f322f9c82487791ee5015e001905b0a8600cc02c813717fe024c7b988570092219c96580288033385403d800b205e4614829808d02be000c82d90670a8600cc04082650a16017c5ff820b1ee63e643518049003202442b4885903fe1202004c00320b60024970902f230a3fd402b8f35025e14a42ae906100d2143c368890480af419c001905b00124b8481786e5007e46147fa805b0a86412416989b880633eac42c4019a0ce04dc07e800320b6150c04080568013000c82d905300323cd4004803120ce1a8c2a1808d00af055452c40318012006479a9053210e41240469067005b000c82d85430282262a004c0191e6a414c132800320b63854294802d20c2156403f92af20d6419c00583ef011a07c48178031209226c40a08f7317562f9c02488571fea085c43e805b001206c2018c00320b63cd483386a31756216489e8a32805b006479a805f20a63854046802d00ee3e24005904920e240bc38380ab20cd00b682980191e6a02342948f3500be000c82d80330d464adc048401984ca01c40219433069600642e9815f072214a42ae8029025a043483080c31f320194952850e803301c4a19834b0e2e389c2658e1511e640bc021905304ca000c82d8ff522ce108c1d7802901860064294855d20ce4184034802d1f3203248248f7305a226c2016c50f120e21ac4fb90488033010c13280710e2e389c1d7802908fe50cc2658e1511e640bc4c7906b0006416c70c9097017a04340d2801920c242647128357278d0066285852d0bfa2e34612826d178d000e0168f35003241b4001929b2075000e824803100060064836926b20d600b479a856300ae174c21f85fd1fea003481792e120a60b144a74057803241b40168f35006b0be40d64019806241848338035205e0064473893b0756412200cc057006a40bc0168f350032419c2b0906b0a5200c483087010006378c39e8ff51f32) (q (ReplayFast.packedGroup 6 0xc82d87b714a6002c5288f7320c23e640a580c90b260cf4039920f0aee2132000c00720da001481d8703209200b4001905b0dae1ebc399809d126a24cc7cc913d15c6418483391a3000244644eb4005a09200b4004800720da000c82d8e1500e2001437d870120c2156c833906b0f6e012c017906f049a40bc17583690dee41cc2ec86da805f001c836904920ce1edc016800320b61cdc49a913d168a3dcc01789cf205d00be1758174800b4124003906d04e60014016800320b6001c83686d71f590016016800320b6001c83686d7209200e47b9803f205e0bac0ba906f0f5e1ccc49991af126a44f401e8fcd267e41cc002800909d213d42d6820520d61d542ad907120c2419c7c4802e805b00dc79a800720da0174016906f006240ec038805320e20aec003906d1c2a38640ba86f3008a3f5c8248f73051e0da419d833705be1c8c8299061079a147453a8cd906ce3e62018c007006241b2029d0490576001c8368e151c320b8416482d505be3cd481d902f20a6011419d82b6805b0aec003906d0006416c82482e105920b5416f87af1e6a40ec8179053005a3dcc43f89371f323e24838402d89ca41cc004800720da000c82d8e151c320ce415b90710dfa014c830855b005a419a029d067000e41b437e800309f6416a004c0091e6a014c01bc007006e41b2029c00720da015c39b805320cd015e02f906100ae000c82d80091e6a00cc003906d0dae24ec42f80611ee6419c28c8f990b0e41c482485150c3a40ea030c00720da000c82d8935227a2d14833405f8006416c0048f35000e400c836405780123cd4003906d0006416c02f80572006418202fd067000e41b442f893b00a61cda02bd06720a6000c82d80091e6a00cc003906d0dae14643ea8f991fea161c83886fd0f4a1cd429189351ee644f402b906b21222a2c7e6903b04ca2f9a02bc0091e6a001c836800320b617bc7c9897d0d8e40ec5f38283003307ac7e640098012015c5c9400980ae001c836801920c21c04004903b0006416c17582ef205e414c02f8f451ffe178202fcff500d2001c83680031492416a02bc00720da015c02ed02f05aa412202bc2bb0032002481d8071000e41b4001804520920b7c065905320d61394859812f087e17441fc85fd19090066004903b00e2001c83690490032015c16a80cb008a40ba02bc009207625f400c85ef00ba4abc5e28057205e011488a891102360ab44ae828880af0064004903b00e201749688fcd178a4abc4be85ef2092015c7b9804113da414c8b38b7880bb00648248009207625f4003906d1c2a386417582ef205e414c02b8f7320ce1edc2f581050006416c01f800720da1b5c89e916506aa467413c85ab1f9a0ed410482370335015e00189b120b5006682480092076000c82d805705760bac817801920d6000c82d80570576002481d82eb205e0bbc829909d1f9a001c83690491b9e25f402e89ff126a09cc39b405d8006416c83582eb205e0bbc829937320e60aec01f804b00e209942fd85a70b4a00a4064805d126a4594059906f080e3fea02ec00720da000c82d92e90e6e41c43d7840720dd015e824906b0096002481d897d0baa373c03882650006416c003906d0dae385470c92af178a0fbc26580bd01760704712895d02363fd42fd8f9900c2169c84180291f9a0d5c090404b800e41b4001905b0082010c0228f731f9a40bc2d781da80770ebc9f640358086174c01481610bf50026003906d001200c61649048805b18648354009a092002483090670017001c836800320b61b5c47b4009a092002c0048f988017000c82d800720da29448334009a092001c83687030006416c36b858720e244643d380011f59001e003903b035a002c01680091e6a000c82d86ed008a456c830803120d6159401a8fcd0076083427280bd0e9a41cc036871113763e6448490708077002479a803120d648bc7fa85650016001c81d9053084a0fd4624403580123cd4018906b245e3fd42b2800b005a001c81d92e120a610941fa8b7f058a4122018c0091e6a00b48ad906112fe098c00580072076000c82d860300763f34970933f006241cc2ea85fd0dc216b44a4806f02be0e4448280e9227a00d201dc0091e6a00b48ad90610016001c81d800320b6479c482913d108900d61298f728063414c003903b00123cd4016915b20c21c3c4bf86c5094e002c001905b1c324cfc83985ad03d23fd410d89b326462d62005c02d0006416c005906b0a7e419a016c0091e6a001c01a903a801714a4005902f0dda00b48a19060805b000c1d1400b805a414c294800320b6002c001905b007e001c81d82bf00123cd4039871524524b449188ff51f9a41cc0f0815b0b663832016c007207606b40048f3505f6000c82d86ed2562002e06390608013000c82d877f000e40ec018800920a6000c82d80072076002c0258fcd00ae40bc17b802d00ba284436e803a80af017437282c11421012e0049053000e40ec97081ac8077058c837402d800e40ec0168031858e4122016d07100160024829800720760174016902f25c23f34978885721fa00ea005c007207606b40058ff50012414c003903b00ba000c82d803325c20bdc7e681df20920b1c049885910ae44f487e89bb0e5e41cc83888d902c63dcc221906e80170024829906b000e40ec91490610016) (ReplayFast.packedGroup 6 0x436416690b881571a4c0558c991062326a165cc1504e50b262b1806d23ee15f2162c25315d107be587801683b3076478b8f2703de3cba160c6770f42304a041c33f0582020a161cbd100260672160c3450de60cfa15fca87107e2a9a139c69301961a2415693f50ede09dc3a98dd322ea09ca15ec62910a50ae64b58f4a856312cc1c382b0856b0ad44208839107e333a15bc7950ff10ab61568c7f1076320215acc83106a31fa158ccf718250ab641f884119950a8634493f4853f1e443ac42998d0e452c3c685ed0b11018634380610523014c28f8588851b0c3c3b24283873a0e1c1cb8b7684f3197432f8b2a8127188c2cf809310a509ce3b786870f1a1ff477585890a3e14848cb82791ba609ca13cc62d105a134c0468d4d0e863e8213bc78d1cb903de07b8d9f135509c60e58270806b066c7e190630b2a00d213ac27504ee14bc37f4277a0ba15247954275a0aa415c29e8f2884e715f4988834284e300fc128426f844e37a2028c04700a20842134c42d19f1094612880e50015057e338815e84cf01d48ab40c584ce031461f4267818a2b6c21d8c1884cb317c21a8b0084c7307c64087d918d5094e3b88769002d09460058a3f019909360df824c849f2c0c3098cb2849b06dc0054237954e20ec550423596ce20ec5b24221955220c4553421b96d220c45b34215836e05e4109412f825e2aac41d8aa4825f20c441a8aa2823b047457f883b16090476418883515f903ce5768cb681c309bc138811c807b225c4458e8d0e190036268830b095603cc006812f007a038402c400d836605e4006420b892e08c204fc743013e506a079c4ab01e507a607a9136823b07a408e418389a635e205ec68f1f5219c405e8a4d03062e82104d2712819081606187e5208d07fe41d831483fb255c0d641fb902e45da0f6c27b21d907ae0b2800a823b047435b41e9823a212a0a4c0870291078e33087d91e95078625c81a702da42da0a2cf1f0289077e17c87c683b7199451a41d78ede35820e4c5070af507061d3840083631f9483441ad996e06b465d883f18e106b665b81ad033232ea0d6cecb034b32ec4188cbc833320ec65c4193820612f404283830291063e44b889910ea23541a6418381c601620bbc0f92321001e144938f000d0546057815082e31faca0341698e821f1a0b0c68f0232163a074c6250cda03a20afc68b0446335c32c85030b4e00fa04fc0a906ca027c00540938b3e335c2318093232103d607180f50015056e7a78fb1026a432a04ac4d50129056606482111b8e010400540bd823e02f208ec159023a20c450e4159943a288c08e883f1076285476589fc827b169c0e2817f2149037e12f80970452089c6fb811501bd04ce0ac81318222042c005412f89a200f412a412382220722090c0731fc217fa08ec957141d041e14a8404820b4a4c2c38c4e81d3427c2cf8229044e03a40df8521275503a6014800b0a0e173206fc5070015036640f83ef01b102e602380730171036640287ed0001035e07180f500e6002a06ac085087a07e2068c68d1bf5032e5b980cb107e20e466840cb96e632044188c82818f132c9fb40c5818a10c421a8c1e818b2b5c2168ade80f301e491b40c3985e32a43ec8cc4817b1a3c338803f017a11f423a918b00d243a205ec2230c421962059c76f226502ae0558c9510763282055c835105e324a050c06b0542479a01ac03501422ab40b98ae0814305ac0b78b2c806b2c6c569816d184500260048034813b00241b7409b80121e0204bc0090f6902560048748812700245f34091801229ea047c009014102360048c1680ff00245c8407d8012102203dc009130501de00480de80d30024277406580122d22031c00911c90186004875a80bf00243e6405d80122bc202dc0090f3d01660048acc80af002454c405380121e0a027c009151d012e0048122807f0024546403d8012047201cc009032500de0048766806700243c24031801229ba014c00914bd009e0048a4a80430024074401f8012290a00bc0090d9d002e014800980121afc13286cd04c6008400f84a31cd61d7406882690016030422a824f0fc600c437a86670d95002e010801f09460024735875d01a209a412793a70042007c251800900660aec27184c308be4aa435f8017004e1b34005403381820082018c20d0d4900260188033274e0022019d0eb003d00c64df8021003e128c735875d001e09a401880cf12be4e4c27184c7143626a43868889133627d44d790f51c0e2882010c9fb05fa0082005c199001500c61338263255a007a017c48d07fd00b623d8653105500660778d5680171f841f1400999c600844fc40079302013c2e84005a7764fc441240038606011417f4001800e41b4001905b000215048334001a09200b40008f350006416c019800b1276217c4748f99126a44f4002903b04ca0024003906d0dae419c2b58141168a161c04880951ee641c402d861d1fea414c5f38018801b19548c5400b800e41b4139800b20d600b4003906d0006416c974907100023cd401986d70e661c04830906702820034048885910b644f447188010b56166c3498eab03ba04c2006c0591349002e003800300020024301856e800b000c82d80011e6a00cc003906d0dae22b2000d067000241bc824800520760034817804504c6001c8368703005a))))) (q (q (q (ReplayFast.packedGroup 6 0x94a1d4c3a7052a2b3c0d783a8875f4f1c1c9814e87570454293431f863e32da079c1dd01e50c3e23c830f01350dbe1d5836f18060e045d143ab97e231dc1c28b8681cf19f407343a38022065a079cd7101e50e86343824d0c010cf633c833c86e71e441b9439f912e0ee47bf432b875e05f49d94255871a0dec5ba41c383363f0a091c4cd024609540e18152843302c43178218864f0c9c66341c3838601da193c80515b20002116c4af091e136c476821d04590c7e3078c90845b05ac1d388cd111608bc11683c5079218fc193831f06550e66346811b148d0e4693f8428837306e4052839080bf343402f41bb861606ea0a6c14d061a0e4e08a800a837321b46698479036606e402c8021278d0e466698119036606e41bfc02102990d8e2488362860f0c1c1b841bb994a06ec2688117036606e40a1802102a10dde04c800a84f743d432041c784f6115c0e3436f87320e245ba430d861a4f1a1b6d2c70d4a1e348a58ec10d4e1f1408a91788693130c3c783490d390dae07e815486d3187c475836589620e041b243678fb216d21b2c43309b50d8e6a2843925f90d86258842d074e27c40124357887a0d3a1aac431069f0d3c51a40918d721e1c0484025891e12c40124353911224644104351a09e0b8a1a7c16b1b110d361bc8e3086934e64060847108220dc219ec1ab0fda387219dcb4110622d0a19bc7d91f450cbe7d18c6a860712dc20141f58c1a07d217ecfe7187d050e08b814319490be6021815685a301bc0aa41f7810a10dc0fb42c38d262f6c168425d84ba0b0a174c2e906450bae5f0883117bd0ba63c88e9085bb1a4c06541ff8f1607fa086c10d0226002a13ec67704f90a7e08d829e85b33a443ac40f9834e12e407c42d197c6058c5ee42cf901a3c1a165c84f04690b265ef883b17b10b0e666883b19a10af625092c2856b3b2c072427d8c261ea2139c21d2816126c1b1425d906a20c46654107886e041a12bc379220508fe3b68cfe83ff1cec3e240cd99120332036c4ab00d903662ea80d883db205c11f41a1855a06820c8c2b509cd058e3ce81fe82b700d40fe41218aae048205cc5570171051622987e4827b123c1ec407f8eae01fa099c49b065d04c632f869a82130e046ad40e78982039a07cc16b216d039e28b868721ea25c4125824901fa068c577933b0eea38b430040db907e3032068c43b091a0092066d2d515cd02ee26a81190f1a17d4068407b823221b4669846d08f207140e5807b019a08e40188043029d0286345813d0142039c06d81310062095a050c68b027a02ec09980310262028205dc4a9032208e2050d0f908f20332033c067149d020e09d8f2680eb2f0c1184035806a0ba411040058d12463c002403584e64eb401a406d90aa03e4041403584e6128c05d814500da1dbc3e3803502120b2201ac06d028a1dbc3e38741017609cc25180610b4a00d44bc82bd00ea398201ac03504e601b47658323028a145c05d876f0f8e421c29484a301ca0214165821b1cc23c947918f2b00ea0e0c38782dd034e0282072cb0110622c0a036c0bb02b601b40408035054e0b8c1c1814504e6128c72e8f8902c625e43148235059e398407286771c521cb422a86990599058e251830282b700d415382e30706051472e851705b24484178414584e600d405d82d1028a1dbc7658ea30f121f1c1918f890e9a1bb40ad8916828b09cc01a80bb05a2128c3a782a705c60e0c0a28c8b27ce1f7205dccd7006a02ea0a2c6870d260bc417c8cf119de0e8431c8c891e9103960b182c8806b09cc9c9803501fa09cc251895f01ca397428b8c1511721dcc0a2872517ca3be425681ed04a31dbc5a841ed966a495489185fd0c060bc411a86770496225c87a888b12521a6c2cb8b3f089230d20a2c4a310aa03e416184532176444a072c273094603943b787c701820bdc3d140e5806a1a1c139869305e20be41658c431df233946738337074218e4797403584e63be4128821b19ae1a1c251803508b243ac26f847908f611f413e83a1166a09743b787050f8e38ec0f6858b019e03943a186c526221f94290800b00c223142f6814502b71654176414582b6380c17683390a8e051212ec21b01560b7c2ca861105820ce201ac27306761a4c1398ef919ae1a1c25180ab05e2185c06084e321d6114c23d847d074218e401a425184e63be466b86870946257c15d8225098e25e4875825d09be0bac39281c503960cdc128827d1b3e0c1c243876f074202ac59a859505f90cee3b787c71392030219ccc0f1062303219bc61705d90cb601b887086472ebc4188bac8643093415e43178eae1c443dd879a860701b405b810900250b3e8cb82ce85fb0c0c4188b43181e087417e4303968230e433a8cd085fb20344188c3b18c22d0c22483a7093212dc1b142f985e2021c179cc9710763272178cafb10762c0216cc62905b10bb664f883119390bae58088312281093e12788311602184c65842e99df209ca0a2cc1302060512171cc0d1076302a16fccb1107632ba153cba910762eb20f7c30b224a09f415381ef00950b7678d8feb058e3fa216dc8150c69059623f8165147d0b662b685690dd646ca16bcf89194d0b5635d875081772b0c3438d2d008228bc05d42d19c8e25e405f41c7932e444a074c68701d100ee0e3803a859f47dc19f42cda186) (ReplayFast.packedGroup 6 0x2c4440815701fa033c1259271041510ce12883d287e31dbc59b83f080434a4c930811103660084a02410988b6042220ec76f166e10da1c9c0dd07250c862d383208813196c2044405892e18ea1f3c4b309b50f3e1e781a087bb0f7459443df8baa0bf21d7c83b109105a63b5816881e731ec07943a587a6237a19bc661066d03360668614844f19b4113408d8baa02321bbc115083902463608090861b07740c1405f876a017a049c3b50125037606e830c831f12dc0c74009a5a2002219ec62f09fe422c1058167019e0a2c66a86ef06790a2e3178cd508c616843f14055a4324e244bd828905164004003805500221ae4a3d40df8016037a1afc38f20350cae33b90a71a89085e07e8775272d083e2168c5e82f3181465740198d5611c439081791f5203bc47f93c7075e023c00c419f842e083c317819e836b06d4195405580aa4e1413a433d9b724532113c2270b460ada187cbdf107e2f02104c2091b15099663981af188108be1ef8aa683ef0d7c56f41498b2a05220c1c1f7076a017c349822f0306032a117c3b527b6017a0fbc3b500be413c12e41c9967e20ec5a0419598ba20ec62f41718236335a0a4c405026102de33690c10af21684013406d861601b2038c071016d043e24d865f045d017e132805f01ca3b2c178400b8cda045408780770392002a02fc2650942111c049840702c6099418784bd11f22264443889712ce222c0d4860d0942175434981d500be097440282c302e219b40fb81950676197c0a48637202e403c3f68cd10e1a127c68880cf02ce15fc3ae876f103a0bac3e9837906360c8c1d283e68293197c12e814923221d8417541f7844207dc392832282e3097425e88f91132214444b888b035218342ea86930c6604bc19e8cd112b20cec9e68d8f04420bac1be900e80bf3b2c2ea830f035205c433684c9102a07546d9868d27ae1e543c9805f105105c626484bd05be05c430442b7902a1a3432c426584ca0adc1afc83f16010ade56f8265855a024c2038163056e0d7c258843b11f2225c4458265107e0f747588cb084cb10ec3068fd102ce198c41f869301960ef413242b7856e0d7e2ea8693047e032a15bc43b097a31ac30487eb0d26452c06541d790e620820a4c0f103ad024e0fe808d8126426c04640df82aa054c055c09900ed024e04682b701264f3420380ab21de0af4072833b0586052432f81d1112e222c06f80cf01e241f417540df8cda1a1c8ba890b0af61d74279800f01be0fb481880630f89052687793cd0cee039419d812f029210cc175894d111243d48c682c398c220c462f4149a79a0cec25e867719ae03f4125889711162534175843f17c904be6588831196502ae25092c304b9024e0468407015600d420384bd0cee3b2c097809305d6088407282ed06fa040c0a4412f9d960884765812f0cba196c658412f8cee368c44d88c3006a040c25e82eb049e047422287751cba0bb208ec37d242902ae1bb8035097a19dc08e812f1b46040c161889b06120df4461835f0eea397405581498b2a05221bbc035097a19dc11b82c927c6368c081830906fa21ba1b4c0a506ed0c3e13c8234856f02340b1823502c609e6765821a811b023413c883f197509e60468c70847f1e346bc868d005a162441284cf03da3522046c441055a101c22186930196463c11f8279107e2c5462f8eeb0f1a452c6bc82b701fa1fac3f98479004e0da43b287bd175a1d0c04642798d26032c25e867704f22ca45e08eeb0f1a452c6bc82b701fa1fcc23c802704961d943de8897011a222c3758b5b20f908fe253815b274a03c411f830e803319c400c80ef278911162ca82c088871a4c0658689102a19c41118eeb0f1a452c2f985888883058c21d443f88f211b49d2815a88772d5c41f8b66886f03c448e83f088670fc40ad44298cba197c585442581e20d0a20ec68727d11066078891c881b1d3c79044098c22165434d440781b60b8c1fccecb0671036e06d8bf482c70fe40b182e2880b44e4a0643f98ea60fe2085c10b18010fe60b18338821720140008c0f0fda2fba02cd2612526042c02c80a503661a4426a8e8100ee055a1edc6c31a050bfe41d8c3882c7058c427840682c70fe40b183db182a307a0b1c16307f229fa0b1c3f908320bfc0b18409252603f458f840d0592101461b416387b61a4c7718c1d02c6308220cc3f9080e10567658400881b1a4c0b18c34881330ec41a8c34880f0fe41ed8c1e880330ec4188c3885ff0e2c1be8bb880070bfc0018ab487cf114c1f343f987f2100426a85dc880b165c3d8440386fa0e2c5ec440187f21d4c15643ff98e2182c633413386120df409943fb87da16221fcc693116a032a0b0c2250d1e0fb40b043d786fa0f5a1faccd705d904ce3ae813285f30fb4574858f0b1201e43e0409581de1c8417c809487e703c4a0283d287e303c43b7902b0cfd0fb63c481ed00a60fa601385051dbd0f8e41f8c3887c3010490743db89ae1a4c1ed43df97be50345a043dd907e2d021edc1a107b31d4c06543d7861204ca1e9c0f10ede269c33f43d18966236a18dc21f097220345678897111621d418d870c879f36ac06543cd81de50121e4c4b306c50f163c7882709a603049618471277249ec1b841eb814a081c0f543bfa7aa4e143df43bd899e35e40d043b988ce3b9a1d8cb3703da)) (q (ReplayFast.packedGroup 6 0x1e90c93890475001602a8005012a009409e802504ba001400384c9228e4e4c01280d901360bc40e48689032a112441483a7086222243f588d111a608d42fb926105c6068c181402580aa001404a810f004a00ec02a80d1034900ee0128151000a050c9c980e500aa06949e6833b0892222446090f502d6125c10e80950d26077c19c82eb06123bf416184c312be503c226846f08e611d410d8677097a092412581a306ee1a1c12f80fd083e108c2c7824f0336162c14982ab0fee1dd401d924306ba009c03b8f5c82a3203c4068cd08287001c0028055012a043e0128400812b4f6c0494007800e03040024007876a0254003845f013709748c780d8800f0014227809508560ed412e82a7032a13241d38ef9228e0b240e4826d01b2101416f8625000e026a06cc0550332015465d409588560ed4002809501b2117c9e683d3074a503c8c7833b05d60394191821b0cbe09b4224816b1dce19dc8118889111a119c34c90f5110e092c0fc80fd01160fd206cc005012a2c4421583b5004a0c8c16183a7279a0f4c1d2833b05d609b4202812f0c4a026e81286992045025602a80250349016624a826d087a0f2a012cecb000b1a4c065869303420154002883f004a031406c8cba804b001424683b5107e015465d82a1231e036c62f84b1085a026c5ef830906f60094475805908763bc413d4059800a015441f8cbb0542036c1da918f18be10b404d8bdf06f6016404a81f7045a0f7204dc28d087e0f4c33f827f0135001602a810f00aa31c48c78c3f000a0f740a181f70892222487a81d102a1050e00283dd00aa31c415080db231e30fc25b83a7076a205402c843b22963bac14c80e904ee1b9c13187e518d632d45a58f750655001602a8c71231e30fc15080db102a088c04a843b000a07dc13e825f18d500168c782a1076a0f3422d800511762e2a087c0c518e20366150809281a3046c3af40758932043a02ac07500aa097202fc5d50d2618cc0bc83b505e21f9416f816b1fc61f646654055a09e036402a805f00ea034417881c905c604f432f8797059504f617f8c34821f0de40a1405580aa01d412e4055821e20ec06c939300ea132488d813d1b0208d41718c39097a01543468bc505ae162a09ec0d90992446c087883b187201d406c887727260444171410f80ea097406c80750992446c61a807501b2063c64582e3109e08d425e909505924e4c15380d1039211bc22784c9223619cc13680551e7a4074665832f0346281400e80110132067c206405580ea425464582c927260a9c06881c908de113c88d86730842107c3f581a3027a092416f88971116043c0b3821905e61d3c02a8902831f01d406c884f1816132488d939300ea30d4088c2a7046a04440ca414384da0c2440684b7074e10bc9ec881b078d04f61a98d44822310bc0eb40d9855a01d60888075275a044403a80d101b21834765833b0cbe0c342008a3502d604f4444888d058643d44438117043606a412381f506ae03f4215832323d611c43f340d9822201d40c780d100ea0444262867304620cec07282eb0586197c06093932136126c06c939908560c8c200847104da0e9c6688143080a086c09784b9086e0c6c1768055203508c60688075022217546aa8dab0d3a1fac38988070f9608c40ea8ab1156e2b1c168867315b6125c1d384b9035e2eec58090b706360f048084231a7260f120c7cb1106920392088c075056a077c03a82b5082a01d415a818f02220fe403a80d120ee1e5c765833a8223034403a82b5031e18341188279056a104c0b1811106760bac060865f146a05ac215844d111a0e94191888704da07e480d82c705c24064a199026846301d406882b5031e08c420a835b0352183483b82cf16320d545f742cfa0ee087c25e879711f22c945a08b13059e225a1adc60d08522c2409e8b52856b426c02f418f80ea063c58880e5098635e20c7c075056a063c03a80c108564e4c2ea840105860c8c118821b03ae042a1a7cacb10622b22197c4bd101a0874124839f216d08c6427807483af12f41d4418f9d9601d2048c3df190501d63498075019500be56781af043e1234017842d074e063a03ac07503060244062c3e3183d0246068807503ee05440d4860d07ba197c0c18797069e036c062869d0f1e02443fa81ab804e1f0a0a8c753087504f60d58354824716741b34075824601d441f8693065e01d4068805908760f74248883f0cbe0874567889721ea222c475823106ca033c5d6815101fa04f46838bde827b2b3c87a88eb1136230c44e81af09660dec1848025027a0d6c3218e6707ee1a642f240759a0e1a4c03a83bd187d01d6068805908760f7432f81af159e225c44c888b10a201d406783ab2322075c63543ab8baa1a343c6914b1dd6162438f83aa865f0ef462f4123a09e036a068c0d104ba312c15680d18d260344077d3cd019503460918c4b01de025406d843b097a110c00c805f03ee10cc47c90f511d60cbc41f8c3901a22f7a197c43b097a07dc47c8897122a464460f826318da0cba221c095189610ec09185d50d26006402f81f70c6e323c0d483bd0885111e633883f1939110e0ea80c508ba4052091d04f024511061b9811b0f221634440897c8247120c16e4117822e048a168c18315ad077e078876f0cfe0f4c0ef8156822304441688bf6886f) (q (ReplayFast.packedGroup 6 0x30c03784a527d6003475e80c700ca03941c78324801b03ac03780db0baa003400780ff800a0c9a075c93f01b503960028ba481b7012c037809501aa036a070c00518ad036e00280cb079e1a7462b83fd16bd03561de80ca818f00145e9409f8f1e134c1518451018e3b541b887fb0622027c18940c5800a2d7a037d3a700dd02f641e8c3480df01bc05980b7800a006c54e40b3800a30ba037c0bd00dd029e002831480df4e9c03780a709ae032a037d3df000a2d7c03780a700ca001426b8499076a301404983bd171d029e9d3804b000a12942ea893f25860c9a04dc00515c902560028fae81270e1c2588cf71b1502360028c0480df4e9c02d406d800a32a2032c0051539018e00283c280bf0014663405b800a3312025c00518f100ee08d927302e20ddc44840358ede2ba2016c2290255003e18584a3099220543468c51230e1e6409389550c5a07bc4a88065082e1dc40534005805a003c01d8005009610ea002c005005b012c1564005800a003e02582dc800b413c007800500960afc1218407005a1654223868d0f1a162434f8fa10aaa4512016c00500960afc6098677005a43ac1ee402da1ea24a4002815b00960afc32f8131012a18142238005006a012c3b78ae9196220fc52a400fa09e001402582bf001e031433b8693012602342038c131132214402f86990d1a1e348a5823f077a162401687eb0dc63434285805b0bce178c33881af0b3a0f740368bbc80bf012c0078407018a060c02f83dd030e12a46e5800500960afc0a383e51781017e002804b057e003c20380c501260824187404b80960974264805f2236060a02fc04b001e04f2025c04b2136060a025cecb001e100201dc00f1b56058a007c00f00760972007c03b0d26032c007803b025e012c03180e500de003c01d80e5025e017c1da86930676066c3c88e910c72177a031d393009700ec002804b02b60bac191826d04420e3c02f83b50f220efc80d404b801e00ec097804b06464e4c072806300df3b8c1dd821b04fa0b0a031c00f007604bc072816f0d2617543198605076a070a025c00f007604bc30280050442017c02580e502de0354441888521ea245419b80e119a1012e007803b025e0014110805f098a451c19d804b1a8a0bac44780d3071e22fc075875d1b09003e01d86930196017c241800f01b64eb402f404b80be128c002815b00763054645821b06760b0c32f8acf112e222c10580cf0165003e02581fd00be167c336875f0f2236143e2875d0ed63944007806325b5012e025803b0676017c05b806f0076026c44490f501c303944a18129043502de037867300be00ec1758b0306765034306816b111a052444382ed01aa0ba2025c0b700760cec418865f00de017c01d83b5000a08bc445892b012a0bb40b4828b031a05f43c8834700960b6205bc03b067601bc32f805f00760baca05888b112624ac4b7809505da2ba431784ff03fe1d7405b87d31e96334206dc03b05b9017e01d805f05b903664078efc80bf00ec02f80d90671017e875805e81b301bc02f84a501b2257c771803b05d6086c161837d043e12f460983a7112e37bc7bf40d980be3b8c02f806f00760bac191821b092a09b46098897117a3cdc1a6409b8cbe00eca058449069d025633985950c161a6a02fc06f00760ed400286930676125c19c80950436089404d80e5089205ac44788bf00be07f40ad868b05d60df418480d307ae0ca43ae826d06461f0c3e383ed0e8a093c0cd86391fb9017e224888d110e05ac01d860d00be03542ca832305da1d1412887c702660baa04dc03b0676125c10e8c1505d6503418488891da20b0c0a88efc812b197c01d80051826225c445940b0892351417580e5025e056c32f803b076a304c44b888b067a0bb4305844480df00ec002822080db0824a068b6317d1015603781d2807700ec34981a1209e015202fc60d0ce61f5a02ac0551dc600ec0e48005046e464c3ba82e300be06540368ef9059101b625b83a7092e0874a0680d306120df4444888f1dfa230445f86431022204c08e835d065203f407f810104c20a5c32680e10346057202fc0551dc600ec0e48005046e1df48c987191b02463c3fa82f103fa183433987d70b2a0bcc02f8ae9058a1d741eb82c880bf001411b82f10c1a072433987d70b2e0ed40cd805e80ab132401d8005046e08d402a815b012a0bc403686970b2a0bcc346904f10520b8c3f584bd0f2e18240e4817705bd01b6002823702b6183433b87d7039221540b3891f032a0eec153819305c601b488f4095800a00ec11b823500aa056c33b84c9209e0b8c609809503921384463844f0221025644b888b000a08dc32f8d45012a082c16f8595019e46441794095a1ea24a444b888b076a197c0988d450c160b7c19e82f280ab00ec11a82c906a2001411b8c13020612f444d88c31c7e047201dcecb0ea600ec0fb8005057e10ec33b904f01b6368c44b888b08920f743388d7908da3d6201dc753000a0afc40a8693087619dc6bc904f22960ef425680db0fd6368c87a8929012a00ec2238595081231ac07481fd07fe0154160403b800a0afc21d8693077a413c06d80950cee368c44c88d522961fac61f803b17161d147054095907e123410782b080ef123421c839709b5015631e865d04ca179201dc42f0381009624684390e51) (ReplayFast.packedGroup 6 0x3b65ae80b680a30ccc0de8051037a119408f803f0b4e0c847d9851f281e26443e789911a520b542844025838223bc01240dd90ee213c3ce81908063037408c886d19a611e40e281cb00620a141bf405d9cfa129c076823902fe0e4c02e407380e6156c9b0405d829e129c06e89ad04720174039910a82df07c47f941538b3e169c0ce414d829a3d0c7a4414d8ca2151c29d90c881230bf40488c74829317745914147836e05f49f64127818e09b4059412182923b8c0bc409b82d625dc04d4015802a34c2016c225005904560538127106e0862078c0cd20d1036e02180411c85001e1ea800681af030c0d840a58946365a04dc3a702d6348a03ec095019635f403e409981ae00ba03ec0b70479002e113800b1dd500860c681a902f100662d393ed02ca11bc1a0400981ba03c404d841907e24f0404c80a5015e0da403e86bb0d860ecc2d4828f0e96053408a8019049a4fb4004931511fa036a00cc0dd27820da403e85a9102e03c4242841907e20294057809b0d760a3c08a865901320ecc0a686c90d86006429386a70042128c2e184dc822b0da42d480990766053405786c30d761d2c05286470d1a15ec28481b5250a240c0a383af02dd01f620c80f100fa094c6cd811480fb03749e08369015e029404c8419013603c435c828f024215ec284817d0b46054c03e87e30b9d054e2378e5882434f0405280af01361ae4147809901e2006406e864902420084251833f08fe11e426e814d840207aa090c51f07421c64728411581e212141d8825301e209942be409b81e2055c06e80f102a6046c0a681c7016202941b4841d04f23cb408a809b278615ec7cf86491f122e7c7a882032166426c118817a813703741b48f2d01e2054c20e80b1023605340e381b5044e093c3a7809b100a426c12a90dc822b03741b480f102a612142c281150cda168c2bd88b122d1045606e80f102a6045405883691e5a149c361814d038e029459084a7024215ec3248f51216631f20bdc25502e207dc0e881d70c0e0b320a6c0dd031605ec1b4814c84f303c42be8b37123a0996988842480e30bbc0384005800a3a22130c005063d09760028ad884ab00141b74251800a0952061c0050185093e0028334849700143154185800a0612124c00512c9091e0028f9a847f00145b0423d800a2e3a00dc005003508ee0028dfe846f00146a04235800a3492118c005194508be0028ac4845b00145d84221800a2b4210dc005180d08660028a9a842b00146604213800a2cea108c00517d9083e0028c448417001461e4209800a3162102c00518b507fe0028c8683f3001457541f7800a31a20fac00517f907be0028caa83bf001465641d7800a31ba0e9c00516a907460028c64839300145db41c3800a2b520dfc005185106ee0028c1a8373001461841af800a30ca0d2c00515f1067e0028aae8333001457b4195800a2bd20c9c00517a9063e0028bbe831b001455e4189800a2e720c3c00516f5060e0028b6c82f300145a34177800a2e0a0b8c005170d05be0028ba682d300145934167800a2cf20b1c005165d05760028b1c82b700145994151800a2e520a4c0051619051e0028ba28287001458b413d800a32fa099c005198504c60028cc8824f001454f4123800a302208ec00517ad04460028c94821f00145fc4109800a2f22019c03306260dd200bc8171032005a080c49125fa3ac205ec38507022a12041d03d01063da2017c00516710086025800f800a003c4ab8b39000a032c617802107323012010c005198a203410e8361021d003e0078021197a00149e78cb68043001405e800f02022f4c66381a1000a00bc5af81bb1b0200846028b8f18ae25840848ba4805f00140178c050f1e3a8a017c005198a2034017810f877a315a080c101021e20f40dc8bde821f003c05e8101021e04445ef8cd116ce1a0c08e93cb181904761c484b30d4232c46a2836311122eb487a80af06d62ed2088c83d0201043e41e8b40820302f4007810f020221dc0dc8be082030404665836d19a1040608086830d421a94301812306da32ba080cb69199a12cc0808baf02221104607411187020f2434086a11965043e59f836d168502f60078c39187602f4002836d185d0406a028b07019e03f438692711769003e007883317bd003e1f9881f001d03d600681fd0cd6035e0658005012a035c08790eb001a07f48c782a1171e044408080f50fca030c863411185f6116a087d0eb001a07f409380cb000a030c3f2811c81af00340fe8111021e08041068207026236f411e9403124211bc90593ed01ae17f2098c0cb000a030c3f290eb001a07f408ec689012a4fd408e412f800a0812087c00d03fa043c093c1890c4a04ba087c0cb000a04c409387e50186043c6484131801a07f414c8094825f3ea41088c6301c60932093c0cb001a07f413b8094823b04048234111801a07f408880f58312500c3128215042606fc07a41118196001406187e5001a07f48c78b8f20a1043e08781111eae152c7a941118aa21534871410f9eaa43942a790e0820700144788064820304040028d3c820300145418a6906f629e2075c0051921036e0028903174901be8328f330282411a006c00d220e02da007c00f00de20f44198ccc80df31fc4178c82801f332c6688837190100364ab8005185e001406d89850fca)))) (q (q (ReplayFast.packedGroup 6 0x115480080f700ca0f6c71380b100c246b2055c0f700ca050c1b4924101ee019405581438232080410393ed08de11dc271411981ee01940048118823b09b41c6901a823303dc0328119053e068208cc04b01ca020404680e1023a33a207bc14301ca00f408c8455007a400480d845501ed051607281272035050e00d845a817714a42884089811202ea099c607017504c629d80ba8253154405d400f89ae003a05ec383017904960a583e0824704b407a412189320ae2016c02d04b1007600e83a2823f1984332815a823b0944116838103050106020813c810f021c05d41018202161c3e24063872e0e6c1c18bf280831e740d0879d00c60af43ce804100b5046e0728119871e031a08bc4c317c9000e11280030d1e0be208ac08501c9044600d80b2821f03840ca84310165042606686390fca066c06180051fc5022e04580ba820315ac13a80ba81ef00f4078c12701c903ae31b8261209902ee4ab80ea800b00140cf81c302e607e2002c00501760572076c03d018d03a6074806c807b03c4053803d275a023201ecc151df203b402d805f018a12fc01e8be481e3002403240eda1d600ba068c97901fd02e63b682870fbe3e42052cd4512da078a050c3ef0f3a0d2c29482bb0e8a0a8c7b78f650e060a6c87e893309da4d8c7b1897b1ed5027661a8ccb0fb232ba04dc493093a063a04cc099037612440ae4099891a125c0b4407b811a0df4063407383a606ec0b48c5503ed016605a8944809f000c07f40159e4a00547dd403b82d6034c7dd8e851ecd00ce66693a118b9005e01d811700b2013c019805b002e2c44039802f0fd6199402f80c5032a19f426081db214622240d689710fee1ffc4118775035501ce87780b280b3013c00b84c50fe210441b9404fa1de018a020c3af027900ce06093ad098a451c588805b032a01cc01740318166065421e80e4802f00ec02d80c1089e065408b90ef00f602cc1d7804f03b6222487a80c500be160415981a301fa0104018813d055e0304226842b009e127c33290ef016605ac0ed888d119e039444788bf002e132c04c80c7024e016477387d3103611a438583310066033c3b5917481330abc265830b094602740fd832d0a3901ee02780c1089e4eb40ca8073a31e1f6c332844d085643bc05980e5018a06b409383b92145005e02780c100e6005c03690ef01861f94115844f033605b47e5401780e643bc06087e5009e08ac227819b002e01ec0b58fca80f71f947e5816d1855005e9d68073009e08ac060844f21de066c24f844d085601ec35280450c06005c615816d0f923eec1698fb6802f1f640b580171f6d01ee5cc87d916f901ce060844f00cf255c0ca404f809e00ee060844d089e046c01d86a523b649cc0399320808b0a2490c804502ad01861ed9230809f4f3401740418182113c87782a5022600c62658390802f2f3c1368c2a8007000c771801702be009e40a80ca80330adc065401780063b8c338807b0196243c0534003a81e01ec05380a100b6014409480170032000c1108143042207d41d384311bb1006601880ed098e1a2c3b780f70149000e07684c70d16462c00c801701da3b2c09480a1098e016c03d803100a21a2c0e28003019e009c2c5803f009a0104027856b0e8a0522027c19b0932013c31c814d00c2058a013c003019e072c03d812d01da02840188051002e066c00c8ecb0252016c24c85170bde39540278061033e009c0b14061843a05cc1198fdb1e323f74444854d0131013e0fc81ff004f001467a40038032000c03d80510afa009c00c80030afa071403d868b0b1600fc0238d20804f04b405c8d20800701ec09680ed0062014400b804f0252131c3458225004e169440485710aee01848a4851700620144076807b025a348405f86af00060514061904680c3009c2d2876b1d9616242c5935d062e0184271846f00ce1f943e840678be244fc061856701e101862d285d50c0244fc0618f81217a435c86d90d32022019c867404f8d16205c02780278ed60a44013404f8c96131c345857f0af2013490790f8802f1a2c112825f03da0fb42c4851f07d2005a00cc07b06fa0e0c063805b0142126407684c700620144121822509461dbc43880f704be0344027819b003a169c00c816504d601841a28121031a05dc067809a81db01ec06cc3d9014d0296068918a80c3128c58780a504fe0182068c1c504e102ee0b681be814300c40594099821e0444084820f0612036203dc03100ca037408c884f039a012c0508215041206e405d809900f6084c10e80d101da086c1b0819281430194427804b034220cc3a9805e806302dc43b80b700620282076ccd707e1028605080b7109e012c0d08129024620cc10d40a1816e0284427804b0232073411f805101da20cc06e8215042608240cc8193086a0dec080816103dd03b611f80dd02ce0694102811d026610d41bd810102c2077a04cc80f101a04c2028c97900a2189c19980ca80a31a944bc804b08ca249404c80ed00a20232076c099023e119204cc97916ba03b404c4051892203b4199897916ba01f402881bd0d1612c466e8115070e049426d88ed111602cc6a2806c824b49249d585d1241a161c374411f92f22d7419980ed023e04940148cdd00fa2494248814f096a02340598ced00d9053e2488123035e077c1c384b11ce9) (ReplayFast.packedGroup 6 0x29c006801f0d221354096807d207a30b47928dc32082016c091802f00c21c3406780590ede0d0c082812902620bdc82e401f824602640178091025a01f4053806101960ef402d823709b623b4445802105ca1c32006c0e50122012c00f800d019613540538003025a01f4a038df30fd60234088802501c1007e025800d02460244065812d013200bc03e80a700c20ef402d82370cca136c476888b05ca40da006c04b0122048c017812d003e026403e80af001a136c476888b00b6008649780c6803f04b403e80a700c213c4058400d8492000c11f4007a74e007c010812d000e003477183bb0071008601f93a7025a001c0068067010a07f40408ee3034607940c28021089a02f202bc1a9018900fe9d3812d000e0034033808501ca0eec30193a7025a001c0068067010e02140fe8ee3003600fc0bc818702ee19ec3d4824b02a100fe9d38ee3025a001c0068067030a0754043808100ae04d409d814100821d147c58f61007e1f1a02bcee3274e04b4003800d03aa06147f5403f8aea040201cc1d51fd605047f8401f825a001c006811500cd001e9d3801b000e004e4c2806e800f4e9c00d8007094a088c338898911ea054c00980870c46030c3f28e111011004e9d38194800f4e9c040812d094a3b8c02b8069000e077401f8b4d089a004c0ec807f039e007c00d80391e1500fe0038085274e0392003c057274e0204096807921d608bc4c48671098604b405b83bb0fe20634003803e80d302045614057894a3b8c11186870ce2262447a809300d2162c290851f00ae07a48ab815304de0b6c2fd8817100501a604a913701c6262425288f500d219c434382231f6624b432c40958126129447a8989274e04b405b815281274e9c4c28fd300dd01fe04080bd03ca05ba03cc00d089e106a039c67d00bd01be000812e806319f407c400589722daa001c003000a3b2c0204005877a000e03f80310006001201fc09f06bd00c603780b701963b8c0178065000a1d74039807927aa3b4401880f1203600fc02d80950126063204ac665092e076c773888f08d2031c45f80d3066101fe037809480f3045c06540739cf2032a037c84f01950016002809d02790016039806f1da2503c0024073a1de0182037cee300c3032c3a980a900b600240fe8061016a003401783bd016e01bc05280b280df02dc039820a80c3002426485dd00f2019405492c3018212940028061018601ba03cc0a90c6201e400480b701ad01e605481fd026601b2004cd7900b60024765809b0f1a1a340548753099e134c705858f0b1201e43a2807e800b030c31980bf000902be1de845a801f02bc0074009801202d605486330ea602d40ea81851fe602fe0798194816b3b2c1de40a98f1a1a242c4851f18221fcc0d540a580da09a4070409f831a070c136822e8113019405f80891e4d01de04f802e80d70324387806b00ee04aa04fc16b022100163f2800503363f8a04ec0a701ba0192049c1c3045e0aec13684f120360de41c78221002e0192031c31904e500fe0c3838f039100060008091027a0e540764001825a02d4048803d018e0244049808d098a11643f8802f01221164049803f00b6023426284df08e21fc404e892f111243d400082a103fa2b3c0704001911243d44458091007a0004123806300be02942c087eb1c3e097201fc093013a0244046803f076e027c02f40a58cfa25d444b8823042e0aca04ec0010189024e1be80ed012303a4048813d073a012a048c12d016e000404880cb012607f4025869d016603141fe80e081270a840654091807e027c0654063823e203409680b7005e031c03680b3018a03840528247074e0332006c00d03f901460618092807f04b405a4033a38e4192000c03f0066037c9d1868504b6189c6e184c709aa000201fc6a501bd00ce06f803301824e8c12d875300a20006402810b00020e1c048403381be03d412d806300a207f4019926103664e8c4b092930d0a00fc05482810d420274037c7e500dd00ce07a80df274617540194063825a0a0c03140f584b630542018c0b072a2eca06fc25b01be00f4074c08d070e012a06fc25b00f5027604e839d04c500ce402800101220e7401940cd863a09ca05ac0e500ca0e5c1c780ed0095018605a8060817b3c9c82681e71fd902ee06680c30fca18e483440b181e24072044c089010e0632049c7e51e65023e0c483d102f101fe072804b011a03841b280c50cae06b203bc34b053a22cc47380ba80c701dc0318a57017a29c2031c06307162dc203bcb8900c62a82030c20d0d4a01847688061089602cc030844b089e01dc05880f500ca10ac106820101ca0264103804b005e03141cb84b30792136c03688ed036a222c047822915d2464427f846319aa26dc0f686ef00fe056434a407780c2113c2258027001e019407a8077281e039402580b3005e03141cb83c901d101de030844b089e003c07a809900ca080421581fd01ca012c05980df24c2031425980930cf601dc04688eb21ea2e6c07e91870d1a1e64213859081bf018422780ca815720cc02d400f81ca003c030844f231e032a007c0610896113c02580b3001e2404800811d018d018610680e501ee01940588119007a115480080ab00c21f940618127035a01b409990aa80c303dc0328061040e083496b85a301bd01860728119007a)) (q (ReplayFast.packedGroup 5 0x3143cb81ac800f002402d800b0986451c01780b3162206540ed8889000e017c34390f50002019415980e7021203f404b8ffb09120fb2008c001279a0192005c04b0156017c004c00100ca002c004400d86d643ca003c0c50007001c001804e800f000443b806480030034008800300023be40274001800e00bc05380110006016c332880d0036004c0008195022201ec0878dab00be038406385db09760e9c0314013814e00347658011000600340688014802300340089393001a006c0088001007a04bc2788144802306540068013022e0042009c0190236004a00cc195001a39e4008c00702220044017805b00be031401880e0802b006c0038195022200bc096803b018d004e003819500ee006c088802f025a00ec00a8085030500460538ecb0019001e006801b002600342528af3014e003425292c3044603fc3438007002214841fd4011894a06040f44007801a129496180ff0036043c0038ee3025a030c3f2812f00a202ec83290510066036c03885170272117c81c905f1f2e0aec051806a801b003400d801101aa1172008c0a70042004413b80ca8023007400f80a7025a0184008866f0446003406c819500fa07f40d48fed00aa168c00c4021825a00340ca807d01d6009c0088223014e097c030401f81b2031200ec12d001a036400d819500fa029c030801d08c20224793808520963a9c0c3817102f204dc24684b307ce023c475862321ea091405e401d825a00340ca801d010e3c9400890eb02050076561812d001a006c05387451a4200742c987c7014d0076182830108ba102c15182a9081e00b2008c01d15860074006801b0022029c0ca80d9025a01dc00f84610042065c011845d17a21e4475c8cea803b003400d8011014e065406c812d00ee007c2308021032e008c00e845d005e4acc0128bd10f223ae407d80c701a60282012c0a7001a065406c812d00ee007c00d84610022008400e92b300c234b401a8e84804304b401080871e2e43fc7dd8f8302723f02010c12d0e8a3f040128f1701463eec09f81391eb63e0c09291f70ede4c72008c00d0036007c230819500ee008400880ad1f823c5c012c1411f750046053812d00c216ac00681950036007c23080210056004415d8077010e3c5c17a82fb1caa011c7db8fc51f763d6c7df86d909fa4e02010c0430092348200fc00d032a01dc096807d1f7a007c02480430105007e006801b025a036403e819500ee3ef400e87e91fda007c010805703f90086053877300c1007e096808718a5003600d804b0122048c017801f00b604b403e8099004a23b44458021001a032a012c00309b60f3c11a400d8122) (q (ReplayFast.packedGroup 4 0x2c39280e4801b038400180c500be19f40f0806c80170aec00380c701960024070800527b602349dd82568013001c00180c5048e087c07080cb000a1dd402d800100ca02cc1d3800b005e199400881952726030401e800f01ca10ac063804502aa055c03a826d26ba0324046901b2732044c23780090052004c3e9805f001a06b431281470ba201340864013893220341e3831d0241002606187e50de90016003805b101a000403280030f8a002406580c501c2087c1238013032a069c00280e50e4a02cc1d38011005e451c24184790182023417d82f702aa172c07e80c71efe225c4c3805e802301cc07c4005800e002402d801301961f1439387c3057600549ed808d27220d6415d80cb0292065400a823b01c2000c062875d01fa006c00c87d3002200bc24f86650482001200dc0e1032a005406593db011a0a5400180c5034e099c7f44019800201949ed808d052a0aec0ca83eb04d605d40ab8081000a0b9c45b8898802f0304065401585762c8c0654013800e002400180c5048e087c07080cb000201943e1875d0f8a016c406909b2726030401e80b3001e031c0aa815709320e9c6b280cf01ca01d4136808d152a1314183400b800203bc0324007801643bc000806500162c4402d81950986451c01786650166005c0468003000e) (ReplayFast.packedGroup 2 0xc334800080071a04000c041000a1e34005800900020194001805d005d000e003805b000a1e44046800b01c2000c06280cb0012426c0ca81a7001a005c215845301ca003c1d687eb020e235c44e858100bd003e3c4803700a61f1c3a080b9011607ca005c0cb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33307 : (runProg 6 (evenMask 217) (s33307,get4 s33307 0) p33307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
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
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h16 h60 h64 h80 h88 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s33307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3046 u124 124),Z7314,(R u1 Z3 1)⟩,⟨Z599,(R (R Z4578 u60 60) u124 124),Z599,Z599⟩,⟨Z1382,(R (R Z5574 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2241,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2241,Z2241⟩⟩,⟨⟨Z141,Z3430,Z7499,Z141⟩,⟨Z923,Z4839,Z923,Z923⟩,⟨(R u93 Z1494 93),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6494,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z306,Z3641,Z306,Z306⟩,⟨(R Z1038 u88 88),(R (R (R Z5054 u60 60) u124 124) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1750 102),(R Z6000 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2578 49),Z6668,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z492,Z3996,Z492,Z492⟩,⟨Z1206,Z5357,Z1206,Z1206⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6170,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2815,(R Z6979 u88 88),Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3216 64),(R (R Z7402 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4726 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1408,(R Z5606 u126 126),Z1408,Z1408⟩,⟨Z2269,Z6362,Z2269,Z2269⟩⟩,⟨⟨Z176,Z3489,Z7532,Z176⟩,⟨Z962,(R (R Z4898 u60 60) u124 124),Z962,Z962⟩,⟨(R u93 Z1527 93),(R Z5788 u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6536,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z342 103),Z3729,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1107,Z5132,Z1107,Z1107⟩,⟨(R u103 Z1809 103),(R (R Z6042 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z511,Z4126,Z511,Z511⟩,⟨Z1226,(R (R Z5405 u60 60) u124 124),Z1226,Z1226⟩,⟨(R u109 Z2115 109),(R Z6204 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z7085,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3284 64),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨Z722,Z4768,Z722,Z722⟩,⟨(R Z1437 u60 60),(R Z5661 u126 126),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2304 45),(R Z6420 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z193,Z3536,Z7615,Z193⟩,⟨Z992,Z4953,Z992,Z992⟩,⟨(R u29 Z1569 29),(R Z5864 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6574,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,Z3813,Z372,Z372⟩,⟨(R Z1143 u88 88),(R (R (R Z5190 u60 60) u124 124) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1830,Z6086,Z1830,Z1830⟩,⟨Z2666,Z6815,Z2666,Z2666⟩⟩,⟨⟨Z548,(R (R Z4304 u60 60) u124 124),Z548,Z548⟩,⟨Z1323,(R (R Z5461 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2177,Z6252,Z2177,Z2177⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,(R (R Z7459 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4796 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1465 u124 124),(R (R Z5706 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2335 45),(R Z6458 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z281,Z3591,(R Z7800 u104 104),Z281⟩,⟨Z1008,Z5014,Z1008,Z1008⟩,⟨(R (R Z1655 u80 80) u128 128),Z5966,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6616 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1186,(R Z5305 u126 126),Z1186,Z1186⟩,⟨Z1859,Z6130,Z1859,Z1859⟩,⟨(R Z2755 u38 38),(R Z6924 u104 104),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨Z568,Z4406,Z568,Z568⟩,⟨Z1353,(R (R Z5507 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2209,Z6288,Z2209,Z2209⟩,⟨(R (R Z2993 u124 124) u126 126),Z7273,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3050 u124 124),(R Z7320 u88 88),(R u1 Z9 1)⟩,⟨Z606,(R (R Z4682 u60 60) u124 124),Z606,Z606⟩,⟨Z1388,Z5580,Z1388,Z1388⟩,⟨Z2246,(R (R Z6328 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨Z160,Z3451,(R Z7505 u88 88),Z160⟩,⟨Z930,Z4861,Z930,Z930⟩,⟨(R u93 Z1498 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2420 109),(R Z6502 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3647,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u29 Z1044 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1762,Z6008,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6692,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z498,(R (R Z4040 u60 60) u124 124),Z498,Z498⟩,⟨Z1210,Z5369,Z1210,Z1210⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z6178,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u103 Z2819 103),Z7054,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3260 u128 128),(R (R Z7406 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4735,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,Z5633,Z1412,Z1412⟩,⟨Z2277,Z6378,Z2277,Z2277⟩⟩,⟨⟨Z181,Z3496,Z7546,Z181⟩,⟨Z970,(R (R Z4902 u60 60) u124 124),Z970,Z970⟩,⟨(R u93 Z1532 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6544,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3758,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1116,(R (R Z5145 u60 60) u124 124),Z1116,Z1116⟩,⟨Z1818,(R Z6054 u88 88),Z1818,Z1818⟩,⟨Z2640,(R (R Z6783 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z519,(R (R Z4178 u60 60) u124 124),Z519,Z519⟩,⟨(R u93 Z1281 93),(R (R Z5412 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),Z6216,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),Z7091,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3320,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z4774,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1441,(R (R Z5669 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u109 Z2314 109),Z6428,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R Z7643 u88 88),(R u65 Z221 65)⟩,⟨Z996,(R Z4964 u126 126),Z996,Z996⟩,⟨(R u93 Z1583 93),(R Z5868 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6584,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3823,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1147 u88 88),Z5217,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1834,Z6094,Z1834,Z1834⟩,⟨(R Z2676 u124 124),(R Z6822 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z555,Z4318,Z555,Z555⟩,⟨Z1330,Z5468,Z1330,Z1330⟩,⟨Z2182,Z6260,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3384,(R (R Z7471 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),Z5733,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z6464 u88 88) u104 104),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩⟩,⟨⟨Z285,Z3613,Z285,Z285⟩,⟨Z1017,Z5036,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6624 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1192,(R (R Z5311 u60 60) u124 124),Z1192,Z1192⟩,⟨(R Z1866 u104 104),(R Z6138 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u102 Z2770 102),(R (R Z6935 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z575,(R (R Z4458 u60 60) u124 124),Z575,Z575⟩,⟨Z1357,Z5525,Z1357,Z1357⟩,⟨Z2217,(R (R Z6298 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7294 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 (R u29 Z3124 29) 45),(R Z7340 u88 88),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),(R (R Z4700 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,Z5588,Z1395,Z1395⟩,⟨Z2253,(R (R Z6340 u16 16) u80 80),Z2253,Z2253⟩⟩,⟨⟨Z164,Z3456,(R Z7510 u88 88),Z164⟩,⟨Z934,(R (R Z4865 u60 60) u124 124),Z934,Z934⟩,⟨(R u29 Z1503 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),Z6510,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z331,Z3690,Z331,Z331⟩,⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z6018,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z4062,Z502,Z502⟩,⟨Z1214,Z5378,Z1214,Z1214⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z6188 u88 88),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u103 Z2823 103),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3267 64),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨(R Z695 u16 16),Z4741,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1416,(R Z5645 u126 126),Z1416,Z1416⟩,⟨(R Z2289 u124 124),(R Z6402 u88 88),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z185,Z3503,Z7554,Z185⟩,⟨Z983,(R (R Z4918 u60 60) u124 124),Z983,Z983⟩,⟨(R u29 Z1555 29),(R (R (R Z5850 u60 60) u124 124) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),Z6554,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z356,Z3773,Z356,Z356⟩,⟨Z1120,(R (R Z5154 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1822,Z6062,Z1822,Z1822⟩,⟨(R Z2650 u60 60),(R (R Z6787 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z536,Z4254,Z536,Z536⟩,⟨(R u93 Z1293 93),Z5426,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2152,Z6228,Z2152,Z2152⟩,⟨Z2856,(R Z7129 u104 104),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3333,(R (R Z7441 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z767,Z4785,Z767,Z767⟩,⟨Z1447,(R Z5696 u126 126),Z1447,Z1447⟩,⟨(R u109 Z2320 109),Z6438,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z255,Z3572,(R Z7653 u88 88),Z255⟩,⟨Z1000,Z4974,Z1000,Z1000⟩,⟨(R u93 Z1593 93),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,Z6594,Z2522,Z2522⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3843,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1155,Z5253,Z1155,Z1155⟩,⟨Z1838,(R (R Z6110 u16 16) u80 80),Z1838,Z1838⟩,⟨(R Z2680 u124 124),(R Z6856 u104 104),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z559,Z4348,Z559,Z559⟩,⟨Z1342,Z5499,Z1342,Z1342⟩,⟨Z2186,Z6268,Z2186,Z2186⟩,⟨Z2942,(R Z7203 u88 88),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3393,(R (R Z7484 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z901,Z4815,Z901,Z901⟩,⟨(R u93 Z1486 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6472 u88 88),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩⟩,⟨⟨(R u102 Z289 102),Z3617,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1024,(R (R Z5044 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5984 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6638,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z476,Z3880,Z476,Z476⟩,⟨(R Z1196 u88 88),Z5329,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 Z1967 102),Z6146,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2779 102),(R (R Z6943 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z585,Z4476,Z585,Z585⟩,⟨Z1362,Z5537,Z1362,Z1362⟩,⟨Z2225,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2225,Z2225⟩,⟨(R Z3023 u60 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 (R u93 Z3151 93) 109),(R (R Z7398 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),(R Z4716 u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1403,(R (R Z5595 u60 60) u124 124),Z1403,Z1403⟩,⟨(R Z2263 u60 60),(R (R Z6344 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z172,Z3463,Z7520,Z172⟩,⟨Z957,(R (R Z4891 u60 60) u124 124),Z957,Z957⟩,⟨(R u29 Z1507 29),(R Z5784 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2452 64),Z6520,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R u103 Z335 103),Z3716,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1096,(R (R Z5112 u60 60) u124 124),Z1096,Z1096⟩,⟨(R u103 Z1797 103),Z6030,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R Z6752 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,Z4106,Z507,Z507⟩,⟨Z1219,(R (R Z5400 u60 60) u124 124),Z1219,Z1219⟩,⟨(R (R Z2053 u38 38) u39 39),Z6196,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u103 Z2833 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3274 64),(R (R Z7420 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z718 u80 80),(R (R Z4748 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1424,(R (R (R Z5650 u60 60) u124 124) u126 126),Z1424,Z1424⟩,⟨(R Z2294 u124 124),Z6412,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z189,Z3512,(R Z7571 u88 88),Z189⟩,⟨Z988,Z4942,Z988,Z988⟩,⟨(R u29 Z1565 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z6562,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z363,Z3797,Z363,Z363⟩,⟨Z1138,(R (R Z5184 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1826,(R Z6070 u104 104),Z1826,Z1826⟩,⟨(R Z2654 u60 60),Z6803,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z543,Z4266,Z543,Z543⟩,⟨Z1310,Z5439,Z1310,Z1310⟩,⟨Z2170,Z6242,Z2170,Z2170⟩,⟨(R u64 Z2860 64),(R (R Z7189 u16 16) u80 80),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R Z7450 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4789,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1456,(R Z5700 u126 126),Z1456,Z1456⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6450 u88 88),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩⟩,⟨⟨(R Z270 u38 38),Z3581,(R Z7667 u88 88),(R Z270 u38 38)⟩,⟨Z1004,Z4997,Z1004,Z1004⟩,⟨(R u64 Z1624 64),Z5958,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),(R Z6606 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1167,Z5271,Z1167,Z1167⟩,⟨Z1852,Z6120,Z1852,Z1852⟩,⟨(R u113 Z2720 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z563,Z4366,Z563,Z563⟩,⟨Z1349,(R (R Z5503 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2193,Z6278,Z2193,Z2193⟩,⟨Z2965,Z7224,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3413,Z7492,(R u65 Z127 65)⟩,⟨Z907,Z4821,Z907,Z907⟩,⟨(R u93 Z1490 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z6482 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u102 Z293 102),Z3633,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1031,Z5050,Z1031,Z1031⟩,⟨(R Z1735 u38 38),Z5992,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z486,Z3988,Z486,Z486⟩,⟨Z1202,Z5342,Z1202,Z1202⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z6158,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R Z2808 u39 39),Z6952,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z591 u16 16),Z4534,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1370,Z5546,Z1370,Z1370⟩,⟨Z2237,(R (R Z6312 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3042,(R Z7308 u88 88),Z3042,Z3042⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3047 u124 124),Z7316,(R u1 Z4 1)⟩,⟨Z600,(R (R Z4580 u60 60) u124 124),Z600,Z600⟩,⟨Z1383,Z5577,Z1383,Z1383⟩,⟨Z2242,(R (R Z6322 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z148,Z3432,(R Z7501 u88 88),Z148⟩,⟨Z924,Z4854,Z924,Z924⟩,⟨(R u93 Z1495 93),(R (R Z5751 u60 60) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6496,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨(R Z1040 u88 88),(R (R Z5055 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u102 Z1751 102),Z6002,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2579 49),Z6676,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z495,Z4034,Z495,Z495⟩,⟨Z1207,Z5358,Z1207,Z1207⟩,⟨(R u103 Z2020 103),Z6172,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),(R (R Z7038 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3237,(R (R (R Z7403 u16 16) u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4727 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,Z5610,Z1409,Z1409⟩,⟨Z2270,Z6366,Z2270,Z2270⟩⟩,⟨⟨Z177,Z3491,Z7533,Z177⟩,⟨Z967,(R Z4899 u126 126),Z967,Z967⟩,⟨(R u93 Z1528 93),Z5838,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R Z6538 u104 104),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z343,Z3732,Z343,Z343⟩,⟨Z1108,Z5133,Z1108,Z1108⟩,⟨(R u103 Z1810 103),Z6046,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2617 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1227,Z5408,Z1227,Z1227⟩,⟨(R u109 Z2116 109),Z6206,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,Z7086,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3317,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u65 Z63 65)⟩,⟨Z724,Z4769,Z724,Z724⟩,⟨(R Z1438 u60 60),Z5666,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2307 45),Z6422,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z194,Z3540,(R Z7636 u88 88),Z194⟩,⟨Z993,Z4956,Z993,Z993⟩,⟨(R u93 Z1580 93),Z5865,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6576,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3816,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1144 u88 88),(R (R Z5191 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1831,Z6088,Z1831,Z1831⟩,⟨Z2667,(R Z6819 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z550,(R Z4306 u126 126),Z550,Z550⟩,⟨Z1327,(R Z5462 u126 126),Z1327,Z1327⟩,⟨Z2178,Z6254,Z2178,Z2178⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z7195 u16 16) u80 80),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4799,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1469 29),Z5711,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),(R Z6460 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u102 Z282 102),Z3593,(R Z7805 u104 104),(R u102 Z282 102)⟩,⟨Z1009,Z5015,Z1009,Z1009⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5968,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6618 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1187,Z5306,Z1187,Z1187⟩,⟨Z1860,Z6132,Z1860,Z1860⟩,⟨(R Z2757 u38 38),(R (R Z6932 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z569,(R (R Z4410 u60 60) u124 124),Z569,Z569⟩,⟨Z1354,(R Z5508 u126 126),Z1354,Z1354⟩,⟨Z2210,(R (R Z6293 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R Z2994 u124 124) u126 126),Z7275,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3051,Z7323,(R u1 Z11 1)⟩,⟨Z607,Z4692,Z607,Z607⟩,⟨Z1391,(R (R Z5581 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2247,(R (R Z6330 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z161,Z3452,(R Z7506 u88 88),Z161⟩,⟨Z931,Z4862,Z931,Z931⟩,⟨(R u93 Z1499 93),Z5774,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2421 109),(R Z6504 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z328,Z3649,Z328,Z328⟩,⟨(R u93 Z1070 93),(R Z5071 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z6694,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z499,Z4045,Z499,Z499⟩,⟨Z1211,(R (R Z5370 u60 60) u124 124),Z1211,Z1211⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z6182,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2820,(R Z7060 u104 104),Z2820,Z2820⟩⟩⟩,⟨⟨⟨Z35,(R Z3261 u128 128),(R (R Z7407 u16 16) u80 80),Z35⟩,⟨Z671,Z4737,Z671,Z671⟩,⟨Z1413,(R (R Z5635 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2279,Z6380,Z2279,Z2279⟩⟩,⟨⟨Z182,Z3498,Z7549,Z182⟩,⟨Z971,(R Z4903 u126 126),Z971,Z971⟩,⟨(R u93 Z1534 93),(R Z5845 u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2491 49),Z6546,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z347,Z3759,Z347,Z347⟩,⟨Z1117,(R Z5146 u126 126),Z1117,Z1117⟩,⟨Z1819,(R Z6056 u88 88),Z1819,Z1819⟩,⟨Z2644,(R (R Z6784 u16 16) u80 80),Z2644,Z2644⟩⟩,⟨⟨Z522,(R Z4182 u126 126),Z522,Z522⟩,⟨(R u93 Z1286 93),Z5414,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6218,Z2136,Z2136⟩,⟨Z2850,Z7092,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3325,(R (R (R Z7436 u16 16) u80 80) u104 104),(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z4778,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1442,Z5693,Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z6432,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R (R Z7644 u88 88) u104 104),(R u65 Z232 65)⟩,⟨Z997,Z4965,Z997,Z997⟩,⟨(R u93 Z1590 93),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),Z6586,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z380,Z3824,Z380,Z380⟩,⟨Z1148,Z5230,Z1148,Z1148⟩,⟨Z1835,Z6096,Z1835,Z1835⟩,⟨Z2677,(R Z6823 u88 88),Z2677,Z2677⟩⟩,⟨⟨Z556,Z4322,Z556,Z556⟩,⟨Z1333,(R (R Z5470 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2183,(R Z6262 u104 104),Z2183,Z2183⟩,⟨(R u113 Z2921 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3385,(R (R Z7472 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z883,(R (R Z4810 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1483 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),(R Z6466 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3614,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1018,Z5037,Z1018,Z1018⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),Z6630,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z471,Z3876,Z471,Z471⟩,⟨Z1193,Z5313,Z1193,Z1193⟩,⟨(R Z1867 u104 104),(R Z6140 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u102 Z2772 102),(R (R Z6936 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z579,(R Z4462 u126 126),Z579,Z579⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨Z2220,(R (R Z6300 u16 16) u80 80),Z2220,Z2220⟩,⟨Z2999,(R (R (R Z7295 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3125 29) 45),(R Z7341 u88 88),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),(R (R Z4710 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1396,Z5592,Z1396,Z1396⟩,⟨Z2255,(R (R Z6341 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨Z165,Z3458,Z7513,Z165⟩,⟨Z936,Z4867,Z936,Z936⟩,⟨(R u29 Z1504 29),(R Z5781 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩⟩,⟨⟨Z332,Z3691,Z332,Z332⟩,⟨(R u93 Z1083 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z6020,Z1789,Z1789⟩,⟨(R u113 Z2603 113),Z6729,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,⟨Z1215,(R (R Z5379 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2047,Z6190,Z2047,Z2047⟩,⟨(R u103 Z2827 103),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3268 64),(R (R Z7412 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z696,Z4744,Z696,Z696⟩,⟨Z1418,Z5646,Z1418,Z1418⟩,⟨(R Z2291 u124 124),(R Z6404 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z186,Z3505,Z7555,Z186⟩,⟨Z984,Z4927,Z984,Z984⟩,⟨(R u29 Z1556 29),(R (R Z5851 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2496 49),Z6556,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z357,Z3793,Z357,Z357⟩,⟨Z1121,Z5173,Z1121,Z1121⟩,⟨Z1823,Z6064,Z1823,Z1823⟩,⟨Z2651,(R (R Z6790 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z539,Z4256,Z539,Z539⟩,⟨(R u93 Z1299 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R (R Z6234 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u64 Z2857 64),(R Z7145 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3335,(R (R Z7442 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z768,Z4786,Z768,Z768⟩,⟨Z1450,Z5697,Z1450,Z1450⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z261,Z3574,(R Z7657 u88 88),Z261⟩,⟨Z1001,Z4981,Z1001,Z1001⟩,⟨(R u93 Z1594 93),(R Z5907 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),Z6596,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3847,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1158,(R (R Z5255 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1846,(R (R Z6112 u16 16) u80 80),Z1846,Z1846⟩,⟨Z2681,(R Z6860 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z560,Z4354,Z560,Z560⟩,⟨Z1344,(R (R Z5500 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2188,Z6270,Z2188,Z2188⟩,⟨Z2946,Z7206,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R (R Z7486 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z904,Z4816,Z904,Z904⟩,⟨(R u93 Z1487 93),(R Z5741 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z6476 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z290,Z3618,Z290,Z290⟩,⟨Z1025,Z5047,Z1025,Z1025⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6640,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨(R Z1197 u88 88),Z5330,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u102 Z1968 102),Z6148,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2782 u126 126),(R (R Z6944 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4500,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1365,Z5538,Z1365,Z1365⟩,⟨Z2229,(R (R Z6306 u16 16) u80 80),Z2229,Z2229⟩,⟨Z3037,(R (R Z7300 u16 16) u80 80),Z3037,Z3037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3169 64),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z618,(R (R (R Z4722 u60 60) u124 124) u126 126),Z618,Z618⟩,⟨Z1404,Z5603,Z1404,Z1404⟩,⟨(R Z2266 u60 60),Z6350,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z173,Z3464,Z7522,Z173⟩,⟨Z958,Z4894,Z958,Z958⟩,⟨(R u29 Z1508 29),Z5785,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),Z6524,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z336 103),Z3719,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1098,Z5117,Z1098,Z1098⟩,⟨(R u103 Z1798 103),Z6034,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,(R (R Z4110 u60 60) u124 124),Z508,Z508⟩,⟨Z1220,Z5402,Z1220,Z1220⟩,⟨(R Z2055 u39 39),Z6198,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2835,Z7082,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u64 Z3278 64),(R (R Z7421 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z719 u80 80),Z4752,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,(R (R Z5651 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2297 45),Z6414,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z190,Z3527,(R Z7572 u88 88),Z190⟩,⟨Z989,Z4946,Z989,Z989⟩,⟨(R u29 Z1566 29),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6564,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3799,Z365,Z365⟩,⟨Z1139,(R Z5185 u126 126),Z1139,Z1139⟩,⟨Z1827,Z6074,Z1827,Z1827⟩,⟨Z2660,(R Z6806 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z544,Z4274,Z544,Z544⟩,⟨Z1316,Z5449,Z1316,Z1316⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,⟨Z2867,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7451 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),Z4792,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1461 u124 124),Z5701,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),(R Z6452 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z275,Z3582,(R Z7675 u88 88),Z275⟩,⟨Z1005,(R (R Z4999 u60 60) u124 124),Z1005,Z1005⟩,⟨(R Z1627 u16 16),Z5960,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2527 49),(R Z6608 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3855,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1169,Z5298,Z1169,Z1169⟩,⟨Z1853,(R Z6122 u88 88),Z1853,Z1853⟩,⟨(R Z2731 u101 101),(R (R Z6902 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z564,Z4374,Z564,Z564⟩,⟨Z1350,(R Z5504 u126 126),Z1350,Z1350⟩,⟨Z2197,Z6280,Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R (R Z7230 u88 88) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3417,Z7494,(R u65 Z128 65)⟩,⟨Z920,(R (R Z4823 u60 60) u124 124),Z920,Z920⟩,⟨(R u93 Z1491 93),(R Z5745 u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z6484 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z294,Z3635,Z294,Z294⟩,⟨Z1035,(R (R Z5051 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1736,Z5994,Z1736,Z1736⟩,⟨Z2575,Z6660,Z2575,Z2575⟩⟩,⟨⟨Z488,Z3990,Z488,Z488⟩,⟨Z1203,Z5347,Z1203,Z1203⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),Z6160,(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R Z2810 u39 39),Z6953,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z593,(R (R Z4542 u60 60) u124 124),Z593,Z593⟩,⟨Z1374,(R (R Z5548 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2238,(R (R Z6314 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3043,Z7309,Z3043,Z3043⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3048 u124 124),Z7317,(R u1 Z6 1)⟩,⟨Z601,Z4588,Z601,Z601⟩,⟨Z1384,(R (R Z5578 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2243,(R (R Z6324 u16 16) u80 80),Z2243,Z2243⟩⟩,⟨⟨Z158,Z3433,(R Z7502 u88 88),Z158⟩,⟨Z926,Z4855,Z926,Z926⟩,⟨(R u93 Z1496 93),Z5768,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z321,Z3644,Z321,Z321⟩,⟨(R Z1041 u88 88),(R Z5056 u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u102 Z1755 102),Z6004,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2586 49),Z6680,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,⟨Z1208,(R (R Z5360 u60 60) u124 124),Z1208,Z1208⟩,⟨(R u103 Z2021 103),(R (R Z6174 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z7039,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3258 u128 128),(R (R Z7404 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4728 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,Z5611,Z1410,Z1410⟩,⟨Z2272,Z6368,Z2272,Z2272⟩⟩,⟨⟨Z178,Z3493,Z7534,Z178⟩,⟨Z968,Z4900,Z968,Z968⟩,⟨(R u93 Z1529 93),Z5839,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6540 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3733,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1111,(R (R Z5135 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1811,Z6050,Z1811,Z1811⟩,⟨Z2626,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,⟨Z1254,(R (R Z5409 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2121 109),Z6210,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z7088,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3318,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z64 65)⟩,⟨(R Z745 u16 16),Z4770,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1439 u60 60),Z5667,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2312 45),Z6424,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3542,(R Z7637 u88 88),(R u1 Z195 1)⟩,⟨Z994,Z4961,Z994,Z994⟩,⟨(R u93 Z1581 93),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6578,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3818,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1145 u88 88),Z5198,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1832,Z6090,Z1832,Z1832⟩,⟨Z2673,(R Z6820 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z551,Z4314,Z551,Z551⟩,⟨Z1328,Z5466,Z1328,Z1328⟩,⟨Z2179,Z6256,Z2179,Z2179⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R Z7196 u16 16) u80 80),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3375,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4800,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1470 29),Z5712,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u102 Z283 102),Z3594,Z7820,(R u102 Z283 102)⟩,⟨Z1010,Z5016,Z1010,Z1010⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z5970 u16 16) u80 80),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2532 49),(R Z6620 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1190,(R (R Z5307 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1864,Z6134,Z1864,Z1864⟩,⟨(R u102 Z2763 102),(R (R Z6933 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨Z1355,Z5516,Z1355,Z1355⟩,⟨Z2212,(R (R Z6294 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R Z2995 u124 124) u126 126),Z7280,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 (R u29 Z3115 29) 45),Z7330,(R u1 Z12 1)⟩,⟨Z611,(R (R Z4698 u60 60) u124 124),Z611,Z611⟩,⟨Z1392,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1392,Z1392⟩,⟨Z2249,(R (R Z6334 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨Z162,Z3454,(R Z7507 u88 88),Z162⟩,⟨Z932,Z4863,Z932,Z932⟩,⟨(R u29 Z1501 29),Z5775,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6506,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z329,Z3651,Z329,Z329⟩,⟨(R u93 Z1076 93),Z5083,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1786 u39 39),Z6014,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2590 49),Z6696,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,⟨Z1212,Z5376,Z1212,Z1212⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6184,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z7068 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3263,(R (R Z7408 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),Z4738,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1414,Z5643,Z1414,Z1414⟩,⟨Z2281,Z6386,Z2281,Z2281⟩⟩,⟨⟨Z183,Z3500,Z7550,Z183⟩,⟨Z979,Z4911,Z979,Z979⟩,⟨Z1553,Z5846,Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z6548,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨Z1118,Z5150,Z1118,Z1118⟩,⟨Z1820,Z6058,Z1820,Z1820⟩,⟨Z2647,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2647,Z2647⟩⟩,⟨⟨Z524,Z4214,Z524,Z524⟩,⟨(R u93 Z1287 93),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2150,Z6220,Z2150,Z2150⟩,⟨Z2852,Z7093,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R (R Z7437 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z749 u16 16),Z4783,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1444,Z5694,Z1444,Z1444⟩,⟨(R u109 Z2317 109),Z6434,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z244 u101 101),Z3564,(R Z7645 u88 88),(R Z244 u101 101)⟩,⟨Z998,Z4967,Z998,Z998⟩,⟨(R u93 Z1591 93),(R (R Z5870 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2519 113),Z6588,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3825,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1149,Z5242,Z1149,Z1149⟩,⟨Z1836,Z6106,Z1836,Z1836⟩,⟨(R Z2678 u124 124),(R Z6826 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z557,Z4326,Z557,Z557⟩,⟨Z1335,Z5472,Z1335,Z1335⟩,⟨Z2184,(R Z6264 u104 104),Z2184,Z2184⟩,⟨(R u113 Z2933 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R (R Z7477 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z894,Z4813,Z894,Z894⟩,⟨(R u93 Z1484 93),(R Z5736 u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z6468 u88 88),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩⟩,⟨⟨Z287,Z3615,Z287,Z287⟩,⟨Z1019,(R (R Z5039 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5980,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6632,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z472,Z3878,Z472,Z472⟩,⟨Z1194,Z5322,Z1194,Z1194⟩,⟨(R Z1869 u104 104),Z6142,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z580,Z4472,Z580,Z580⟩,⟨Z1359,Z5527,Z1359,Z1359⟩,⟨Z2223,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2223,Z2223⟩,⟨Z3018,(R (R Z7296 u16 16) u80 80),Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 (R u93 Z3147 93) 109),Z7346,(R u65 Z21 65)⟩,⟨Z615,(R (R Z4711 u60 60) u124 124),Z615,Z615⟩,⟨Z1400,Z5593,Z1400,Z1400⟩,⟨Z2257,(R (R Z6342 u16 16) u80 80),Z2257,Z2257⟩⟩,⟨⟨Z166,Z3460,Z7515,Z166⟩,⟨Z941,Z4885,Z941,Z941⟩,⟨(R u29 Z1505 29),Z5782,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2440,Z6516,Z2440,Z2440⟩⟩,⟨⟨(R u103 Z333 103),Z3708,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1091,(R Z5100 u126 126),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z6022,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z4094,Z504,Z504⟩,⟨Z1217,Z5398,Z1217,Z1217⟩,⟨Z2048,Z6192,Z2048,Z2048⟩,⟨(R u103 Z2830 103),(R (R Z7078 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3272 64),(R (R Z7417 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z714,Z4745,Z714,Z714⟩,⟨Z1419,(R (R Z5647 u60 60) u124 124),Z1419,Z1419⟩,⟨(R Z2292 u124 124),Z6408,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z187,Z3506,(R Z7567 u88 88),Z187⟩,⟨Z985,Z4932,Z985,Z985⟩,⟨(R u29 Z1557 29),Z5853,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),Z6558,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨Z1127,(R Z5176 u126 126),Z1127,Z1127⟩,⟨Z1824,Z6066,Z1824,Z1824⟩,⟨(R Z2652 u60 60),(R (R Z6791 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z541,Z4258,Z541,Z541⟩,⟨Z1307,Z5433,Z1307,Z1307⟩,⟨Z2159,(R (R Z6236 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u64 Z2858 64),Z7174,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨Z87,Z3337,(R (R Z7444 u16 16) u80 80),Z87⟩,⟨(R Z771 u80 80),Z4787,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1451,Z5698,Z1451,Z1451⟩,⟨(R u109 Z2323 109),Z6442,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z268,Z3575,(R (R Z7660 u88 88) u104 104),Z268⟩,⟨Z1002,Z4986,Z1002,Z1002⟩,⟨(R u93 Z1595 93),Z5954,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),(R Z6602 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3849,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1160,Z5263,Z1160,Z1160⟩,⟨Z1847,Z6114,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6866,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z561,(R (R Z4358 u60 60) u124 124),Z561,Z561⟩,⟨Z1347,(R Z5501 u126 126),Z1347,Z1347⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨Z2952,Z7208,Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3401,(R Z7489 u88 88),(R u65 Z125 65)⟩,⟨Z905,Z4819,Z905,Z905⟩,⟨(R u93 Z1488 93),Z5742,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z6478 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u102 Z291 102),Z3620,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1029,(R (R Z5048 u60 60) u124 124),Z1029,Z1029⟩,⟨(R Z1733 u38 38),Z5988,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2556 113),Z6648,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨(R Z1198 u88 88),Z5335,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 Z1969 102),Z6154,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2787,(R Z6947 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4502 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1368,(R (R Z5539 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2235,(R (R Z6308 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3038,(R (R Z7305 u16 16) u80 80),Z3038,Z3038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3183,(R (R Z7400 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,Z5604,Z1406,Z1406⟩,⟨(R Z2267 u60 60),(R Z6354 u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z174,Z3465,Z7524,Z174⟩,⟨Z959,(R (R Z4895 u60 60) u124 124),Z959,Z959⟩,⟨(R u29 Z1509 29),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6528,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z340,Z3725,Z340,Z340⟩,⟨Z1099,Z5122,Z1099,Z1099⟩,⟨Z1799,Z6036,Z1799,Z1799⟩,⟨(R u113 Z2614 113),Z6766,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,(R (R Z4112 u60 60) u124 124),Z509,Z509⟩,⟨Z1221,Z5403,Z1221,Z1221⟩,⟨(R u45 Z2084 45),Z6200,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R Z7083 u88 88),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3279 64),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R Z720 u80 80),Z4758,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1427,Z5658,Z1427,Z1427⟩,⟨(R u45 Z2298 45),Z6416,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z191,Z3528,(R Z7575 u88 88),Z191⟩,⟨Z990,Z4947,Z990,Z990⟩,⟨(R u29 Z1567 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R Z6570 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z366,Z3800,Z366,Z366⟩,⟨Z1140,Z5186,Z1140,Z1140⟩,⟨Z1828,Z6078,Z1828,Z1828⟩,⟨Z2661,Z6809,Z2661,Z2661⟩⟩,⟨⟨Z545,Z4298,Z545,Z545⟩,⟨Z1321,(R (R Z5451 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2173,(R Z6246 u88 88),Z2173,Z2173⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z7191 u16 16) u80 80),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R (R Z7455 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z776,Z4793,Z776,Z776⟩,⟨(R Z1462 u124 124),(R (R Z5702 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2332 45),(R Z6454 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z276,Z3585,(R Z7676 u88 88),Z276⟩,⟨Z1006,Z5007,Z1006,Z1006⟩,⟨(R (R Z1653 u80 80) u88 88),Z5962,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R Z6612 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z429,Z3857,Z429,Z429⟩,⟨Z1170,Z5303,Z1170,Z1170⟩,⟨Z1854,(R Z6124 u88 88),Z1854,Z1854⟩,⟨Z2734,Z6910,Z2734,Z2734⟩⟩,⟨⟨Z565,Z4382,Z565,Z565⟩,⟨Z1351,Z5505,Z1351,Z1351⟩,⟨Z2198,Z6282,Z2198,Z2198⟩,⟨Z2982,(R Z7231 u88 88),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3422,Z7495,(R u65 Z129 65)⟩,⟨Z921,Z4828,Z921,Z921⟩,⟨(R u93 Z1492 93),Z5746,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R Z6486 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z300,Z3637,Z300,Z300⟩,⟨(R Z1036 u88 88),(R Z5052 u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1737 u38 38),Z5996,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2576 49),Z6662,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z489,Z3991,Z489,Z489⟩,⟨Z1204,(R (R Z5349 u60 60) u124 124),Z1204,Z1204⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6162,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R Z2811 u39 39),Z6956,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z594,(R (R Z4543 u60 60) u124 124),Z594,Z594⟩,⟨Z1380,Z5567,Z1380,Z1380⟩,⟨Z2239,(R (R Z6316 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3044,Z7310,Z3044,Z3044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3049 u124 124),Z7318,(R u1 Z8 1)⟩,⟨Z605,(R (R Z4662 u60 60) u124 124),Z605,Z605⟩,⟨Z1385,(R Z5579 u126 126),Z1385,Z1385⟩,⟨Z2244,(R (R Z6326 u16 16) u80 80),Z2244,Z2244⟩⟩,⟨⟨Z159,Z3434,(R Z7503 u88 88),Z159⟩,⟨Z927,(R (R Z4856 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1497 93),Z5769,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6500,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3645,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1042,Z5068,Z1042,Z1042⟩,⟨(R u102 Z1756 102),Z6006,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2587 49),Z6690,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z497,(R (R Z4038 u60 60) u124 124),Z497,Z497⟩,⟨Z1209,Z5368,Z1209,Z1209⟩,⟨(R u103 Z2022 103),(R (R Z6176 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z7050,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3259 u128 128),(R (R Z7405 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4734,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,(R (R Z5614 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2275,Z6374,Z2275,Z2275⟩⟩,⟨⟨Z179,Z3495,Z7537,Z179⟩,⟨Z969,(R (R (R Z4901 u60 60) u124 124) u126 126),Z969,Z969⟩,⟨(R u93 Z1531 93),(R (R Z5840 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),Z6542,(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1114,Z5143,Z1114,Z1114⟩,⟨Z1815,Z6052,Z1815,Z1815⟩,⟨Z2628,(R (R Z6782 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z518,Z4174,Z518,Z518⟩,⟨(R u29 Z1255 29),(R Z5410 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z6212,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z7089,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3319,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z4772,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1440,Z5668,Z1440,Z1440⟩,⟨(R u109 Z2313 109),Z6426,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3545,(R Z7640 u88 88),(R u1 Z207 1)⟩,⟨Z995,(R (R Z4963 u60 60) u124 124),Z995,Z995⟩,⟨(R u93 Z1582 93),(R (R Z5867 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6580,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3821,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1146,Z5203,Z1146,Z1146⟩,⟨Z1833,Z6092,Z1833,Z1833⟩,⟨(R Z2675 u124 124),(R (R Z6821 u88 88) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z554,Z4316,Z554,Z554⟩,⟨Z1329,Z5467,Z1329,Z1329⟩,⟨Z2180,Z6258,Z2180,Z2180⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R Z7197 u16 16) u80 80),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3382,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4803,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1473 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R (R Z6463 u88 88) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z284,Z3595,Z284,Z284⟩,⟨Z1013,(R (R Z5018 u60 60) u124 124),Z1013,Z1013⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5972 u16 16) u80 80),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2549 113),(R Z6622 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1191,(R (R (R Z5310 u60 60) u124 124) u126 126),Z1191,Z1191⟩,⟨(R Z1865 u104 104),Z6136,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2764,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z574,Z4454,Z574,Z574⟩,⟨Z1356,Z5522,Z1356,Z1356⟩,⟨Z2214,(R (R Z6295 u16 16) u80 80),Z2214,Z2214⟩,⟨(R Z2996 u124 124),(R (R Z7293 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 (R u29 Z3121 29) 45),(R Z7336 u88 88),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),(R (R Z4699 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R (R Z5585 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2251,(R (R Z6336 u16 16) u80 80),Z2251,Z2251⟩⟩,⟨⟨Z163,Z3455,(R Z7509 u88 88),Z163⟩,⟨Z933,Z4864,Z933,Z933⟩,⟨(R u29 Z1502 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6508,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3689,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1077 93),Z5092,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z6016,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2591 49),Z6704,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z501,Z4058,Z501,Z501⟩,⟨Z1213,Z5377,Z1213,Z1213⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R Z6186 u88 88),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨Z2822,(R (R Z7069 u16 16) u80 80),Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3266 64),(R (R Z7409 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z694 u16 16),Z4739,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1415,(R (R Z5644 u60 60) u124 124),Z1415,Z1415⟩,⟨Z2283,Z6394,Z2283,Z2283⟩⟩,⟨⟨Z184,Z3501,Z7553,Z184⟩,⟨Z980,Z4916,Z980,Z980⟩,⟨(R u29 Z1554 29),(R (R Z5847 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2494 49),Z6552,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1119,Z5152,Z1119,Z1119⟩,⟨Z1821,Z6060,Z1821,Z1821⟩,⟨(R Z2649 u60 60),(R (R Z6786 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z531,(R (R Z4242 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1292 93),(R (R Z5416 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2151,Z6224,Z2151,Z2151⟩,⟨Z2853,(R Z7095 u88 88),Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R (R Z7438 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z750,Z4784,Z750,Z750⟩,⟨Z1445,(R (R Z5695 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z6436,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z247,Z3566,(R Z7649 u88 88),Z247⟩,⟨Z999,Z4969,Z999,Z999⟩,⟨(R u93 Z1592 93),(R Z5871 u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),Z6592,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3830,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1154,Z5248,Z1154,Z1154⟩,⟨Z1837,Z6108,Z1837,Z1837⟩,⟨(R Z2679 u124 124),(R Z6840 u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z558,Z4330,Z558,Z558⟩,⟨Z1341,(R (R Z5491 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2185,Z6266,Z2185,Z2185⟩,⟨(R u113 Z2934 113),Z7202,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R (R Z7481 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z900,Z4814,Z900,Z900⟩,⟨(R u93 Z1485 93),Z5738,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z6470 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u102 Z288 102),Z3616,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1023,Z5042,Z1023,Z1023⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6636,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨(R Z1195 u88 88),Z5328,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1870 u104 104),Z6144,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u102 Z2776 102),(R (R Z6940 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z581,Z4474,Z581,Z581⟩,⟨Z1360,(R (R Z5529 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2224,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2224,Z2224⟩,⟨(R Z3020 u60 60),(R (R Z7298 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 (R u93 Z3150 93) 109),Z7381,(R u65 Z22 65)⟩,⟨(R Z616 u80 80),(R (R Z4712 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1401,Z5594,Z1401,Z1401⟩,⟨Z2260,(R (R Z6343 u16 16) u80 80),Z2260,Z2260⟩⟩,⟨⟨Z167,Z3462,Z7516,Z167⟩,⟨Z954,(R (R Z4886 u60 60) u124 124),Z954,Z954⟩,⟨(R u29 Z1506 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2449 64),Z6518,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨(R u103 Z1796 103),Z6024,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z4096,Z506,Z506⟩,⟨Z1218,Z5399,Z1218,Z1218⟩,⟨Z2050,Z6194,Z2050,Z2050⟩,⟨(R u103 Z2832 103),(R (R Z7079 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3273 64),(R (R Z7419 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z715,Z4747,Z715,Z715⟩,⟨Z1421,(R Z5648 u126 126),Z1421,Z1421⟩,⟨(R Z2293 u124 124),Z6410,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z188,Z3510,(R (R Z7570 u88 88) u104 104),Z188⟩,⟨Z986,(R (R Z4934 u60 60) u124 124),Z986,Z986⟩,⟨(R u29 Z1564 29),(R (R Z5854 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z360,Z3795,Z360,Z360⟩,⟨Z1128,Z5183,Z1128,Z1128⟩,⟨Z1825,Z6068,Z1825,Z1825⟩,⟨(R Z2653 u60 60),(R Z6794 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z542,Z4262,Z542,Z542⟩,⟨Z1309,Z5438,Z1309,Z1309⟩,⟨Z2164,Z6238,Z2164,Z2164⟩,⟨Z2859,(R (R Z7188 u16 16) u80 80),Z2859,Z2859⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R (R Z7447 u16 16) u80 80),Z88⟩,⟨(R Z772 u80 80),Z4788,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1453,(R (R Z5699 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u109 Z2324 109),Z6444,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z269 u38 38),Z3578,(R (R Z7664 u88 88) u104 104),(R Z269 u38 38)⟩,⟨Z1003,(R (R Z4988 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1606,Z5956,Z1606,Z1606⟩,⟨(R u49 Z2525 49),(R Z6604 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3852,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1165,(R (R Z5265 u60 60) u124 124),Z1165,Z1165⟩,⟨Z1848,Z6118,Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z6871,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z562,(R Z4362 u126 126),Z562,Z562⟩,⟨Z1348,Z5502,Z1348,Z1348⟩,⟨Z2191,Z6276,Z2191,Z2191⟩,⟨Z2953,Z7209,Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3408,Z7490,(R u65 Z126 65)⟩,⟨Z906,Z4820,Z906,Z906⟩,⟨(R u93 Z1489 93),Z5743,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R Z6480 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u102 Z292 102),Z3632,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1030,(R Z5049 u126 126),Z1030,Z1030⟩,⟨(R Z1734 u38 38),Z5990,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨(R Z1199 u88 88),Z5336,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u102 Z1970 102),Z6156,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2796,(R Z6951 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4504 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨Z2236,(R (R Z6310 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3041,Z7307,Z3041,Z3041⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R (R Z7401 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,(R (R Z5605 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2268 u60 60),Z6358,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z175,Z3488,Z7525,Z175⟩,⟨Z960,Z4897,Z960,Z960⟩,⟨(R u29 Z1510 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6534,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u103 Z341 103),Z3726,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1101,(R (R Z5124 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u103 Z1808 103),Z6038,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,(R Z4114 u126 126),Z510,Z510⟩,⟨Z1224,Z5404,Z1224,Z1224⟩,⟨(R u109 Z2110 109),(R Z6202 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z7084,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3280 64),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u1 Z45 1)⟩,⟨(R Z721 u80 80),Z4767,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1430,(R (R Z5660 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R Z6418 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z192,Z3531,Z7582,Z192⟩,⟨Z991,(R (R Z4949 u60 60) u124 124),Z991,Z991⟩,⟨(R u29 Z1568 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R Z6572 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z369,Z3811,Z369,Z369⟩,⟨(R Z1142 u88 88),(R (R Z5187 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1829,Z6080,Z1829,Z1829⟩,⟨Z2664,(R Z6810 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z547,(R (R Z4302 u60 60) u124 124),Z547,Z547⟩,⟨Z1322,Z5459,Z1322,Z1322⟩,⟨Z2176,(R Z6248 u88 88),Z2176,Z2176⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7192 u16 16) u80 80),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R (R Z7458 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4795,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1463 u124 124),(R (R (R Z5705 u60 60) u124 124) u126 126),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2333 45),(R Z6456 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3589,(R Z7685 u88 88),(R u102 Z277 102)⟩,⟨Z1007,(R (R Z5009 u60 60) u124 124),Z1007,Z1007⟩,⟨(R (R Z1654 u88 88) u128 128),Z5964,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2529 49),(R Z6614 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1172,(R (R Z5304 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1858,Z6128,Z1858,Z1858⟩,⟨Z2749,Z6918,Z2749,Z2749⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨Z1352,(R (R (R Z5506 u60 60) u124 124) u126 126),Z1352,Z1352⟩,⟨Z2199,Z6284,Z2199,Z2199⟩,⟨Z2992,(R Z7235 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3427,Z7498,(R u65 Z130 65)⟩,⟨Z922,(R (R Z4835 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1493 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6488 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z303,Z3639,Z303,Z303⟩,⟨(R Z1037 u88 88),Z5053,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u102 Z1749 102),(R Z5998 u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2577 49),Z6664,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z491,Z3994,Z491,Z491⟩,⟨Z1205,Z5353,Z1205,Z1205⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6164,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R Z2812 u39 39),(R Z6959 u88 88),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z595,Z4568,Z595,Z595⟩,⟨Z1381,Z5568,Z1381,Z1381⟩,⟨Z2240,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2240,Z2240⟩,⟨Z3045,Z7311,Z3045,Z3045⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33307 ok33307)
